import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18072 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12885426200) (lf 548869) (lf 548869)) (node (lf 7046897705) (lf 107762206408726) (lf 7046897705) (lf 7046897705)) (lf 1062970472097415308) (lf 3187075)) (node (node (lf 92368171745412) (lf 6420241649148895789096) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583834157) (lf 9076680890955053170744) (lf 7583834157) (lf 7583834157)) (lf 15034163414) (lf 3359063)) (node (node (lf 9731948680) (lf 112162266251316) (lf 9731948680) (lf 9731948680)) (lf 35737953542185) (lf 7852564549) (lf 13087522846)) (node (node (lf 1288081174635470870) (lf 8560117987306438590472) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12953575609) (lf 16175194347) (lf 86871082516496))) (node (node (node (lf 7158066364012550996100) (lf 7527028272577902870556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 127554489745446) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16309182611) (lf 3440925)) (node (node (lf 86321394720907) (lf 8855301938875533361192) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 118760409858116) (lf 64325255864357) (lf 64325255864357)) (lf 6510321749) (lf 3482023)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (lf 105565532897460) (lf 7449927719) (lf 819750800632234030)) (node (node (lf 88255274414894044227608610) (lf 6789140486433576091660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 125907840311429) (lf 7986913395) (lf 783705504831881232))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 127556503011396) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311441748167) (lf 3244337)) (node (node (lf 6346382602072256233604) (lf 7527136367765052981292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 135254426697816) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 774708755769425936)) (node (node (lf 100615985488007) (lf 13690896460) (lf 100615985488007) (lf 100615985488007)) (lf 1548349) (lf 7047258185) (lf 12885450816)) (node (node (lf 88858040197222780681601030) (lf 82473304375316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 57729259987013) (lf 974935) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 129757942218856) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1777753) (lf 3547567)) (node (node (lf 11745239183) (lf 8855301942174068244526) (lf 11745239183) (lf 11745239183)) (lf 9076653869361651925158) (lf 1876163) (lf 123158389325848)) (node (node (lf 10330573028832560988180) (lf 7305586267904576503816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4362592287) (lf 15906726059) (lf 756683904919994384)) (node (node (lf 31338833174565) (lf 108861583835156) (lf 31338833174565) (lf 31338833174565)) (lf 1925323) (lf 7852597305) (lf 819747494782369816)))) (node (node (node (node (lf 1106053) (lf 131948912115736) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 101166076067876) (lf 92919941079177) (lf 92919941079177)) (lf 14966907023) (lf 3547567)) (node (node (lf 11476770955) (lf 8855211866882985787432) (lf 11476770955) (lf 11476770955)) (node (lf 7583834129) (lf 127555697705016) (lf 7583834129) (lf 7583834129)) (lf 778333) (lf 3391835)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 3825639465) (lf 16443580645) (lf 864783498371137576)) (node (node (lf 104464276177038) (lf 127552476479496) (lf 104464276177038) (lf 104464276177038)) (lf 581699) (lf 16040943791) (lf 6715371526736136437776))) (node (node (node (lf 2483200005) (lf 6715389547731715719196) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 135251071254566) (lf 11611234443) (lf 11611234443)) (lf 102762974726248130400632900) (lf 3440927)) (node (node (lf 112710479093899) (lf 11274977320) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 134153572876356) (lf 101716973740197) (lf 101716973740197)) (lf 6241820701) (lf 3449251)) (node (node (lf 98966046916740) (lf 12885590080) (lf 98966046916740) (lf 98966046916740)) (lf 516157) (lf 16040927463) (lf 13087653934)) (node (node (lf 95119098552453) (lf 108861046964236) (lf 95119098552453) (lf 95119098552453)) (lf 125357547602052) (lf 16577880243) (lf 7084360451406527102992))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 127556637229126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610110881943) (lf 3359031)) (node (node (lf 7527046286980775231620) (lf 11543314476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 135255500439656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843297) (lf 10939924496)) (node (node (lf 819742003734659206) (lf 1080987063388209236) (lf 819742003734659206) (lf 819742003734659206)) (lf 4094074925) (lf 108807456308923179341512744) (lf 112163272949836)) (node (node (lf 100617059377319) (lf 107762072190996) (lf 100617059377319) (lf 100617059377319)) (lf 57729259986953) (lf 135805995245751) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 95668115193886) (lf 1122313) (lf 1122313)) (node (lf 3154485265) (lf 134156391448686) (lf 3154485265) (lf 3154485265)) (lf 6510288983) (lf 3162439)) (node (node (lf 11745222791) (lf 1080959575597416494) (lf 11745222791) (lf 11745222791)) (lf 9076653868811560468630) (lf 1892547) (lf 1597464)) (node (node (lf 1279055281468375052) (lf 101164197019656) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 516151) (lf 132507057873101) (lf 79170474541072)) (node (node (lf 2751782921) (lf 9002983966861419020308) (lf 2751782921) (lf 2751782921)) (lf 12249052438445024641036) (lf 1693418338862694456) (lf 11543085080)))) (node (node (node (node (lf 1597573) (lf 14362001432) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 118758262374436) (lf 101716168319113) (lf 101716168319113)) (lf 130855441318030) (lf 3211543)) (node (node (lf 909820592747806859) (lf 8264925063722461151272) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282405043) (lf 135252279214136) (lf 12282405043) (lf 12282405043)) (lf 1558297154291384394) (lf 3375457)) (node (node (lf 945853788350218387) (lf 963870381587365942) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362543129) (lf 15906676933) (lf 810742501865848876)) (node (node (lf 999903581552427150) (lf 135249057988616) (lf 999903581552427150) (lf 999903581552427150)) (lf 1630403) (lf 7584211053) (lf 756683907872915472))) (node (node (node (lf 10000343173) (lf 6641611578635998052380) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 118759604551736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 102762974726248130400518164) (lf 3195173)) (node (node (lf 112709673787525) (lf 7084333445201925619756) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916265447573) (lf 129755660517446) (lf 103916265447573) (lf 103916265447573)) (lf 14832738461) (lf 3219847)) (node (node (lf 17044108140551) (lf 13690830920) (lf 17044108140551) (lf 17044108140551)) (lf 1414164371881738282) (lf 16577847527) (lf 12080144436)) (node (node (lf 125906229502117) (lf 134149814779916) (lf 125906229502117) (lf 125906229502117)) (lf 12027664485213765386246) (lf 16443654372) (lf 819734301850910736))) (node (node (node (lf 4764917767) (lf 8855355975473992138780) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 1769560) (lf 7449468943) (lf 7449468943)) (lf 135804116164807) (lf 3391803)) (node (node (lf 25840603750407) (lf 11543412780) (lf 25840603750407) (lf 25840603750407)) (node (lf 101717107957911) (lf 135255903092846) (lf 101717107957911) (lf 101717107957911)) (lf 193520556818524) (lf 92369915805720)) (node (node (lf 963870386419851398) (lf 131955757547606) (lf 963870386419851398) (lf 963870386419851398)) (lf 12953559213) (lf 1080992019110461608) (lf 688195)) (node (node (lf 127005875364007) (lf 127553281785876) (lf 127005875364007) (lf 127005875364007)) (lf 57730333745161) (lf 135805122822326) (lf 864776894657298456))) (node (node (node (lf 40134926016521) (lf 105563719991326) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583686697) (lf 8707691955289546227748) (lf 7583686697) (lf 7583686697)) (lf 6510288981) (lf 3375433)) (node (node (lf 9346855575561) (lf 7084369478396991160372) (lf 9346855575561) (lf 9346855575561)) (lf 31339772813337) (lf 1925283) (lf 10940022812)) (node (node (lf 10478164998020038557708) (lf 134149546344456) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12953575607) (lf 132507057627309) (lf 6641530507245635469328)) (node (node (lf 57727112241161) (lf 101165136543766) (lf 57727112241161) (lf 57727112241161)) (lf 121509793800333) (lf 210014640521278) (lf 819754091852234776)))) (node (node (node (node (lf 1597575) (lf 8855148809891132719132) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 134151425392676) (lf 828755251310133384) (lf 828755251310133384)) (lf 1728595) (lf 3424537)) (node (node (lf 42333143965709) (lf 810740297540993064) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 9003056044246666379320) (lf 16308953267) (lf 16308953267)) (lf 1827027) (lf 3162467)) (node (node (lf 46732801155093) (lf 1080963973643927606) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719529) (lf 9003074085041038983332) (lf 1080958479508570156)) (node (node (lf 1368227) (lf 101164465455116) (lf 1368227) (lf 1368227)) (lf 46734412161093) (lf 16175194349) (lf 774698306382430224))) (node (node (node (lf 11074117765) (lf 7084360458003596869660) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 134152767569976) (lf 7315234829) (lf 7315234829)) (lf 65426915254295) (lf 3162407)) (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 127557845188696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376054815) (lf 3408255)) (node (node (lf 84023517546404981246148614) (lf 1080981565829988424) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564851) (lf 16577781927) (lf 12214362166)) (node (node (lf 8412526037914533249156) (lf 135249460641806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14430036103) (lf 134706416615604) (lf 864770298124697616))) (node (node (node (lf 11208302727) (lf 10469670940) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1998964) (lf 131403384938639) (lf 131403384938639)) (lf 8191327264458147414166) (lf 3408193)) (node (node (lf 96216999387271) (lf 98967723868206) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669479) (lf 9076897090125446414440) (lf 135802102669479) (lf 135802102669479)) (lf 106994141370981130044981282) (lf 4832387096)) (node (node (lf 31337759285257) (lf 81372987424776) (lf 31337759285257) (lf 31337759285257)) (lf 12684992669) (lf 131957033566376) (lf 15033983072)) (node (node (lf 8486322021408760414342) (lf 9002839851673342902292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12101532535098123517960) (lf 7986815065) (lf 756691601501437976))) (node (node (node (lf 92918464454791) (lf 10603888670) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362444841) (lf 118758396592166) (lf 4362444841) (lf 4362444841)) (lf 5973385241) (lf 3391829)) (node (node (lf 79724190736521) (lf 105565196386356) (lf 79724190736521) (lf 79724190736521)) (lf 4362543159) (lf 1876069) (lf 774708756708950046)) (node (node (lf 120958896808076) (lf 6789149491433807593480) (lf 120958896808076) (lf 120958896808076)) (lf 12819292319) (lf 1067481769849749676) (lf 85771570872336)) (node (node (lf 31338833158153) (lf 9076545764274534137878) (lf 31338833158153) (lf 31338833158153)) (lf 990904631520952460) (lf 1966304) (lf 12080021528))))) (node (node (node (node (node (lf 548871) (lf 5637734424) (lf 548871) (lf 548871)) (node (lf 7046766601) (lf 108861718052886) (lf 7046766601) (lf 7046766601)) (lf 16040681671) (lf 3260675)) (node (node (lf 92368641532038) (lf 7084324435803647606824) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583670289) (lf 7969885253729721565240) (lf 7583670289) (lf 7583670289)) (lf 15034163414) (lf 3424599)) (node (node (lf 9731932296) (lf 1008905279020630068) (lf 9731932296) (lf 9731932296)) (lf 35737953542169) (lf 7852564517) (lf 774711505823563816)) (node (node (lf 1288081174635470862) (lf 107761266884616) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 12953559225) (lf 16175194343) (lf 6346436645261274316816))) (node (node (node (lf 1089541) (lf 756690504942682140) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 129753513033766) (lf 1400875) (lf 1400875)) (lf 1089988771729391762) (lf 3473693)) (node (node (lf 95117487743115) (lf 105564391079976) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 127556503011396) (lf 64324987297813) (lf 64324987297813)) (lf 6510321741) (lf 3252619)) (node (node (lf 810733704834072708) (lf 12885491776) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717040857256) (lf 7986798663) (lf 864786796906020910)) (node (node (lf 88255274378863047984037892) (lf 7969732107153134878732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125358017388738) (lf 16577896691) (lf 7527055287578597376016))) (node (node (node (lf 7231862348606289805445) (lf 7527091322972686172188) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 134153572876356) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 135804250415315) (lf 3391797)) (node (node (lf 7526974222789667537028) (lf 8855301941074556616748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424767508519) (lf 129757942218856) (lf 65424767508519) (lf 65424767508519)) (lf 1827031) (lf 783715955024183312)) (node (node (lf 118208171532423) (lf 117661435084876) (lf 118208171532423) (lf 118208171532423)) (lf 4362575925) (lf 7584161865) (lf 13087801408)) (node (node (lf 88859811120685952419553314) (lf 90169885884436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 40136939708425) (lf 974903) (lf 9664266256))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 134155988795496) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 48934106603593) (lf 3178821)) (node (node (lf 10671480971) (lf 105564793733166) (lf 10671480971) (lf 10671480971)) (lf 9076653869361651925142) (lf 1876131) (lf 286744)) (node (node (lf 10330573028832560988168) (lf 82472499068936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 532543) (lf 1071986469458493610) (lf 810727101253746704)) (node (node (lf 22542605918217) (lf 127553281785876) (lf 22542605918217) (lf 22542605918217)) (lf 1663115) (lf 7852466233) (lf 864783491727163416)))) (node (node (node (node (lf 1138821) (lf 589848) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 107763145932836) (lf 101716168335497) (lf 101716168335497)) (lf 16040648847) (lf 3293449)) (node (node (lf 13624254603) (lf 94569274638376) (lf 13624254603) (lf 13624254603)) (node (lf 11216124825265393434640) (lf 129754720993336) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 761939) (lf 3440987)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (lf 3825639449) (lf 15638241477) (lf 11275624488)) (node (node (lf 122056462221454) (lf 129751499767816) (lf 122056462221454) (lf 122056462221454)) (lf 614467) (lf 16040911023) (lf 7084306408210998558736))) (node (node (node (lf 4630683653) (lf 7084324429206577840156) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 107764488110136) (lf 15772000427) (lf 15772000427)) (lf 102762089264516544363790356) (lf 3490079)) (node (node (lf 112711552835723) (lf 117659019165736) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 135253084520516) (lf 101716973740181) (lf 101716973740181)) (lf 6241755165) (lf 3506553)) (node (node (lf 810733704834072708) (lf 117660629778496) (lf 810733704834072708) (lf 810733704834072708)) (lf 499763) (lf 16577798375) (lf 98960878886964)) (node (node (lf 125905692598437) (lf 118756651761676) (lf 125905692598437) (lf 125905692598437)) (lf 1026932878448541828) (lf 1108019665060905138) (lf 810727103401459728))) (node (node (node (lf 4764803079) (lf 85767544700956) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 129755660517446) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 135804250415303) (lf 3424567)) (node (node (lf 7527046286980976582788) (lf 8855355984270085161004) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104703966975552176150) (lf 130857722298476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1585320401457348696) (lf 9664225296)) (node (node (lf 963857191810515078) (lf 15033172052) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094074909) (lf 132506789404841) (lf 13691543628)) (node (node (lf 96218610196615) (lf 108861583835156) (lf 96218610196615) (lf 96218610196615)) (lf 57730333745221) (lf 135805928259798) (lf 123154966773776))) (node (node (node (lf 40133852209159) (lf 98966650126366) (lf 40133852209159) (lf 40133852209159)) (node (lf 7583686701) (lf 6789149506826970382372) (lf 7583686701) (lf 7583686701)) (lf 5973401673) (lf 3211591)) (node (node (lf 11745353871) (lf 11677630510) (lf 11745353871) (lf 11745353871)) (lf 1515577) (lf 1892515) (lf 85766739353628)) (node (node (lf 1279072873654419468) (lf 1114120) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 4228243487) (lf 132507057873069) (lf 9663873040)) (node (node (lf 7046766631) (lf 9003056024455457079316) (lf 7046766631) (lf 7046766631)) (lf 130305886871749) (lf 1693418338057388088) (lf 95662343831576)))) (node (node (node (node (lf 1138823) (lf 1080987063388209176) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 127554355527716) (lf 128105521160357) (lf 128105521160357)) (lf 130856783528078) (lf 3277079)) (node (node (lf 1155085) (lf 95668786282536) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 8560262128882793775160) (lf 12148170899) (lf 12148170899)) (lf 1827037) (lf 3408225)) (node (node (lf 1220629) (lf 1080963973643829302) (lf 1220629) (lf 1220629)) (lf 3825541145) (lf 15906676901) (lf 819749701120606252)) (node (node (lf 303139) (lf 8707908112678497615880) (lf 303139) (lf 303139)) (lf 1663171) (lf 7584211049) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 6715398554930970476572) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 127555697705016) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 3227941)) (node (node (lf 95118293082253) (lf 7527055302971760164908) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025301) (lf 130855172161606) (lf 134702591025301) (lf 134702591025301)) (lf 794719) (lf 3416479)) (node (node (lf 30238650343447) (lf 123151745450056) (lf 30238650343447) (lf 30238650343447)) (lf 1564861) (lf 16040911047) (lf 13087703092)) (node (node (lf 6641602578041397330052) (lf 8707836057283482812428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217821732469624815622) (lf 134706416615604) (lf 7527091316375616405520))) (node (node (node (lf 4765048839) (lf 112160655638556) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 1900648) (lf 61026049810471) (lf 61026049810471)) (lf 118211661586583) (lf 3522875)) (node (node (lf 87420906365067) (lf 117659287601196) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669491) (lf 9003056061838852423768) (lf 135802102669491) (lf 135802102669491)) (lf 15101321433) (lf 94568939094040)) (node (node (lf 13745439023113) (lf 131956428636256) (lf 13745439023113) (lf 13745439023113)) (lf 12953559197) (lf 1080992019110461608) (lf 1597524)) (node (node (lf 6715398561535624495238) (lf 130851816718356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12101460469257547055112) (lf 7986913385) (lf 85766739034136))) (node (node (node (lf 40134926082057) (lf 10603790366) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362461201) (lf 8707836070477622345764) (lf 4362461201) (lf 4362461201)) (lf 53332287332377) (lf 3457353)) (node (node (lf 1140973581) (lf 100067638165556) (lf 1140973581) (lf 1140973581)) (lf 3825655861) (lf 1990851) (lf 10469531676)) (node (node (lf 103364630315148) (lf 6125057697579801018376) (lf 103364630315148) (lf 103364630315148)) (lf 12953575599) (lf 1080994218402152652) (lf 6715317483540607893520)) (node (node (lf 3825541157) (lf 1228822) (lf 3825541157) (lf 3825541157)) (lf 130305886822541) (lf 210014103650366) (lf 864790088797028376)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 101166210285606) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 5839167571) (lf 3490073)) (node (node (lf 42334217707533) (lf 98967321215016) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 9076843020541638803512) (lf 16308920467) (lf 16308920467)) (lf 1827019) (lf 3309929)) (node (node (lf 46732801187861) (lf 12214501430) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703145) (lf 7047274535) (lf 11544059948)) (node (node (lf 1400995) (lf 1146892) (lf 1400995) (lf 1400995)) (lf 42336097181701) (lf 16175194345) (lf 8855211853688846254096))) (node (node (node (lf 13221601413) (lf 810733699665920028) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 108864805060676) (lf 130303739125925) (lf 130303739125925)) (lf 65426780905495) (lf 3309863)) (node (node (lf 112710479093893) (lf 7527091331768779194412) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 129756868477016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 778271) (lf 3441023)) (node (node (lf 100615985488019) (lf 14362001480) (lf 100615985488019) (lf 100615985488019)) (lf 1564843) (lf 15503777959) (lf 13087719478)) (node (node (lf 8412526040113556504708) (lf 107761669537806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15503777927) (lf 16443539636) (lf 7527136352371890192400))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 2015350) (lf 855780147877691534) (lf 855780147877691534)) (lf 9076770979996205891734) (lf 3440961)) (node (node (lf 9731956871) (lf 7084369475098456277038) (lf 9731956871) (lf 9731956871)) (lf 135802102669463) (lf 1892581) (lf 5637693464)) (node (node (lf 48929945329673) (lf 81372987424776) (lf 48929945329673) (lf 48929945329673)) (lf 1564735) (lf 7449976939) (lf 16107462768)) (node (node (lf 8486322024707295297670) (lf 107762072190996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679563) (lf 7986815033) (lf 783713199668314136))) (node (node (node (lf 92918464454789) (lf 117658348077086) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020234769) (lf 127554489745446) (lf 3020234769) (lf 3020234769)) (lf 6510288969) (lf 3424597)) (node (node (lf 79724123619464) (lf 98961684234292) (lf 79724123619464) (lf 79724123619464)) (lf 31339772715033) (lf 7047258181) (lf 783715955963707422)) (node (node (lf 990895282651824268) (lf 7305658325498614562824) (lf 990895282651824268) (lf 990895282651824268)) (lf 12819226783) (lf 1080994217999302828) (lf 6198817656675055681552)) (node (node (lf 57728185999397) (lf 7305739397988488773654) (lf 57728185999397) (lf 57728185999397)) (lf 1062962225558880396) (lf 1966272) (lf 864791188308672536))))) (node (node (node (node (node (lf 548883) (lf 117653516124184) (lf 548883) (lf 548883)) (node (lf 57728185999369) (lf 127553416003606) (lf 57728185999369) (lf 57728185999369)) (lf 13624729743) (lf 3350935)) (node (node (lf 92368641532036) (lf 7527046293573482151976) (lf 92368641532036) (lf 92368641532036)) (node (lf 4362412049) (lf 9076689898154307928120) (lf 4362412049) (lf 4362412049)) (lf 1777878) (lf 3490135)) (node (node (lf 1543675923) (lf 12080283700) (lf 1543675923) (lf 1543675923)) (lf 4362543157) (lf 6778560549) (lf 783718705078321192)) (node (node (lf 10551960982613777367054) (lf 108860778528776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115624304824) (lf 132507192058031) (lf 6420223621556246741008))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 130853024677926) (lf 3154485291) (lf 3154485291)) (lf 64327403610181) (lf 3359007)) (node (node (lf 112709673787531) (lf 11274879016) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 129755526299716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321693) (lf 3408249)) (node (node (lf 85771907383428) (lf 112163071557696) (lf 85771907383428) (lf 85771907383428)) (lf 105565532897448) (lf 7986798631) (lf 1080959579020197934)) (node (node (lf 88255274414891845003001860) (lf 101164465455116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 112163408068740) (lf 16443662515) (lf 783705505637187600))) (node (node (node (lf 1006706695) (lf 7527136358968959959068) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 1622086) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311441748119) (lf 3424565)) (node (node (lf 7527046280383705464964) (lf 105564659515436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508503) (lf 130857453863016) (lf 65424767508503) (lf 65424767508503)) (lf 14967038111) (lf 864780748316999696)) (node (node (lf 118209782210711) (lf 131955086458956) (lf 118209782210711) (lf 118209782210711)) (lf 4362575917) (lf 7584161833) (lf 589891)) (node (node (lf 88859811084653856798556166) (lf 91269397528596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57730333745223) (lf 7986667575) (lf 112159850332176))) (node (node (node (lf 13355901063) (lf 94568603549726) (lf 13355901063) (lf 13355901063)) (node (lf 3154485289) (lf 134156257230956) (lf 3154485289) (lf 3154485289)) (lf 5973401685) (lf 3293509)) (node (node (lf 11745222795) (lf 11677532206) (lf 11745222795) (lf 11745222795)) (lf 9076626847213796245654) (lf 1925351) (lf 1335320)) (node (node (lf 10330573028832560971784) (lf 90169080578056) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 4228309039) (lf 1941613) (lf 819734300642705424)) (node (node (lf 57727112241189) (lf 129752305074196) (lf 57727112241189) (lf 57727112241189)) (lf 1679437) (lf 7047159865) (lf 11274616856)))) (node (node (node (node (lf 1204357) (lf 13690830872) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 108862657576996) (lf 128105521160359) (lf 128105521160359)) (lf 130856783528134) (lf 3326217)) (node (node (lf 11476787339) (lf 7084333443002902364200) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835160998084624) (lf 130854232637496) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 778323) (lf 3539291)) (node (node (lf 12013723795) (lf 864791188845625398) (lf 12013723795) (lf 12013723795)) (lf 35737953443865) (lf 15638241445) (lf 13087604776)) (node (node (lf 122058542669974) (lf 130851011411976) (lf 122058542669974) (lf 122058542669974)) (lf 680003) (lf 1080995317913796782) (lf 756683907067609104))) (node (node (node (lf 4630814725) (lf 8855211860285916020764) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 108863999754296) (lf 11745452171) (lf 11745452171)) (lf 102762974726248130400632852) (lf 3522847)) (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025331) (lf 118760544075846) (lf 134702591025331) (lf 134702591025331)) (lf 15101305037) (lf 3539321)) (node (node (lf 98966516703364) (lf 123158187999296) (lf 98966516703364) (lf 98966516703364)) (lf 516147) (lf 15638257863) (lf 98961684193332)) (node (node (lf 99517145063557) (lf 129751768203276) (lf 99517145063557) (lf 99517145063557)) (lf 1630279) (lf 2007157) (lf 98965710602256))) (node (node (node (lf 2617368583) (lf 10469572636) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 130855172161606) (lf 3154436111) (lf 3154436111)) (lf 119311441649815) (lf 3506487)) (node (node (lf 1171471) (lf 112161729380396) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 134156257230956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1585320401457348696) (lf 13087408144)) (node (node (lf 963870386419851410) (lf 16107044948) (lf 963870386419851410) (lf 963870386419851410)) (lf 4094009373) (lf 132506789388457) (lf 13690830915)) (node (node (lf 127005338443943) (lf 1212436) (lf 127005338443943) (lf 127005338443943)) (lf 48933166948361) (lf 135805928259766) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 8855256897381701435422) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362461225) (lf 8560036937906308562980) (lf 4362461225) (lf 4362461225)) (lf 48934106505241) (lf 3293511)) (node (node (lf 6420178585566483398790) (lf 117659421818926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737953558581) (lf 1990891) (lf 85767544659996)) (node (node (lf 1279072875734867988) (lf 118756383326216) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 516143) (lf 132507057823949) (lf 6198808649475800924176)) (node (node (lf 31338833174537) (lf 9003074038853966594068) (lf 31338833174537) (lf 31338833174537)) (lf 112713566560397) (lf 1693417238545760312) (lf 1008901980485435416)))) (node (node (node (node (lf 1204359) (lf 15033171992) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 129753378816036) (lf 128104447385737) (lf 128104447385737)) (lf 130856783495310) (lf 3375385)) (node (node (lf 42333143932939) (lf 6715425583125804515368) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 9002983986652628320312) (lf 16308936883) (lf 16308936883)) (lf 1810643) (lf 3490145)) (node (node (lf 29139004497941) (lf 12214403126) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 16443547845) (lf 864785697394393132)) (node (node (lf 319523) (lf 81373255860236) (lf 319523) (lf 319523)) (lf 1728707) (lf 7584194665) (lf 6420241635954756255760))) (node (node (node (lf 13221568645) (lf 783712101901647900) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 129754720993336) (lf 3020201997) (lf 3020201997)) (lf 65426915254343) (lf 3309861)) (node (node (lf 112710479126669) (lf 8264925065921484406828) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936804533563976614036) (lf 134153707094086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338079) (lf 3359103)) (node (node (lf 47830836387863) (lf 688200) (lf 47830836387863) (lf 47830836387863)) (lf 1548467) (lf 16040911015) (lf 107214598111286)) (node (node (lf 8412526040113757855906) (lf 1163278) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12027736550504384708614) (lf 16443654324) (lf 819734302656217104))) (node (node (node (lf 9597689991) (lf 1008892084881096732) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1933420) (lf 131403384971431) (lf 131403384971431)) (lf 135804116066455) (lf 3350935)) (node (node (lf 9731956875) (lf 123156845821996) (lf 9731956875) (lf 9731956875)) (node (lf 105015777091751) (lf 9076843038133824847960) (lf 105015777091751) (lf 105015777091751)) (lf 15101305049) (lf 95668450738200)) (node (node (lf 31337759301653) (lf 76974940848136) (lf 31337759301653) (lf 31337759301653)) (lf 12685058221) (lf 128108541542568) (lf 15033720928)) (node (node (lf 8486322024707362447522) (lf 134150351650836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 99135754527523827993837576) (lf 7986913369) (lf 1008892084880637976))) (node (node (node (lf 79790579942186610048679940) (lf 112160789856286) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583834159) (lf 8560118003799113007142) (lf 7583834159) (lf 7583834159)) (lf 5973385289) (lf 3457357)) (node (node (lf 1140973577) (lf 864790090139303988) (lf 1140973577) (lf 1140973577)) (lf 35737953558569) (lf 1990819) (lf 13087506460)) (node (node (lf 120956816359564) (lf 6789140484234552836104) (lf 120956816359564) (lf 120956816359564)) (lf 12953575583) (lf 1080994218402152620) (lf 7084252365015470014480)) (node (node (lf 2751766537) (lf 9076536757075279380502) (lf 2751766537) (lf 2751766537)) (lf 130306960629901) (lf 1720439936224313406) (lf 98960878764056)))) (node (node (node (node (lf 1335435) (lf 6346436651858344083484) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 108862791794726) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16309215443) (lf 3375389)) (node (node (lf 42333143932933) (lf 7084369471799921393704) (lf 42333143932933) (lf 42333143932933)) (node (lf 8929043885775664726162) (lf 9076897063737167347768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728715) (lf 3342697)) (node (node (lf 83417800140907063963435012) (lf 117659958689846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 864792845495992488) (lf 7986864231) (lf 11543273516)) (node (node (lf 1466531) (lf 118756651761676) (lf 1466531) (lf 1466531)) (lf 97926681115941660810297348) (lf 16175177961) (lf 94567664025616))) (node (node (node (lf 11074183301) (lf 7527082315773431414812) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1605700) (lf 130303739125901) (lf 130303739125901)) (lf 103367511432038939215151174) (lf 3326247)) (node (node (lf 112711552835717) (lf 8855256905078282829868) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 130856380121176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101321431) (lf 3506559)) (node (node (lf 118208171532435) (lf 15033172040) (lf 118208171532435) (lf 118208171532435)) (lf 1466539) (lf 9076870068535266164902) (lf 1080969474624847936)) (node (node (lf 1368103) (lf 9002893891570336563214) (lf 1368103) (lf 1368103)) (lf 1035945575395639430) (lf 2023543) (lf 864770298930003984))) (node (node (node (lf 10134610055) (lf 8855446047466539712540) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 127557845188696) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9076798002144061472918) (lf 3506497)) (node (node (lf 96217938927759) (lf 819750795330633774) (lf 96217938927759) (lf 96217938927759)) (lf 135801968320663) (lf 1925349) (lf 13086916632)) (node (node (lf 48932092846101) (lf 8559955857719852957704) (lf 48932092846101) (lf 48932092846101)) (lf 4362592311) (lf 16040960235) (lf 16107044931)) (node (node (lf 1384489) (lf 7969876226739257507860) (lf 1384489) (lf 1384489)) (lf 15772262603) (lf 7986683961) (lf 10603446296))) (node (node (node (lf 756683911430455428) (lf 123155906297886) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583670313) (lf 134151559610406) (lf 7583670313) (lf 7583670313)) (lf 6510288921) (lf 3473749)) (node (node (lf 79724123619464) (lf 12080185396) (lf 79724123619464) (lf 79724123619464)) (lf 3825655849) (lf 7315693637) (lf 10940039198)) (node (node (lf 1302559) (lf 91268592222216) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 1957999) (lf 7084261372214724771856)) (node (node (lf 57727112224777) (lf 7969822184643240591382) (lf 57727112224777) (lf 57727112224777)) (lf 1062970472097464460) (lf 1835200) (lf 12214255640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123151745351704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 91270471270436) (lf 101716168335525) (lf 101716168335525)) (lf 16040681615) (lf 3449251)) (node (node (lf 9597722763) (lf 8264916056523206393896) (lf 9597722763) (lf 9597722763)) (node (lf 7583637521) (lf 118759604551736) (lf 7583637521) (lf 7583637521)) (lf 1835225) (lf 3359067)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 31339638497305) (lf 15906709733) (lf 819747502097350696)) (node (node (lf 105014031999119) (lf 118756383326216) (lf 105014031999119) (lf 105014031999119)) (lf 565315) (lf 16175194287) (lf 6641584550441164013584))) (node (node (node (lf 4630585349) (lf 6420241642551826022428) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 134151559610406) (lf 11745468587) (lf 11745468587)) (lf 64327135043605) (lf 3408159)) (node (node (lf 95118293049483) (lf 112161460944936) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 130855037943876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241820749) (lf 3424633)) (node (node (lf 98966516703378) (lf 1080969471202066496) (lf 98966516703378) (lf 98966516703378)) (lf 105565532881064) (lf 6912794663) (lf 11678277678)) (node (node (lf 99517413531813) (lf 8707691942095406694412) (lf 99517413531813) (lf 99517413531813)) (lf 1026932878448541828) (lf 16577880275) (lf 95667175669776))) (node (node (node (lf 1543577607) (lf 864776895999770652) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 118760544075846) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 122610110881991) (lf 3522869)) (node (node (lf 7527046286980976582794) (lf 1080958476085690412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93696104730989123407855654) (lf 134155988795496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826975) (lf 1080953530431176720)) (node (node (lf 118209782145159) (lf 14362001492) (lf 118209782145159) (lf 118209782145159)) (lf 4362575901) (lf 7047028777) (lf 1597512)) (node (node (lf 88859811120682653817520134) (lf 101165002326036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 48933166964745) (lf 7986667575) (lf 9664364560))) (node (node (node (lf 13356032135) (lf 8855220868584682405918) (lf 13356032135) (lf 13356032135)) (node (lf 4362461229) (lf 135255768875116) (lf 4362461229) (lf 4362461229)) (lf 48934106603545) (lf 3342661)) (node (node (lf 10671480967) (lf 1008901980485746734) (lf 10671480967) (lf 10671480967)) (lf 9076653869361651826838) (lf 1990887) (lf 548888)) (node (node (lf 1286173) (lf 91268592222216) (lf 1286173) (lf 1286173)) (lf 4228309023) (lf 62129722466349) (lf 864770297587499024)) (node (node (lf 3825541159) (lf 134150351650836) (lf 3825541159) (lf 3825541159)) (lf 59928551661581) (lf 1693418338862825528) (lf 1008900880973791256)))) (node (node (node (node (lf 1335429) (lf 123151745450008) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 1343524) (lf 128104447402121) (lf 128104447402121)) (lf 122059348295822) (lf 3195157)) (node (node (lf 13624270987) (lf 783718698971414568) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 134152767569976) (lf 3691421747) (lf 3691421747)) (lf 680011) (lf 3318163)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (lf 4362543145) (lf 16443613413) (lf 783720904101576748)) (node (node (lf 122058542669966) (lf 134149546344456) (lf 122058542669966) (lf 122058542669966)) (lf 1614019) (lf 1974385) (lf 7527028265980833103888))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 1507384) (lf 15772016811) (lf 15772016811)) (lf 102762974708232082422267924) (lf 3178789)) (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447589) (lf 127556637229126) (lf 103916265447589) (lf 103916265447589)) (lf 15101304989) (lf 3187075)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 417835) (lf 15638257831) (lf 12080930868)) (node (node (lf 99517413499013) (lf 130851279847436) (lf 99517413499013) (lf 99517413499013)) (lf 12027736550504451858498) (lf 7852433461) (lf 7084369458605781860368))) (node (node (node (lf 2617434119) (lf 918820091528314908) (lf 2617434119) (lf 2617434119)) (node (lf 7449468967) (lf 134153707094086) (lf 7449468967) (lf 7449468967)) (lf 135804250415255) (lf 3359035)) (node (node (lf 25840603766799) (lf 1080958476085788716) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 134156391448686) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457348696) (lf 85766403489816)) (node (node (lf 963870385950048390) (lf 123159664394326) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953559221) (lf 131957033582820) (lf 1335380)) (node (node (lf 100617059360903) (lf 118757188632596) (lf 100617059360903) (lf 100617059360903)) (lf 57729259970569) (lf 135805928128694) (lf 711654505045000216))) (node (node (node (lf 40133852274697) (lf 100066161770526) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154452497) (lf 8560118002699601379364) (lf 3154452497) (lf 3154452497)) (lf 5973401625) (lf 3342663)) (node (node (lf 1187857) (lf 123156980039726) (lf 1187857) (lf 1187857)) (lf 31339772813353) (lf 1925315) (lf 1008892084880957468)) (node (node (lf 1279072875734867980) (lf 127552476479496) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 516127) (lf 132507057823917) (lf 6420169578360718196752)) (node (node (lf 57728185999399) (lf 91269531746326) (lf 57728185999399) (lf 57728185999399)) (lf 130305886871693) (lf 210014640652350) (lf 11677319192)))) (node (node (node (node (lf 1335431) (lf 16107044888) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 130852890460196) (lf 128105521160329) (lf 128105521160329)) (lf 1071978770662473870) (lf 3408153)) (node (node (lf 24740957921293) (lf 7084360464600666636328) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 9076770962947600744504) (lf 12282388627) (lf 12282388627)) (lf 1810635) (lf 3514795)) (node (node (lf 46731190542357) (lf 112162400469046) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974313) (lf 15369543845) (lf 963864889196724268)) (node (node (lf 1351843) (lf 90169349013516) (lf 1351843) (lf 1351843)) (lf 1613893) (lf 132507192107241) (lf 7084324422609508073488))) (node (node (node (lf 10000375941) (lf 8264925057125391384604) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 130854232637496) (lf 7315234853) (lf 7315234853)) (lf 48934106488855) (lf 3326245)) (node (node (lf 112711552868493) (lf 8855220876281263800364) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 135253218738246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778327) (lf 3383707)) (node (node (lf 47832447000599) (lf 1008923970718318664) (lf 47832447000599) (lf 47832447000599)) (lf 1548459) (lf 16577781959) (lf 12215148598)) (node (node (lf 8412490009117514285188) (lf 134149948997646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15503909063) (lf 134706416615604) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 1080949679992766492) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 1949806) (lf 131404458746023) (lf 131404458746023)) (lf 9076798002144061571270) (lf 3375425)) (node (node (lf 87420906365063) (lf 131952938975276) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107859607) (lf 9076897081329353392216) (lf 101717107859607) (lf 101717107859607)) (lf 123709958095064) (lf 100066497314840)) (node (node (lf 48929945346057) (lf 76974940848136) (lf 48929945346057) (lf 48929945346057)) (lf 12685058205) (lf 131957033582760) (lf 15033172035)) (node (node (lf 8486285992611741450374) (lf 8707691946493453205524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12101532535098123534344) (lf 7986913337) (lf 10469212184))) (node (node (node (lf 79791760605864921497911300) (lf 1080950779504394270) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583686673) (lf 107763280150566) (lf 7583686673) (lf 7583686673)) (lf 48933972287513) (lf 3375445)) (node (node (lf 1140957193) (lf 8265006135112823734324) (lf 1140957193) (lf 1140957193)) (lf 35737953558553) (lf 8929278100447367282850) (lf 756694358199435294)) (node (node (lf 120958896808084) (lf 8560027915313891016712) (lf 120958896808084) (lf 120958896808084)) (lf 12819292335) (lf 1080994218401956012) (lf 702640712344371216)) (node (node (lf 7046766629) (lf 7305658333195195957270) (lf 7046766629) (lf 7046766629)) (lf 1062970472097464516) (lf 16175079617) (lf 1008905279020367896)))) (node (node (node (node (lf 1335443) (lf 6641584557038233780252) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 1359910) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14430134419) (lf 3391773)) (node (node (lf 42334217805837) (lf 864783492264230952) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 108864805060676) (lf 1482805) (lf 1482805)) (lf 122060556353738) (lf 3285391)) (node (node (lf 99516339626131) (lf 123157516910646) (lf 99516339626131) (lf 99516339626131)) (lf 864792845495992488) (lf 7449927751) (lf 13087637548)) (node (node (lf 29140078370853) (lf 129751768203276) (lf 29140078370853) (lf 29140078370853)) (lf 97926681115943859833552900) (lf 132507124990184) (lf 7084333429808762830864))) (node (node (node (lf 13221666949) (lf 8264952078723155656732) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 118760409858116) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038939215151126) (lf 3211569)) (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 134154915053656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843423) (lf 3539327)) (node (node (lf 118209782145171) (lf 16107044936) (lf 118209782145171) (lf 118209782145171)) (lf 104466222563498) (lf 1908841) (lf 12886237248)) (node (node (lf 30239724216359) (lf 118756785979406) (lf 30239724216359) (lf 30239724216359)) (lf 48933166964805) (lf 974951) (lf 8265006115321614434320))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 134154915053656) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9076798001593970114710) (lf 3522881)) (node (node (lf 10671497359) (lf 864786790799114286) (lf 10671497359) (lf 10671497359)) (lf 7010591510958326464662) (lf 1990885) (lf 117653516083224)) (node (node (lf 48932092846089) (lf 6124994647185017716744) (lf 48932092846089) (lf 48932092846089)) (lf 4362592303) (lf 15906726091) (lf 702640708586242064)) (node (node (lf 2751782949) (lf 9002893894868871446548) (lf 2751782949) (lf 2751782949)) (lf 13758980235) (lf 7852597337) (lf 810740295393411096))) (node (node (node (lf 79174032212100) (lf 131951999451166) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362444817) (lf 107764488110136) (lf 4362444817) (lf 4362444817)) (lf 5973286937) (lf 3490133)) (node (node (lf 9731948684) (lf 918833285667848244) (lf 9731948684) (lf 9731948684)) (lf 3825655833) (lf 7315693605) (lf 10603749406)) (node (node (lf 1288063580368977934) (lf 8560036922513145774088) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1441187619047702584) (lf 7584210991) (lf 711647911599128592)) (node (node (lf 3825541129) (lf 9076626829067826954262) (lf 3825541129) (lf 3825541129)) (lf 8707854107422429315212) (lf 16107962560) (lf 105558753935384))))))
set_option maxRecDepth 524288 in
private def p18072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6540e143b587120ed2316c6610c591a2634b86948cff1a5c33f461b8d2e186a336c68f0cd919d635086748ce71a8433946038d66180a198c6b30661194635b86508c931adc32444918d1a1242343c68b0921194634384908c071a2424843318ca20cc2003c603000d1266287849896df12bc5b74ba580a62e920edc19903b52d9e1ca8b6696a70e3c5a94bc986e62c425a5c38f169508c60cd823083af06640eb41d5833207520ddc197037506e60cb81b8836b065c0da41b7832e06da0e9c19903a50e961c783a4877b0e441de429d833a0a72211c395084506ce0cb81b2874f0e3c1d344158a6e10525a4c06316912cae0338b2a8ccb0e3c332424b867a0cec1704245848a0cdc1254b63892e104a58ac5870b3d2bee07080fe85cf0e4422582e68cab0ce41998b1485631444158425786ee2bea0ecc20b00b206645b1853504aa095c0ec463d8caa18f25e3c3df07f907660ec82cf859e0cfa2e5c3db07f914c629885ca978b00d45cc4b5189662d425e1c49d08bd2f061ed840c8af712c42bd4b7d889a121233cc6b30cf10e761c3839c838f06540e342dd80c6066416e8b7c973703940104b29832a2e6a306c55d0ae5177e30685df0a9111560328b288813102424f44158722019422a83bc8823104424d8414977f00c4040464f8d6e193c1984bb38a5a2eca5dec5a30b950ec61c483b0977700c403f415b8332056a1d4c38f07512ee6295855088af127424d845687570dc416f833507090ac61c783aa85570ac4155833e976f0f6c2094b298a5a0e4459442d185a20cfa5d0cba10cd90eae01d83aa976b0fc41f6849e9767142c2a74bb1833207625d7c52d175b142c2aa4bab88ba15ca5d4c0e102012e9e2058100974b065429381c6969314bc5a44ba3871e142c1d44b1586f22c525d0c68f0c752e7e276858c889311245cec445093d2e6e12781c4893315d422ec4ed0b61116e22d849908b91a661c786988c171a3c3054b9980ae0202173c53700b60ef2172c2e506720b9a5cbc02f01f217425cac5090aa92ca622683bc8d3f003400481488c2700240a542bf8d3e184a15dc2170105057e15f83350575056e0338b2882b30d0c1a288b882a305444e3815b146105460ac815f139d05360a8801502992e4e5c98b95142607e45194b9583fa08145044b9392de25a40fd89649723065c01c81b285df0c1c17783010ff52e3e189830f0fe52e361ed840e8b77041c09145b58b76137c2da457b803602a457a45778af613742bb4b8b8b5e24a2047c415081a023c0764b89810e03025c3c333170b13040c74b8381c6008258ac2bd0641076e1bc837b03b51a761bb82de8bcb136c26e858c8bbf195434e45598bbe156456345df8bbe2c5455f45df8bca177c5474b81820e04a25bfc08701d92c06261849e8ba3021c06245cf8b9e139c2e843f39602127a1d5c3f307552df629c81da96f712b40794b7986e62cc25bac49316e92dde25f84d716eb125c2064b73871e12b41d546538d7e0cc433086528d530b2435d864b8d52192a596c37b16592dc61b9858c96df130426b4b6d810e030a5b5c19b0452008256bc37307090e8e1c783a2953b2a742f085df152d2a7654e85e515ad2a4e2eb85d515252da601f812496cf043c222842296cb12fc2074b63841614d402c81d68d471eb42d787c68c831a8c3204b61844e096a33dc6a90cf52d7e1c78035075116962d285b08d5f0be43fe46a785fe0c4448646078c0e1a9a1d7c389075d19a6357866896bb2d7451081df14252d760fb81eb140d068e0c981a296b7015c03f4b5988be12125abc227067d03ce25f84d68197266c07989b4818f031c00580ca825b0d9c0998180824f10fc3418628810b049c006812c81070214004808296ab015c0414b53807e0e925a8c4d1169f17cc5a6c6b50d21186635486189697142c1d14b4983320b5c10681d8968f0a6419f4b4585220b82548c03f02512a265a28a87151217645484b45968a2ae42ee8ac8968b17942ed8ac09687041c0a746b1844e0902307c6b10c1d199628b8041074d18de34786648c631ac431842ed85da1f7a084c109067d18163028636968312b459fc3db07f12cce0d480208c4b2ccc3124b3d8afa098259dc19903b52ce60838148966f12bc56f4b3581d60982599c6b70d212cc61138260965f102c5224b2d898e03ac0c74b2b833214ec0ed4647895a0fe2304c6090c8d2ca629d81d88d031adc3404b278c3e1a4a342c6970d091a0e3038682964b12c4591c35302f12c86332868f0c692b862588ae08c8b19143548620963f15742ba4b1d844e097258dc52b0a9d2c6628485b309ce153a58bc4db0b992c562f08a308ab328cc2f18a5c8aaf155c26d8558962714c42e64b1186a20e12587c0bb02f12c360cd819d067d2c2e113824696130f7c24f4b078cb2187e359861e960b069c1aa824096070d144644b01821e0632321c6b30c852bfe1c98395093d2bf620d843e95f70a4457b4af9868e213257bc22706aa0cfa57ac17902ea0d5c09446998a2a0ea232fc62f0c731abc31c46018c12197a26cc6010d321362579c3730bf52bc6083802095df195c576c6b70c492bae35e862b8d2e18aa35ac6b70d692ba618d8ae7869e0e12572c35504852b8e35a86b70cad2b8605f8adf86b205e24d7c9ad0b2226ba56ec4b506c2060256dc3e10819) (ReplayFast.packedGroup 6 0x16062c0858309ed334e1ab817699a3130c2094ccf86aa06c4666c227048515ee005857a87f30f6c1fc4cb38a0632ca651c273194530ae1a58c2a986f0d5461b439d805a0e72234c47b08d12f960268be499330d3464c4c1d8976333254ec36918392a5625f8bb6884f12b42e541c580a60712015c02b084d176e1ba8b848bb32a742e985db0bb22a52664c4c7199132de28a8cb6980301046004075842a01d2347c0670d1d32662558c98992f12ac1bf8b0719312c9e252834b08fa133c5938c96856319941588240999b0dbc2f8469d83921a7260ec4b71839332e25d8aed0d6a060416285f0865b12ac1964cc986f603ac0c84cc78a6e11441de4bd38966133a1fccbd307f12bde02a825e839b073427b829515ed07360e6858516392b760998adc97bb05145ee4127824e0602662c33b19870ccc1214cc1897204d40c04cbf898e32f606f818e92bf0ddc4af4c2986aa30a415b42cd859a104a65dc4b102f132e628b83fa865b02640b742cd96fe018420642cb859a0cb416541db83b6063265bc03f074d24de23f847d08de24da65ac44b0b9d2eae2878baa99670a8c0d246058a0a00b43024cb1816e15ca302c427054618123b8c57101851d8e2cb858c8aeb15cc05e85748ebf1d7c3b181170ee11d7e08d81190ebd32a62838ca881fb00dc07e45118a220e8a657c02f010132b625d818299572bbc1bf4c0f80ce303a623c4bb188e2bac0964ca98b3a15423c7c76d0f1e027c3c14ca7806a3122652c52f0aa130b625d8c2c9947099c13a879a9943197c2904c9f813e1e525d2c1af0481139627285788c772e9431d866d076918fe318863e8c4b12d43124c9d8a5e075a64dc36106fd326604f816e8ad315a42b684f6992f12946154c95827a050c0104c93845a0982648c38f07260fda5a6c4b318a62d342674c8f86f213140a2818c991b139c26d85b699170de40a08188991312946444625830618942674bc389862f0c20b4c89869a025c0b74c878392097a642c0db07721042641c07902013206223840e830b0dbc0c2426380c2117a12fc2630676097a63fc0e10b0e098263ec24b04b930d62f88c23060a30d221fc5c1087d24362e1890c82eb02d40ba41d58a72075263dc41f022131e61dc8b8c98ef15144524c7580be074a0adc15b082131ce2bf8c7186de12ec2f94c6f8692067c18482a698db0f8c0484b9f89ce2e7a329c5c3051e194c2f84c6b8396073c19145a78b4e108a634c5e9184617c2633c5f5030b2bac0c24b3d819a2cf2632c57f0bdd318e05a8b2498c30f6c1fb443f8836119421f46098c121ab2625c3e31895317e2b7856b09ed30ee25b8c3a98bb0d8c2f84c5b81c2096a62cc685087d315e18c838498ab069c14982b498a712cc60d4c51895a135a626c0af1899313e0d382b4989b028c0104c4b81aa0242624c5110751311e25d8c1a988b06f41634c438c9618a229ac53503a931062578176982b0d6460a4c3f8b0e097206cc1cf01b2096a61ec6010d5930ee2e085f0982b12bc60a4c398a2606e261bc1a7056d30d62d785e898670edc27b4c31837e0b1a488c5c3122130be2d7893489db137c27642b3856616d260cc37b183130b61b785f115d6060a615c11502d930a619e8242984f0e1419d8242984b17a4611c6070d7530861b98260983f12bc5f04c1d8b8e17c260dc3690b8617c20b8c349094e027c08d8170983303745c24c178a5e0752342c6850d79305605981789647187c30b4ae78a2209044fbc22b0ae513b6276857292f70dc418a8ae692c304bc2de82e292bf072412d41b58a1a06d20dbc4af1645013e2578178808f011c027805300a2257a027c04712f6013c4b04047808e012402589f680eb143401981b6808b011407a807497cf00dc0944af180ba2bc20e2c52703892ca6262818c884f109c5f346b380be1aca1f8c3f10bbf00ec1d240778bbe01da28bc51700820ea2223c4470882127a34cc03f0d31102620284088a4314845944c138a12153a608c29105c5303e29d81d6981b01640404c0b806608545cc46878cf61a1a604c3551615301e286852d0aa9199e1b98ae88c0b199c30281a497b714a45ed4b21806609121cec50503462c841ce4c058a2e06e2601c33b048d300628b81b697ff00d41d241b3806606ca5fec63103491006263818c87f70fec24b840097f715c42cf4bf9967e0f6c249840c97df14d459d46b384b21aca2b0c23d0ac22fba5fbc4cf0c061a4a5fac10715212fce14882b4845f08bc27b4bf189ca15ca5f7c08904611a561ba86948a9314a42a44bed895a0fda5f5c08117d300bc07f4be78a020e721d9c13707652f9612681c497c7142c1d34be186a605da5efc37503112f761bc81888c230a4c088460f8c1e18425edc59b0a9d2f6614b811083cf079c53781eb14d52f5e25881748937126c26b4bd58982062a5e9c5110b952f3601a805b17992f4602d868c900b0f7c0484553898e062a2a4c5070b2e154a234c46908fa201227dc4fb0a912f3e29983bc979b0ef426d83a8979702840104b0f895e05d2549c59b0aad079e10081e714d91ade07984bf16c51ace29a81d68d4312fc5c646978296053c1bc8695898e063a347c53b07791a3629683bc8d17174c549466189622c3a0d0c193034106960c981a4873f0e1c1cf41c1832a07021d9c389076507160ca81c48387)) (q (ReplayFast.packedGroup 6 0x33923c4c26504d21e2a3c2c4a309422502186c30d05ee1e223c1c7830f2a09e43c2488184fe09cc14288808ecb0be43b24d9985fe1eba66dc01319b51e0e133826d0f0516de13782650f2d13ce27984e10b6d30e61bc8cbe8c93091c01e8c388593058430a86170c92187c164832b1a6935662d78d58998311bc09a8d43198132f626383751979365e0e48c5a844b0a3c112433186ce0cc26cac2ff02c536166c289089b270c6418d829c9a2f015468b807e86cb35341b24d09835234226c8c03300f9353600d801501d9043608685a9053905fe6a6817e9ad30dd420045f586d217d25c1c36d1705215608a8854933326645c88a089a0f32b468d4629873229fa198c6290c96341a112c22506920cc266bc57119ad341e14782f11a0d34ee066841084470d241114cf186de34ec61d42a585e20a9234ec37703920dbc25d869d19e20b8258fcb1f0aba35a26c1c1a91b05363e087849e9b1b046c4ea4d1d8a9a34726acc34b1ab2357a6c5c01d002e03b26c4c2f10591361e3228c2a9b0b16bc4a54123806e048a6c1c0bd04812bbe1b78aee9b030a641704d7f83920ddc67e4b6389262d8a6bec1c91af70ddc58e4d4b86c6352a6bcc4210b5535de00d800d018535d600d80c2967b2bb435a8b3c9ae70d0c6224c5786e2315a2fac4b70be9094e147825290ab046442a4d7186062c1c6154d6f832e066410d4d59823635626b6c02f018535a626d858c8d5304dc35442538b86094a622c3631ad1194e32b86b51875088e2e1836905e60a3c25d8c1d185a194c35d80cd0446192c622825a98fb0ddc0e483191ada18ac35e8c1d18e216f42be8c7c9adb0c641b784bb0be20604066812f1ad7257c19e869c9ac70ddc6b14d419a8218826b4c30506fd1aa61b485c70d522a726b3c227161635961218039037314340dc4d6395da1ad44b0833d1679358628682449abf0d2c254811b02d935761ae837e967b0dbc59e4d5b8c3e05b26acc6450549355e01c80370569355632786569aa711e40b04d13995a344c0624d5180120492665c2b9007a0ada656c013001203124b9c36919961872499c4bb06de06022f8c36f19590b2e4b98b2d0be224b4165827f11a917c64bd887d123e0d9c40a84bb1a0a170c2f84807900e11fc23c8932900f203c23a880695df0dfc5778d04976f161c5db4d2d81d634b26a7c57d019a097a0adc15b04bd353630c86289a9733642f94aeb845a31b22f8caeb0be117d62e385f48b1316242c584f69a93050409d802092cb25bc4b381e512c9351e2d18b170b6110f6342843c9a8b107c24f4d438c52350630c81609867104c20883e11865119e25b85c7153a119c20d813718b134fe4bd85fc92c312ec1b78aed0d6a2582093c4b908ce049a69ec21b0442016459d423184620cfa69dc6bd0c563302327c6b518390d9602e814884a70d9435a864904a6193a4bfc03b171125e61ba818e92e723bc13482cb11a907ee4bc897303f625fa69cc48d0cf210b2583cb0706fd2c8e59181649a6b12a469a4d3789520d1c69ac11702d917a62e185e898cb0d946324d3386aa06bc68c4d318026074a678c5bd025e33c2697c0a7012134b62c3825e9a570cbc2a943df98be0f7c27b41278836049a677c36f097633bc6384d298782261267ec36f19f90b7e14882de9a4f2bb468247718ee20902692c18d00ba063a691c355024202e40b94d2180fa347c01881729a3f00bc03e4d1d8a9613da68dc02f00fd345e00580ec9a2b34540fc81ed140d34564b381e112c934461b68c3a9a17192430e4cf986d6342a59ac057029d0b2e67c892d1a220c6c45682cb06e63452165cd1719f224b46888315123e20541758b3510fa04cc1b38cfd1a0a170c0de82ca966b345c1138cf9125a344418d88ad050e2cd44a94d19805e090268bccf9125a344418d8d169a23344467c892d1792345a67ec22704b62c74066857d19fa32b268bc8ad1a2b09bc4774d13801a053a688ccf9125a25ec688887d19f224b448f85f90b8630b406680cf11de0dcc2c38b309a2333e4496837515d12fbe02c8bee9a1f00c40af4cf999f20a244a94d0b8afe2e0c67ecaeb18e117be2be85ee99f30d5467c8227102a1d543ac8ccf1a16069c67e8243123e15ac0e6837b188e21f2686c2271669333e2b78cce9a170a144564b3586f62cd2684c0b904812bf62338afc9a0f04cc1644d05897604b2681c0631785340600481d299ff12c42e54cfd86ee089c1aa81a7062e07241218b1d0b2e086a67dc35d05ee0dfa67cc27311dd2cd62c38b3498cb170c632425384a617ba124c35504920ad267bc1a719eb15c41224cf3868e0cb266cccd90d7d33c660e8cef95d606024b0cc1d12c20602676c4c70b0e03ac5db4ceb833a0a4a59ecc71167a32b2674c3e714fd337e2b88b6c970712ec66f432f81ce2e0a129c32f04a60b1a5cdc0e91735339e0d78b6c99cb16c415b4ce3823e04840104ce18b62057a57bc33d066e0ada2b1c61b0cb90f7e1f0856285270a4c01043dd80b22bda118c3dd07be08c2621c177188605e2117cb0d045e0cfa621c037018917460bc8177006e1742165cc4305950a5614a833e99bf033c0c14cdd84920af20d8c1b1048932ae655812c99b7006c0a7465f8cbe0682046c08d04610aa6154833e99b318041bf4cd786b202fc1234cd5852230da124c33d0491) (ReplayFast.packedGroup 6 0xc6c2da46fb8416020237bc6f70df6099437c463b8a4e014c31d47299b7e18ba38fc5af11a11c360188b5a8deb30bc47e43f382160fcc19981768dd312bc5b78b9d03191b8608b816a8dbb00441238243010e2cca366c22706ee0cfa312c3b7178502c619e8337056901060208c0118123012052c011014a02c2309c011015a2f2a279c9f112d2054c4e344ef89de1f8c18287de89df0c2c18888968767207c1d944e9801a184a270c5d71599120655d89ab07ce2a820f5c1eb12de07a451041eb840607ac4b3439186560dfa16ec3471ab90b562e08c3480231bd4008874305aa0b745e9875285bb1a4435a82dd072209fc13982850e3e120439442d585aa1b32240cd7d0e190ffe1a1830306fd0fd61a38a6e83e70dc40f94395862a2d12008c395002217e20ddc3731639006605982408023006416a801107ea06ec1a88371070a0c6403e870d07fe1ba403686cc87ff25ec279873312e10fd61ca83f50dc21d1a1fac39507ea37a439a43f5872a1d640dd83f507fe1d245a643f59b661ba423e8b4d0e750e46629873a85ab0e543ac8a6d0dba0b541ca875905ba0e441b78d3b0c4907de1a68d3483e70c5460841e783ce07cc0fb81df14e90e3e070825e837706ec16e8391192206ec1c783950e8e13a40dd83f515fe130c240438f85ba0e441c78bf8899711f426741bb837613bc52a41bb8e3e13841ca87590e8e13a423087490966132c34886b518a61cec008897b03761c0611b8a0e85bb0b7437ac759072b0e543a3439386c60c446d742dd85ba1d245a741d986a2076216ac2d50e010b7644c8393071e1bd42cc82dc8deb15f425986f5094a2d4426883290d26187c6ee816c969f22642be87530b0e1ca41b68471169d376e6c9833e9b4328f46d08a549133376c44c85f883b32d840ec8bc89be30d4c1c24def8792260a694cd29155d37b669a811716451b7623e84710db9337666e816c9bd716bc4ea4de9890e13a21ffc393071e15c41ff4de7825205ca6f2c3991479378e61e85ec8ca70d8c3294175896205d26f0ca2d12d20f245194ddf878625ba622c96914560f0c51646538686194c6224ddd8ea6045c37443ff896202fc1ff4ddb89d21d1a370c47b08fe1b826ebc351184d2d861b98b609b9f13fc6e74ca19b4a2ba24d9c23513651cce3a985af0e6513f625f849e872b0e4c1ca84e909a6135424f44e98722376c1c88a451bba0f0c27484e10aaa153c5ed81dd0b3a295c4b58a55042e085410784fd145e283c50f802d00a632846eb4d29879e34a2627c29106aa313a6eec38f1479226626a84d315fd0b561c88393098e0b52411c6210cf610aa16ac0df081d0b3e16a82ce903f046408a88228767226440f81170fbd071e31c86690766071a6edca5114a60f145224dd983ee07cc5194dd7846e07cc0d14dd580ae01f26e9c0f91a3d374602d8080830b307425d81849b9f08dc0d149a3846e268a6e6c7cd0ace1f126e5c35302e503f601880fc9b93045c6a08d3497a711c42508bd29abb0be46ae4dc789820dd40c64dc5826604b41788d429b87015403f4dc18a3e13626dfc6690769354600a8d509b7b12bc0bd46a9851e1aa26d8c54b0b3d327602f8c9c9b5336a42084cb3868e36c2014c02919652bae0728aea9af30a6c6bc4025804a283a640c4c3190130d61b18c349b770da446d4daf868e36ba6dcc0df02012d3e2598b4f099d36de226806489df13842778578899313245288db588f611c449a4699856e1a6415a401b803604926d9c4a50de936c61a688c49b5f2c1c0b74dad8d1e1042264c4c9090d32de2cd841088b3130c22c4af7996e2bda032c065077936ae0098009018136a666883bc91031e2c188876081eb03d44da43df91020e92115c4f704560f7a6d3c4db0779369619c8333056d368e00d800d018936861f3899a99d3065c6744ce786aa090c673824682c701bc0b14d9f879e2a8264bc34d192d32465ba8c909a2b338c0bb4ceb868e05ba674c19b0485337630f865914df0d8c1bf4a6d89421d4a4d6c237046a26b2535c66507462d4c28a815e88bb143c22e85789303142428682b68cff12cc26845398a720e9232ec67f0cb925de18d85fc9103010444049758c0e17aa3a4c4a309421d22384c70304fe1c2246fc95713160f9c4c1453986ae048401d817287ef0a542d842b986ae33ac15c82b7032e338a16ec4b107ed076e29c82dd03b507ee0cb81fa913f06b4021488f8e4609a438a47a18f421b0c13386c08f4309fc139870e8f1b355c06440b181620082272c4db09c903d607a896a81db002c00480ec855f0abc3c6828504de237a3c6c7b904da1e82157c78d111e09cc44f42a99a2a25a40fa8a08840b33a454541fb833208620fccaad15720f244c341ef80620af20f6c347068a20ba078c9b5133603c44b541e5855e0aa20f1c7e105f21f8a0f0c1e103da078c0f281fd03f507b60f0820503de07ea0f1c97503e229aa0f0c1ed03c607840fc81fa83c729d40f1898083db29bc53681ed12ed223628a85b091030d5401d803f19b903de4cd80f712d5108e1de84e708450b7e02e805f05bd20ae04c882a8f070d1438d45b78f0616da149c357161a0a4c19f478984a2093451245b7910216dc3c48882910322c4446827b0f3d1e0e44087829b3b139c26d85b09b3706743ca4cbb816a32ea3cac4f509c6))) (q (q (ReplayFast.packedGroup 6 0xe0c52d45b383563332278c03500b601fa268c18b0312124c5a8414f801a00240a743df806630321cac4a90dc107a617886a8809301240f4432b80623752194c3710729073666781cc8527336c689422f898629ba115c51107bd07ee1ab8b32833b1604115419b89862eda095c22719ad030e05b8cf4803f07ec061801f06a233a40cd8197048204ac05980bf09e2138c2b9872703322c341ba8d8b0b321c1a095c2930e4e066c0cb83510482024c37884d1016e1d2c255822f02de05ac194832b022604ac175831b062a1c2c2d9864d0d1206722d9c737070630c2149c727052613463b886c904ee1d6a149c6f10e5e0d2c0cd819706a2090404980b70e9612ac0b7822f8c3e1a4c0cec3510f2a06742fb8754833b32f437e84b509a1007e0fd819b032e06746748ae506b2007a0cec0c303f61cfc149833306b616cc0cd81970482024c2b8822f0336065c00c874b0de2067439e4293845e066c0cb801905262c322d9c5b30be61c9438d86c28be709cc13a86c68b67065c0cd80190f2a0a4e1aa801e845f1c9c13986c88187030c39f872103f5030e06181fa833b0c4437240c3833a059c2d9800f0336065c00e822f066633a412080c30ae20a4a117c5b30332066c12e85870525067627584e309ea06743788359045e0ddc1bd86fd0dca311c39b45b38336065c00c86f103320d1c2d9822508e61bf22d9c1970336006400f819d06aa1b3436b42938d920a243ad401986b200620fdc1490e2a07ec381870904da1b0438781490e2a1c0c23987830df2066418782258c2a326a0fdcce309c60664007819b002e08946b781fb143601fc5ed8a37049e1c3c239825d06ee17ca112c19b05261c4c2d986c1044a1c461bb8d96844b0a4c38983170e22052438a822519c61c3c1af837f0cae2bb435a86530e2e323c37c86f798da17c2149c14905820c8414981490e2a1e8438782c109d6066427a85f30b9a170c514824d01be26e2149c2c102921c54007819b002e00742f9837b05261bda3cac4f109c6066c0cb8241196233a23a7cbcf17191cf62558dae8e430dcc61f471b851209dc391471989920b2a196c34b06591c26384828504f61c52383c789136916e61a384ab02d904ae0ce819706aa0ad200fc72f003e003c09586f119ba138c27a85b91b1a1d3a36bc31105f21b5a382c4e3001e007c27a8197024a338237bc6e506220d8c37886d10e9d1b5618b8b448c2b195c57686b50c291b4e50a899f047208dc4cb46d1868e2c1a30ac5f11a9e31c22f9c6d30e26311c37c44cf88f23722239c19903360dec4d3422586860d1438841e788e6133a0efc13302c2349c30a41bf86fe30f42f5418383061c6436082810d8d060e362873d05061c520a4c4f503ce0dc427585cd044a060c1b9837506b6066400b801f0be60c6c0a486f7097606fc38286d10b8604cc4fc824d049e319a0dfc199032e170c0df86d5026627d40ef89f8837f066413281bf0da604cc4fc45f3832e079c1998d9b030508960c181e706e20ccc0ce81970e260894383831b0f2908961b8837304ca1c820c1c1e706ea1bf40f383730e4e079c1b8835b03061cdc38d82250e5d060e0cc81e709761ae41ad862703060d6c2f9857d0f110e0e2e1873683cf079c1c18b0c83cf1c6c1c281990336065c53881e7164e166c6724b27832e06640f381dd09d6138c2a84a71869e0d4c39786f10e1635bc53885f70eaa12cc59386e494e313ac271854e934f037412d423594e208d44d34ce584ca09743934c3f833606741a8833e8ee30d44007819b032e00743b88ce88e3309fc144871893b7256c4f083c313b526de20c842a911f0d2c6b845b381de005c2d9800f00fd16ce61f81fb187e0c642d980ef165a1e8444745b3987e138c27a83170b66339418c8199033626dc1bb825d0b0e17ea4dbc199144e03bc6c589b70f4209343914ce5987e0c5c66e4c3f99ca30fc3814ce584f61c2a671c6d305d6138c27a819d032e338c1858711069e3392671c6d306221c5250ac239046a285266ec72f0b5e1d3a61fc19903360a1413782870e2a1c3c38c8373187d330e1478d88968b07245a24c959b9a1e72648c0130012030a311c4ab013236ba247c4ab022e1b841cc86230c4219d433d83e9091e10aa636c25118e1317e06f855298a70dec06e8188989b0e6423b8a3e98670dec5e54c2f8856044c66944cb8d22132a604c353095e013c2ed8176980b16bc2164ae386c60c4461d8ae307e9176e6e38b9b0bb52fe611380a701ca31b25e9c34719b9158e0b2856306fd2f2e2608b85002206325e1cd4303012e761a38311160f2c1c69a4127826a049a0f4c1e90a412e6e043803700212dae0c78b51866605e25a7c05501f22eea5a6c22719862c72299c55d0a6613da267c4a1099d2bc625d836f15da1ad42f885f3019a15f454a401180222bc2599c0111a290ae600882b884570044115429380220a4a57fc01119c52bbe0088d4894eb0044695458980221622537c01118651606008858094db00445cd432f80220cba117c011045d073600881cc93e3004462f4899802232522b4c0110ad1207e0088c4c8fbf00445b544f7802213da010c01100411d661c48dc08ea70df42fd4749920222e42b3890a8e8f00440fd8d1c8e870bdc577473b80622e020bdc07f006205ea39ac669075d1ca639480288e67) (ReplayFast.packedGroup 6 0x11a62da8a5e887b2044234847d120e16d44a38483087911a64bd838d871a24720f3c1e7129d10e617b8caa83cf21ec0f387c908d210e223dc28912a111a649584b5102211ec4698491068611a4483869115da095c56e891c89231d0c48e8d7f050a22aa23dc27f125511a61a3885b15c211a43c284cc88731f24495827311d9079e4a787c903ce21ec2fc881108f610e4248447b86e611ec11384b510b6129459e84ca88f7216c4698c890c3a2bb4682891d18fa11ea0f3c8110f9221ec25988ed17062bb40f3443982560dcc113887b12862cf43488438894f21ec4768cf912a1128e63e88aa892321ec24884a1988e2472248cc7d0921079e34881e7128d1246469847b84f622aa238c4af009e05dc01b842f86f21a4c0438b8484bb0e0c12e442b86e20c646f84331866204b2214c11918090e362e785f2871712ac1b7873d12e633aa1a2c33b12c1064631386b9183a24cc2de812f03e500060c88001068a12941c6838b09662fdc23d86d883230d142598001094a0e341c5847d17ed00060008344800713140cc81908003000c0004389815202ec010400388e21d42000c3450966000437380030e9a128c1c4400389661d44258862d000500161a185af000a0dfa1c3c41f027a047c308400180021bbc1c380010dde12cc1c4438789421bb206bc4d101a7035c069802080070e1c1c6838b0942000a1f4c0d719150f4e1bc840087130e341c58bf6868b00043ab418182320602000c3450d961d441c4800109220e341c5860f0cee194425d8cbd0dfd0e261c486f300020f941a98429070e28f21c4c6f300020d143a68c630d950d161c4874d0ea200041a28461070e0e3425383d30cfa10ac0898c1f0c1e1bca1e9c74500020d142308387071619cc33a83d307d2024c04c81b70d9d0e263a8842f0712183e254834508c20e1c1c6842b022e1b9a217c6f3000212b45f081130b8a0d142308387071a0e24215842f09121bfc3a286e70b5e0f4c398867115da25ec096873887130d14230867d0ce61d141e986e6868b0d14000c0010e810d163a283450bee150c1c484750ea10e261c383890dbd0d162fb875c800300043668744800b19742174001800a00020c0c5af085d001657084af0e8a1c741b183450ea2060437383110c1e044c00286cb016a040c03485628c1f2b8438e834519a605d439886cb02320012000c0010e99180e0cc8bd480cb0f6c25684bf199203ac54a8b8d0b160194229849e88532d4c2ef8dbc82a70d6459b80a702ee02e430a400188521a740a9800116dd054e0a984298ea2060623a84790db1054e3a887450dfe129c1b18387071a0e241c584bb0ca2180c37386710cee1ae4214842b183a054c0c0443d8b5e297a1e9c387071201bc1e943d58b9e296a08ec3a5074600246d3400580de158a000c00108c20f941be83870712121437f86e70d3a0c4464787390b86296c65a8a3b145a14e419040038d0e10aa000c4bb06c611841c3838d07160f5437086dd0ca21b0c0c086570cee1ae460e86db0856059c23080050006000421e84331ae6170c08e860f02711b8637084ab094e1bb2370c3d509760e341c586510d86195c33b86b9183a11841c3838d0db61b3c21485d707e90f5625d838d07160f5437084ab0ca2195c24546e18d9a1baa1eac4bb06c611841c3838d07120e2c37086dd0ca21b0c0c086570ce219dc35c83ff183a1cb439584290856054e2e9815307a91b8636e84bb0ea20e2c1c686510cee12bc2308387185d1b7e51f8a5d1766291a21ec43d0dbd1b7625387508daf04642b146cd8ea21b9c23b869d8de61d4434e86e68d9312bc1ac8b37001e05da21ec36308791a761c3838d0952045c4118d368c5b044c08c8cd30e6116c62e785b0887b0e341c485c1187612dc21e449189521d42245c31107e906061c6838b092218b40c04431895e135a217c42f091610c2165c2cb0f9509761138335052e090c5858039004108961bb81c904ba089419e82eb0d391b1e57686b50ded1b166158d0b19851b0e1c5838d0c051b0617c82ff05e61fca354ca2b14660f04516468d80c21a32092c0371aea0492349c4c109ee063233fc4c707b612c419783f387e6127a21cc4a30cfd10d621c843513f51a2625f8bc08c9b27ec4ff843513f90f7e4e381c183820f7c3e9811b10050f7e08a81191095070641d87f5022e23ea026c24d009a0702104c20907bd143e287855f0291003e0078b9a8a67003c2994615801e30ca309c00f1795176e00785da8b8b003c6044589801e1b722c0c00f0c25029600780a48023003c00841fb801e07ea0cec00f033915a60078afe89ef003c57744f5801e29d2275c00f0b1108be007822e89c7003c2c04473801e29b2197c00f065d073600781cc8707003c4f84199801e22620cbc00f0ad1060e007881e8293003c27b4021801e008200fc4930319003e00781dd09d6138c0cc81970aaa2d72007c00f0706003c0a48199003e08cc0c184730d8a09a4696872288e713d436443838292007c239873f04ce1c9a007c70b0b8a003c18b83828b8b05240cc873f0dfa1cbc1a183051ae612ec11286571a961c9c576857d0f1217c20a4c1490466007a2d8c5c514b513d613f801e85730d5c65d401d816a33fa00bc309171d003e271800f002e13d400e85b105721c122f9c5c314b50e0e27584f50b9a)) (q (ReplayFast.packedGroup 6 0x12ac1b1873d013a02541fa8bd30cae2bb435a8d110001019e40a816f060a019c400438b866e08b462140678fd2019c13f876a80cf203440087e900ce30641b187d70fba326404f8c97071618741758d630ff916061ab8cd3023e16040bc4067895e161c07080f304be03fc208810100ce02b429d82e714b61bec6db80810b8635ac3fe45f184e61daa182c8010fd2099c3f7410599b23172068c4ab06be0c143298d730e7a2f4c32b809d012a2bb435a8001926617c460e810501a2170c000432d81be03fa16ec5c305b909365518ab9079a2622111c7d10ffe046c3f94017802e13ba0b7c8150bf6205c0b787e904460a0c3b54223902e088c13587ee84470dcc60c87dd04fa1f9463e8ae90ffa088c3fc416f902e05bc3b5824d0fba2cb413b87ee849b20343b5835119f21fbc1b9822719fa2cf430e8bc9049a1fe4635832d0fae06dc60f810902710936333878282df05bc65e87dc82df203460a87d70956205c0ec87ef18e61ae435e861f0c5617c406680ff012605bc3fc897b04990766070810103b22de23c1c2870fc91dc63b88c2a8eef1ddc41e8119109d1dde08a811711fd081e54e8137040d1a0e35d868315f91dce3d9809711751dc608a8d408b0b04dc2e38afc85a30c2c3d442078b8e3162031cc5301ba0dec5e48b6116620b4410380630b0a2ec221cc36108711dbe3b9809b10511da608481288ecb0d1c40d476381c2161c08080ff190e3214657475f89de0c1c5c74019844e00623aec0b303c91d6e070858702b51d5e07f8101005e0322069c375098a063409e8d2512f20d4c04880d30b021c2c3aac07b02051d162b388608c9304cc17f8bc280330d4c05980190c92372a126c251049906c62b781b0849b03341268744849f295c1278a1e8e6f159c45f471d8bca2f6a0e3c1c70132026c41341c7993e1dba025c04b0e39014602881c684d309a407787368a672e7c29946dd8ade1b72147c34b051d1d461aa8c54830311e40c046fb80b21bea152c34305491d3e02a8dd28dab0ddc36a474d842a301a0f2cbc9044e0dcc1a881e48dd312f437441c78a4e071a3a5c35f06c2219a3a2c10114ae2fbc50f4743813e1e5a3a0c11711e91cfe0cc818c831703fc08180db0101035e0c180fe812313141c38091015a028406981990315024626283870e72035c0cc80d301211ce61ab812102e509a613488e1050622c2134c27704d2230a048c18f067602445b547378512328c13f88b68e632cac59d8583082114ce2f285328e5f084428c472d81ea346c065472b806601fa0e7c227039d1c1663a87048e4b00cc3924729890e297a393c5d915a51c9601880b11a651c165ee8d310e091c8e1a88c568b9317246c042b18cca0ac41214721844e0b3a0e2cba103891c7628f83b51742012238dc54d029115762ae85290ec50a6629383b484bb0dc45a341cf839e097419f4207844e0d445bc8b610b32081c121425d8532074412e47178b5e21e20f2c1e504811c562838d608e270cf408887de8e1f199457b470b86ea323c19183848e13137c58b45938b26295a382cbdd1a02000a381c1a91a311bfe0d380b116091bf60298728873b0f341ce46f98356087237bc4c3031a04f4197445b88b61074589415d9aca091a0a8c15112b225a40ae896c8de7136c5f846f18de22b0c2c98aca8de316442ca8ac48ddf157c66845359922346a0eac06d12c9074e5958c750a6a074c0ea8d028ddb312459f46eb9a9a03b409442a586962122147c28f022a0a92373c3d10796260a14ec13d05391b966a284728dc30d1c3b7451589c60edc5e0422b8746145411546df833231ea36ec54d0b3d1b6e5228a5307820f2451e803512d5100e20184468db31b6469483c11bbd1b6651d8def14811b3e28b82448d530ccc60146739bc200d435440ab8ce602ac01046cd8ebe1ddc3b481150f551b2e3518a388d871d943b346c18622366234ec247048a00f43ef469386b205da33ccb530bbe05ca14dc29b18f510a633c84288d231a443608311060a1fc2348c6c10ff60c2c4784687971623e233ec2ff113919d614882e88ce719cc010436d86c60db46dd46738fbe2012048c497012118b6113862c8cbb10742d546518812117a316c3591a1104e60538138892b0d6424a841f15be05dc05c81288c230904122850713ed12461c38d2309ea0cbc0a181990fbe1242307c015001204a22f9c97f18c1133623a82bf8b5e17b2002c30308f20464002413981720082000c139057e0002214c47908510b766aa82dc894f0a3c1798d5882df0d2c0b744a387122c92250c3751be10e3624985d083cf0e3425281e6871b20443e4838d1256128c43d827f04e60a1446988ed115635fc25044a390221f241c6892b1286079c13f827311a623b40a984cd10b50e3640881e70f920e3443d84a70bee254414384a30941129e2fb84a6871b079c3e483750bee254414188d306a20a1c1c288ab06320e320f0c08303c113660d38ae482a712bc0a940078e9e2a52000c001000d134600084d8899b33cc30f86590915132e1ac847085a30dcc1a8822705a22f2225ac42718922d02247c09908ee123a259c3db18c2127c1cb89b6894b12145bd447d8bbe2d4c587447b86ae11c221eca911681079e0f387c9087a24ac23e847a89230f8c697447d925609cc4768d0d04fe234a21ec43d129d) (q (ReplayFast.packedGroup 6 0x1bee26488e68d8f13244a746bf89921fda33bc4c911ed18a626488128c0b13243ea44ef8992205223ac4c9110d118e26488ac8837132441f4305899220da163c4c910b909462648948840f132443e4181899224f205bc84901322492050c32709de0ecc4e3409f801200546f3409d949e28ec30289ca812b17ec60f85f8810f021c07c8d6c803b17ec04f892b100224a4491801d109202544388c8f18be0274487812f19660c1204ac09f1256248c00e8849100224a4623890f0ec6238c05088c5012a07da050c09f12562004623890f0ec6238c04a8923125202dc4928399003a21242548801022e30ac0b588f9012608ac0508103139200243aa8bbe8143132449684b5040d027e21980a1030224ac49484630992248c49684bf18a2135c492809f07322a82103c925074a24a46f2892283031324491892d097a24a426b8475013e1f2a050c92b08c224a4400841b040e243c61c86be803b132449684af1252007449282c711c6305446280a1074a0e64079848508c2002c43881810b02019c13288a28303200425d836b12521a1c2da88f90616060408c8c690cee277c2de86b502522e04638841f04a219444de401d81420072163c4c9125224b460a88c5014212bc49283a507320b1c49780f30d8e03841c785870202016420887630df61604173890f0d22170c54042c78b1e159c2bb8aa48143132449680a102421a2a050c6870b6a2962005c4c9125a2dbc050892b1252106c0058461099224b4163842f121e0284495820710010b1e26084af16d62c3c02780e30666184a005c4c9014224ac4968b2d11c62dbc23084af001600240fd88f90d0e0b1c40043f3890a2dba050c4c9125a130425780a116f60f6c37480d787e632041998661065d02862648925125a323c48784af12461304494847d0732135c40082ff0b8602843e0862900de29fc55589830642113c683873901ae334a314c4c9100224b41ac8471121e0bfc5708925095e05dc248892316a624a41908628813f132449684ad0cca0e5c2578849124a177c2888245118a027c3d447cb89922004494892d097a314462689248f6728f41d285df006a255a3d4caa10bbe26aa3d0c7a1103a026c41047a1812e0264442464b81de192a393c05b077908e626c8cdf160908d611a82370472268238bc405088d1a2e2578cd28bc7132442f45dd899224222ecc71710d516162c287270bb22a642ee8ad88b0b16b434585d915aa178c54d455189922352126c5850aa2367c126405f9656017c59d4797915216bc44d479586b21f7c09c824082bb16740ae478b89921f2a231c92308c624a23c4c5c106de31a2082c36302090b2e26482ca8f0b13244a542f38992240a129c2f304a51e0e25b878285ab12dc16a478385aa1f1a3b9c4c912591dbe07084c304520f6c19880fe8ebb03845d4822917d51d06479842b11351cfe1ed8b00839f0d645fc858706ee073c58e467f86b204e458540bb817619fa1afc36106bd1bb62d7891a8dcf14bc172461b905623020b1c61b02c51af66d58d1a8c97192c35e419b81c2066a372c2230e821b8e08a8119108d1b1e1c780e10b0e36b2163c30b058d1afe678887088cb0ddc0ad42d588ca0b52325c0ef0c950afe18582be86530d3c1944207896e081a21fc4b7087d1546230855080331d7400c45f19b6a201a114c0db0be1028e05182288ca3130c32846538ca62b5a35ec76f10851abe357823913451abe4d98a728ca70cdc0708c2087eb16bc184854707ea31ba03bc3cf03fa01da1afc35f10d10896638857d044917ae2e185ea8c9f0a1413f888a85030a0413e878a8c9702643b94645988e246a2b5c4c307b61b920e6c22709b215ac0e6420383fe080c519462b84fe22220f7c03303dd189e0d68d0e8c1315a40b9401d8962007405a86ec8beb367460945f1898631e22f4c4c706a6198433f897881870bfc2f440b7816e15c465c80c28b770c443fc45b9805e2e2207ec0fd0b7516162a8898680bf017c20845518dce0932271c98903f20f144c244cf820e2da21f4c3e90d0a17d2266c52d082106760ce84e31b610fd630484cc87d312dc2c243918c9e1872093c36f0b82049a1c7c587071d0d16642858086633514052427984f2099c448418986f20fa40c4833101fd03ee5c881b301f50ca618a829113021544652852b06510afe23c82be866304ec05243018b5e046c6af864518dd04b609683311b8a189c2ea8300860b0bfc26743018c860a3a17ac4c31a89000e1f1800285db12ac44742c78b8230946884183830603ea15ac33d068908a61148c4a837b15fc1cc8aa682df060c5908102813b317c06f8db900ae0272050c4af098232fc62f80df18720ccc5b58177015a02840838199166a36e206bc11f09e90346262873e813b04f406b406781b6320a000c001102a17dc0b74001902a05bc0338001013a2002057c0af05ea0bb2057c7e106021fc204ecd0d0fba02742c3876b015e1ff46bf82850fc902be25d83610b860be46168c5d019a1aec35f825f0c9618040de8391058d02766868227182a31fc1bb87dd0fae0b743fe4001901a200400085f10fdd000640a806700021fbc13687e4800300041b18c150fae1f741968093015e1cf421786ae800330543f786e30fae03443fc8355034e000417582f90ffa0a4415a81130b720256363861c8003) (ReplayFast.packedGroup 6 0xcbc01180eb15b6050c0a28689086600ac29e821d029200d427c8a0f032a068c3178669032502760a284c515b61044075808d0146103415c844f027a0cbc34480df01c600f419e809d0b3e158436d87c31262296c07b890d04160d8c311824f10690276051868908220514190822b027a0cbc0d484c5081a0ae4227846101be038c01e80eb028602745d582bd03de049204ec0430db202720b1c1a904421c34392867307bd05860d482eb070a08843928690810f1a245a5841101be038c01e80eb011a0cbc19e8001010e020c2ab85f70b3a0c940e981610ebe06f44b48c4500da22920b0cd57035e0922043c461082203ac046832f03521a245a5853f01be038c01e812f067a000452d80870bee16742a586dd048a074c021819d1676024c10c85ab05d616b40b08163048224320b1c363033217b435581631099066639e86d1128105863e187c513b61de408b84ab07261ef2043c41101d6023419781a90d12037c071803d010d04960978001022604940b080f70c321f3432d819906c60dfc13a86e0810f2d2c00085fb0c222ba42ed808703aa276c366824180de25aa0eac1c11399074e092869c8087346c590402981461a24262833f197e2e140c68d2501c61bdc09e803d0052010c2fb8adb05620e140e381a90b12364c12084df0ae9071e05185f7191e2cb4000870b0106074c2ab81af0db21f0c0ea88a48087028c3448cbf170a13140c680e3007a031c01483850bee15dc02189450d121f1407b82bb0de1010e0518689197e2e14262818d01c600f401485f70aee031c59680430f9a32544d78acb0afe071a021c0a3197e2e14262818d01c600f42fb8577018e1bdc1288da0807b12bc3648c428053028c5c284c5031a1bdc65f8c8f165a0cfc344800100522b6c021803d0d4e28ba021c3a314d6137c14e403d8bf6010c01e80390066276c36c859d01ee091c366889f0b6d010e2fd8043145e020c34886270b4a36742848d3c80871b642ce8243018e010c04282950e8e16da014c029067d0ab62a5871a832b2adc56483c11555064e0ca85230325065655a85d3155d064e1da805314f6174c53e402b96762d2410584db07461b62014c0a3170a1bdc01184c51a4a06346478b2d0d1210cc2fd8b75064a0c8407981dd035a0a7c15582ad089e296c0148b3b1692082c26d83a30db200aa014c1dd05e600a45268a2514d2285c29186fc8053077428e8193143a293c50681950b42140c014862f09a2156c2e98a4b0b3a29220c9c51d03ba064c5038053076a19bc31e8520832714740c98a2700a60ed43358631034a13e41d184c68327064c28e85a10a0600a431786690eb20ed42ad85d300a6288c2ce8a2085e7274c4e589d5138a270c28e8053076a140c5fe866a837b16d404286cd0d46276204eca5b121a170c0de402b8a0202745058a0d1432148c1d786691386198c015409d813a069429187350c5d07860ee81e0853b051414e40a381460b1e00f85fc84a300d407b41978ada14540cb40a38146178a0cdc4790b5e0c2c1b485c3018631a435284890851028e05184ef0bba04543eb85b5010a279a0c1c11705e5026e04c809b105d028e16580a305960f4427181830fa200040cd862883070b2c65e867709c60b2c65e80ef03060d8c04883d10cb2094467684970609094616386d104a1196616583d10f7e138c16580df17ba32f407781830cb21d6c13c87d28cb30b2c06f80ff0596138c04880df0f960dec63f858719260cf419b89770f19138e1658cbd01de060c1338550837b244c14487b083331ee43dd879f037a1ef20c1c01d0f51028e05180df197e317c19d813d02860664699818289270c5c62743d1965a32f424941f989c607e41e883c7155d17a619385e88be70c4433e45e98ebe13ca2e2c0af05de1fca21ac4351509028604280a08b7f0ee42424501898e28642808a0a898f14142818a428943111c211449b80b62f3a24bc6d10df50ae624b849a82f305e461d41318572000203bc90b0232215a013c41f0251001623c81190b5e0c0c1b08343097635cc61a8bc30cb2196c00285630b7e04c43218607004e0a9c15f850500ed124e3b982750f95123e65e84008907144436744018b1e17ea1c6c8cf118e1e6c24788ca852712dc3418c5c82f31a1421f4151895a17cc21341418ba2128c0308688827712b463040d3919609dc45940bf905a1d14428401f8b8a02fc3c580d3003d02fe05f85c5090d02fe25085c5017e0c6c39987d70be2297a05fc01f06a602fc38540d1806200bc6e540bf8b8a1c6200fccbd027635a466d801f02820d4c2f484c7052603440b9401f86a60dd409d801f197a171405f878a828304ec65e837506a6053c3308bdf071a063200fc179003e124c692413b86ea100409d81410d2e04ec0a084a3000217143ee8dcb02722e5c2418151062a11a23eec1410276128c00085c501c615a4234401f82e605e45a1801e81a30dd44bc8011031902fe05f80a706ea02e406880010e3211a624189370fae11a227bc37909ee100233bc311061619dc3ee87190f511f76188801c863f089c0708b6104b60ddc18f4713883e31ec389833504851326264885484f3132413c4001899200023ebc4c91b091f5626487e68fa7132445a47d189921fb23e5c4c911dd1efe26489528f5313243df47558992247a39cc4c9101d))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc05186c7026e171c149878481c703643aa8207197a0b2c2ee81e901461b1a06ecd87051d0366623875481a7085c2ab404794ce00a62c88ad0804716bc42c401986e600641c283370e2200a400c80d9008e25ec011404b991a2ef2011c5f70b6a0294457830914710066011897b06320b6418f80d90032012c46b4019808e0d2401480d90046006460c85bd01ba034c2fb894510c2038c43f40dd81fa00a206cc0d306e600a406c8385066e2f2400c80471832008c2de871101f6037443188a71116307435c861f02e222a206ec029008e03645e480230b7a306413e8865183a1aec303871f01b903ee417827d1049036600c80470052306401185bd0632000406c882510c6229c1a580e3822a12ac07140d98032000402380291832008c2de854501b2206c60e86bb0c0e0afc42c40d98002008c16c83190b1e011c1b985bd12f60d2c08a80d9183a038c35c8c2d19fa12ac30f80cd0aee23340b480fb142903660148c1901b2008c16c831912f60c7a071cc1d1ab61ae206ec5450612179a069c0290046038425f8ba916f60b9c5c640198032318c00080290856059c4bd80d2803300a460f811306e637c4175842b003217dc0238c19004616f445788d710fe0d240cf8c1d0d72190c15380a58b5e2532023c97b0096242c02382c1108210ac00c874104fa22e2025c5f70051011e4bd804700523064435404792f61fe401185bd12f6011c60e86b5069a012a023c97b008e089c45c40478046029416c8046814b00a41b9897b17920e142fb83370e2222e4485827d1135012e30e8d35120900a601484630632072401185bd06e6315c1d58337025e257c4d380cd030a081a014c37300520cdc1a8855104fa31fc3df404786e6316a014c1dd0052178c4bd85dd00460dcc1c284ef05b20b6c169811518a6081c023804b03d62d5c0d9404b836a1434113815d1771011e0ee85dd069616f45ae852b1952359c2a88a15072205a2014c02306e637c4215801905b2118c1c7855104fa1efa011c0230632011c23180290f7e012c2f1801904fa1542025c04700460c644bd804b0aa20d44052404b88c6177418087848053011c01184ef12f6177417580290096178c103811506de330406e4029808e00a206ec7630d8d011e011831912f6011c06e80e30bee21844858019183e235c089894d07ea24fa071c97b008e059c2da808501c603f62fb881681c7038c2fb890a81c704544ea85af0bee253206ec5f7115d036613e8864814b1c8418f404780460c644bd8047014a034e031858f0aae16d4069889b108223f40398c630032307c2bb87490c1e2efc4c940d380c6034c2d78a6281a72164454801904fa2342052c16700460c64031858f0aae25ec04289d1022a045c48240638a8631da025c0dd0096018c0c4822d0ead012e1bb80dd17be0b5c4d34047800203843ae86a11752126c54a403d89d20202014c97b18c600043b184688047194c011802906ee37c44bd8ad7066a0d4417082e30392096407d804b014a03f4231804701a617741838a09138e067c01e40d38faa09f4314404781f6166c02340a581fe02940878051895a0f6c27e404b86ee2b5c19a82e104b20d44025837705c207246f884bf020203fc3ab802f01163744207404b8bf22b5c1a8897b06ee0cd41708259039203ec2cd8463008f37645098201141100a61bb80d88047095412540038822011c011800900060de41ba837b06b60cec199833901461a2400084c501be061c0148b75081a05dc24e845f03b61c241d1804b0d4e038c0ee80d3138e27044e589c9138a0c84028829f035a18bc4e185050349034e06981c081c7020c19284f281a706b46a382bc80971a245ba817701be00040258689000201bc4e686db13e625ac0aa82bb145d012e34486c10f8a1f043bc8b9d192e0bb439e87990f56024c5d240298146000c0238037007e00c40c380df00120dd41bd84c50866103424e845f03b600a2023c0030672012c02380d28097028c262841707c6180a023c00306f20dd41bd84c50866037c0738187065e107c03f845f03b6011c1c383210d2228dc5168a1b009625a2023c4c50006061c197841f08be028c073837b03b61a245a980df00fe0dd42198b6d0053011c34485fb0052038c36c40298052038e2ce80f71b421f12014ca450b1e0ec4336869b14ae28f450f896b14a6147c0f884fa800700a437b8029098a000c20b40d381c61b7c197409d8136186c04b8844810f1b943718838805300a40518689098a2cb46478cbf031a2ddc22780870bee02741ab808c813b11840978341000202341aa809d018e296c4cd85c30c95027636087791b921ef43d282670f3102361908691145d021e00085fb003e0d3c1a88577018e021c07b8033141e26b4417838d01a602644d74087810a1b3464a89e480ef24c42b388c8807b0454417402b9216045403b40299652050c09e81450052028c3448001098a10442068adb01be038c075832f093a0ae4046803d089e021c01580830e0a027409286d916a6145c11581e107662732092c385055d027619283230456071a015c0a300522ca40a2813d0286131456d8411081a127415c844f010e03ac04682330d12037c071803d065e0cf40d4816102c602745748733010a197401581c114b627542e989d0805707740518411098a103415c844f027a) (ReplayFast.packedGroup 6 0x1efc033c2171576135408080670349022625f854d09ba136c03d820f03820324044808b082616345b8825a85af0ed4293897d03ca29da169c32713310b464f082a315690afe0718aa2857b079455942b1895e1602157c1e514050aae55a898f03ca2aa2011c02310810aa60c4811d026100b64908737122d00965078025005a260a153c1f112d5081610289a4817f02fc417856710a50936126896a822b216408a829d920a045c420429596962772149c083062e112c226805b177601fc608803306662fca147c6d30f390a261038a50850b081c000427d8bbe2ffc08142218442294a03bc47900ed09ee5228a3d03c6294a13cc061034909d627784a5000109be113837704ae1da2136cb3f07f22d7c08142678c9e228c13d88c484c72cb412cc259050a09cc4494259914609bc471425588e60144344842109d504f60a48325145d02be057813d113a0bc444b413d85de04f2129c6b106662cc2128caab156e07944c8424d94a6088c51e41d583aa25ba125c24b050a0a1c13d88c28497092c14182891105092e31588a084930d0c36b42478c9a091c541843b152d091e21b8434848317c43eb85b50e5108fe1548c17172508f63548b3083d307a45248a5d03c22902110ca3d044229420f4c23d03d2088451d423d948e078c51f406387ae018a119c3d900c508b61e6806284470f3c03142218796018a038c07100c5081e23f806284030e6c031406b80d6018a0fcc46d00c507de235806283e30f2403141ef878e018a0f4c3c500c507961e1806283c70f0403141e1877e018a0edc54100c507562a3806283a7150c03141cf8b361c7204fc359013d02de05b81b4839b089c1c54087810e088a0cbc4c3032d07262ef8482838f0d5c304417986c605e2005c01f0015070607c85b8836b00743e041b386060bdc44a40af815e17143f141af895e2c3c0188af4835b09e43e9826d08e906a623b8062825b04541b381330352122409641a9861603743b885d50d89017602e82628283089c1a88373067d01be037806281fb03f42c7800107b62dec57081b7016a307c01b84af06a601440858485094632040a080e9163e17941d48c60834b14b40d1c7170779067e6f18d72833b0c44168419b80f601e4010403d80ae00f20ccc14904ae1d7a0cac59314a5055e0ab81f5073a28020c9cc4500c50646000869109e506261268062830f1c5c2114185842a155a0c1cda1128a29540c0c59514a505c638b848482c72f6c266854e82c30d842b1415d8b821f220aacc2b022a2c8a09bc5f1090e16d404287d7026e27a20a4c14906260c3c17e87fa829317cc0f141438d821b0a039c07300c504c60fc806282571b6403140e38732018a061c4b70b8211bc634409189721e22031c063012101de1b480c280c704ac0c080e306ea01dc031884d101624d40fb83951192024c2fb81e515d224fc4728271114904ae098818081c701dc031884d01c6357c49a40e391fa202c439807700c62134623891506e20c54588893503ee232203bc0e31016050c30f88fd00ee21ca071c1811016371c09786210c32018c42680e3191e245417f8935022e354a071c61d0d0206042fb80e31b8e04bc095414383020a7c098c063028602142da86f513a9048e6bb8122825710fc49a40e383ce123c49c406381c602440c0806316f61214013c4bd06e20d4c3308c1f09620f6c0288d451902009c251831505bd038e048801f10e624541b380630122060407184bd18a2118460f81130976192440540638122018c49f85f70301018e031818080ef311c0c8891480c704ac200801f00ee163c3e18873182a15dc0a48131188e2454215832900c6294a0a4c5b50dea2992095c401036e307c01b801f06a601dc2c7812b06e621cc0a485b50dea29942bb823d047e2f240848cfd18d61e520a4c401025603bc2c78667000222942ab8063010601b44b7412b84ee239203bc56500ee30540488c1f003e0d643e1887319f223941b982271792042467e867f055631aa048c92301221f0c095827f119104ae0b1815d11fa05c4439812b109a09cc47282dd029104ae0b8887302c623f40b0893f03062394095825702aa24520c1c27302b905c60b188fd02c224fc0ae8273050a2394452837b039905a6238831d12d1058e0b1884d02d20d0c0ae816102e224fc43984bb04e610e447281cf122905c60ae81611012000409582730fd5058e0b1880a82d30d0c1b1818110160ffc32b8163109a054c26588e504a624520b1c36306061b4449a41618512057604887c282ab311c0004091812203ee2c78752812303ec0c0815d097a10cc1b188731016323c48a8935173a213421880910dea055207dc4bb02ba0604077880b02c212bc60a8b03126a0c440028d4b01f623f20b0c363109a2e7449a415d82ba12140c0893b10e6202c0828b6f15f1057649d8cf11015030e17f85c3018631a435284891a71055617f84611276170c0618c690d5a123449a8601173a066c67d884d11fa124458140d796de12fc257815507b6035c1f9415587b61ba41f9414984ae24520a1c113183e070209ec2fb11e104de09b86050d7e046c39c41378992060c20d41258a2e1a62082c4b70b820c4408240fb8afa0d12071c3d50b822442055c473015503662578b0f02ee346c02a8b86814b029448540a389de038c06c82070eaa)) (q (ReplayFast.packedGroup 6 0x5de1fd8da10eed05ce4eb82050eed03ce18d85fa817303cc04f40b39882027a046c0b9016602320a9c1e7029a173c12341378b1614f205cc09f06b212bc05c817681fb2cdc04f40b9813e03f405c8b3681fb0d6413740b3813e0d641138c1f036e0dcc05380b90166097407e8d7b16c2004420381730a620ba414b847281fb0d6411380b3059e2f22059c09f06e606dc0538bc9183e0d6411383230166027c0a9813710de027c0a98b610376101c0b98c1503ce15f409b80fd07d221e20b9c09f095e12f424a849e826f2f24191837319fa027c0db80a706e6307c1ac8227016704240d640a38aae00942a7409f814617f44bd8137037217f43c580190f96027c215846304ca154204fcd3f0bfa04dc1a881b90f1602cc21581730206027c5df41e39746048e01a8122839f303c64e8410836706cc0dcc719048106ce03780fc80ef046403b41ad8c5a072c01041a5895a0f6c25f8229066105ee1d1812a82eb092c3ce82810f9900a6369802882d31abc24088cc82af00940ab415d889604aa0abc13d0dce153a09ec557004a2c6a09cc6cd13cd048e01d8102823f35445dd40bb804a155a05ac5cf02ba296a057c133040e3652056cbff0e5d02a668d817a81132a4c0128bda80af007c3c0878b0002015c2fb87cd183e047c0db801f069e049c3e4853903a625ec04481390772026c04185570255026e1a7831b15d2069c6d28bab184d02263c584af0ba215dc6568c95167229842ab80251636153c294862480af1e2c00085f70f9a007c3bf805712f61ed202bc4bb05fe170c60d86bb040e074c4ba404f858e015c0448ae10962007c04d8661009e05dc05486150b6d026e02b8b8701761304199818d06ae015c5eb81070879022605a8cbb02ea040c199857b0062184a02bc0570112026c165408980ae11ec00f813c80af06940e7805701121e2c3c98093003e07d40ff80ad01720b4a056c1ff03ea10bc18e820303722822044c05700d236e202bc1cf0002015c0598b2d015a06b404440ad81662e440568b2d003e12bc2178157063a25a411f81b3015d015e000801f0f16015c0918359099605a418680ae8247007c09141cf834a0cb4000801f0b6a0c9c3af86ca834b007c13141578e9e2e1c5ea873b02ed048e59685b680af048c02b832b1a3e2c3a091c4c117aa063402a83331a41026e61c80a28113007c00e406b895a2f1a033c0f908160fec2cf8182805b2a9456181e3156100962838a550a9a00942fd40299b422332012c0290a0e142c2a685090bf204ec286802506a60d4404481230da600b464a809b119900b6044854d0a0e143401285f90a16142409d8029069e01ac507806715f600b2044c54d0a0e143401285f90a16142409d8029069e01ac1a88353141e019c0638089175200b60e7859102ad00a6283850d004a15342fc85fb184e142c09d806709ba136c1c28c5716e21c2401685c30051055e56782a11519048e2fd8a0f136226941508ca100d717ec6eb874880cf009428685090a9a01ac033854d004a142414f80a5151d01ae2a680250a1a142403385090a1a283c1508a5880cf242c6d28ae90bf5014e0d28a3c809b0af44c64049946225a41168a2a808b014c14c402580d6143410b850b004a283c10685070a12153426f84f903ba067c02282010092262c4c38dcf084a18d431b839f00ce048c3df878b0b22263420580f4809301140cf822d14f22aec6e7862f0c72012455e840b137e01345f282c10a4a2c4c5604045833e2a84552898314ee373c11b862f0c6a18e43058049154e102c4dd8be5008a14940d48aab082a055a0cfc19f1542260c0f78a9e833f067c11681e51559067e4c281e1130d01ae0cf82d10a1a283c0ee82170a160094283825b1b9e18bc334800100d6121212dc25b154901ae219820d042e142c035898512fa014c16b406b8866085c285820d00d60b5c52242d18a0e142c09d8486857b0af4553419f851a142c2838c61033d0a3626a8486833f085c285820d0a0e153413c819f0e0e097c0808a5501ea0a343e68591154d0a3610b810101ea1e2c09187a2833f100c242412381c6019c0cf81230a9a17ea100c98f045a2afa091c4bf041a085c283854d09ba136c18d82010e2a0d442d98123003e163416684050e0e03d43d3412387ca000409187c700de04544ad420187ca0004286850b0a0e080406386d311be01bc3ce4201836e307c6d18be6833f085c0d2406784020c6c28380e3042e0bac6dc806706aa16cc38a809301de06d41af82d080cf0a34283819f01c6019c2b388d085a303bc0da871501661cf442c428d8a9a080418d85fe8403067c10b850b0a0e142410087d7159a0aac2c88ba7159d08062868a0f033e038c10b850b0a0e1424146825b05560f9c2b38201120a0b4446880b301090b4616882a303ca256a146c19f042e141c03381010816164452b4067842e262c12d822d00cd096e55881e5131508064ab81e5135106964b581e51489067e10b850b0a1215340d2819f063607020cfc0e30402153440b831705d6242c29f8927040e02940cf4201834a153407182170a161c2412885c31231070605282aa834b15340718201042e0bac28681dd034a0f9c507810101be038443b88e906d61efc07782371b9e233c3198c150c82215c39e828c834b085c28381a5045a262a0d2c5070a9a) (ReplayFast.packedGroup 6 0x19e03389e081b72b1c52781f112e102c606d803d01be0a3407080db01a600f45e285170d3e013c224810314aa02c41928695045203dc1228151192902c628b80b101e5040e1f5851081e716d45c9879714b102c601f851714d6057c05883a101e6052451740f386ea0d3c1fb40e181b600f40a780df874a31240d640db807a0fc401d85df07da0ea426f8b6708922ed4116814c81a700f45e2810300760ea426f8b6700a2177a01ec03d16fa04aa01ec0d3173200bc196803d089a09ea069cb55025611340f384150b8206e2056c3131101022e193808a814b040407f805b195d01d62cf800e809b0814466402987f600a2023c075179e00b6015859e800f00b402386f10202102c09580470de200b42c7810104fa048c1d485e501b6001a023c02d0b1e0044051852d03c60132016c58f008e029401680d3027a028c5458a67191a1382016c02d0de2016c5e7828d080502965ff81a503dd027e0d28484808f16d40238180812b016c2018bce808f163c069813d0022011c2c88a8d0bae2b3a045c01712d10206220805080eb016c100406783e2256a02fc3270cea0c92012c23f004a0a5c13e40258442078401280398a5a028a012c2210572167416d801d85120002008c5290145003e007810101fe00bc1d280110aae00940b14011801e0404120841301fe022c017802b00220324208810100b6090420980ff011600bc0108081003a00e40d58485089a0a6c1174039848233140ac818f089a053439185fa803b040407f802f0822016c040801d198a17ec5748084803b069c042401180561bc400784110202016c120841301fe022c017802105ce0ac404a85b512162efc0838d7900021214052822f0a3202b410482e512420bc4547400f8022003c13e827a801f003c0918be2801f003c04a80a30a5e155c06a80e1013e004406f802b00be02fc033809301f20324026819d0072251410c82eb063600743a5873c80cf040c6d080750da6093c459405f801e04f404a809f00220004015825b14ce03e403a80d30bea057c0bb81730bae27b2008c28d0812003c04f80d5051a00ac13c805f09b6004400683a7012a0324033810280230a3406d8186801f036c120828d001e127408584a10819003e5a980d504820a34015800f006203e4008840902de060a007cb530206003c2048485025604f4328409f81aa036c146802b01e6008404f810f0222042c2048b530482042c095816f827a2d62026c04d0b22096a088c02b01b6043c079809f01aa0084120828d02b219940b8840d025612742ab8bd90222069c1098339162206420acc7130909043e07c82450cca06140c140f3801a05ba04fc0db01aa0a3401580110042043c204809f02b2155c5f1825b01e606742c8804c81e703cc3a8419d963207020acc1c90255027e07c82451816199413d402b80561674030851104f5018604f8b7d000206740158229013e0a342ce85990a22076413d80ef0b1e1184225844707c60ee438b83b718be040410e819b14b601841c18d7905360acc517831103690186080806901fe00bc077845d01920bdc0fd851300c221d44a081b5000a2402030c0ef036a056403080e314b221e448283110ba605841518a12833b144401585990b3a08a404f821f090a09ec1dc872d049a2eec68d807f0066020c131819d04a6321c12f845d0d82082c0af81bc833b0ee4396819d0e0e1e9a0cec3b91a362eec2208731181e082c1498bd9035e06740de421f813e0a34015859d0a2209ec38b81d9890a027a030c0611481068e38b85528057144401541958caa0632015c02b0de6028c13d402b8de600ac2bb40618ba6290a02fc061034500ae2fd80a3013e090414684ed00be07641368533043e0404209821d0a1e000404d8085032a029401589e6843f036c0d1421d80b61c9c040871717d1017e02f808301461444126405f89da0d44051809f051a1c8c17e805f0d1e0ef410e821f002a08ec1c08dda80bf1c5c20182f316f2017c37c42fd86a2027c146805b0e4e2eec38b8d1b01522eac04d80cb0d4604e204fc511013e088217dc4e916b50bde27285790abe36a2179c5730c1a1bba177c0e303522a82176c2291635095601782030532318402a8b7f0a0e0952174cbd10d1a04020f0c1e114a10b8e22d845882d309140b44029848a00a2170c20316110b7e10b8220813f167428386f30a9d01ae035809e827704ec04f42b18562027a12ac255013d009e013809e81af035c04f41af835e027a16dcbed013d0b665bb809e85af2d9404f405180a2027a06cc0d9013d05460a8809e85a711ec04f42b98572027a168c68b013d0b3e23e809e859710bc04f42c788e2027a15ec4b5013d0196032809e85431a2404f42998d42027a14bcc51013d0a06578809e84df307c04f41b7836e027a136cc15013d099635b809e84c72c3c04f425d96e6027a125cb41013d091e25e809e8483134c04f423f897e027a116c4c1013d08a62fb809e8447135c04f420d895e027a101c4ad013d078652281e1147907fe5bd809e834b027c1ed81a503fd080604f81ef168207d407c8200800f027c25f84ad01c21dbc0034201979e2a520ffc09f095a191c1fe8123189107d604f84ad167e03e435041ef813e12b45e686a101f209b20f2c09f16f600020dccaab1322088c56441ad884e027a0c1c3fb0305))) (q (q (ReplayFast.packedGroup 6 0x3ca025c327009501e6004858704c9013e007804e80cf003c2ce8229004a155452a850d04ce1c043ce40258012161c012852d05b1009600780250a6e013e0418130804b003c114804f0012161c11f8025026e10340e88457064a05240a94025801e08a402784db09ce08fc00485870a760edc1dd8083031209942028025111a16140848324809f2cb4004c2290011011657181e6801309640da800f0012013c3bc800f008a0d8c02f86d10f8d017e00780ac808b003c0224009801207fc007800900ce15c41018c61047e0f6c2e582cd00be011c24280d308821cfa02fc58317590026114800880bb100c33c812a8013019c023800100f201ec04a801700be0174004859b03ae023a00bc00f002e0282047c07b0002019c02381eb011e028204ac05f00ce011c193859b011f08ac1264009801e00242df8c9101ee06c43e283a7025615746d0407b80f2017c0338047041a03f4053859b00f60c9c0fd85bf01a501ee02f85990b36019c07e80a7041a1a4c1ac80790002011c03d81fb0b7e04ac332870f048501ee00780470b6a1d7c37580f50d9501e602f80470b36019c0e4818880eb003c3c0405f801e017c03a805d00ce08fc2aa802b0a1a091415c82cc80bf01d40e7805d0002019c5ca84850aaa14342b7807908aa112c1148cc500be30a43af8a2e80f3017403a8bad008e014a03ac067008e01d4126803d045200045a9822b0bd101d60238189074a003c076826480bb011c26d858300ba05ec1db848505510176007823f0a5614b42068411011e1274076805d17c6046a033c229001e16da023c00f0105010e021807e808b00040758760805f003c15d402589d2052c12e8d8e80230714022400f804a0294008807500f20a3405c819b02220254028802f05d2011c007402f80ea029405c819b004a0444028802b00020a3404f849f07c200440b880ff012a0b9c03d844d01820324007859f041e1d3410b82ad198a17245a68067005e0db452d8707028a236c46e8b9d106500be01280c100ea029405c819b0222014401580790022113403d828d02e203fc0648095001e167c3a68159010a0a7c10b820f0b1e07740778707146a00bc50440c180ea029405c819b004a0444028802b051a027c24f83e10022025417380790b0216d40078d79055a167a05cc075004a0a34008809f01aa0f8c04a841280eb0044080802500ea080c0b8407581720044080840b004a00ac03a40b9802204040878024805f13fc11b828b0c7e0682008c0b9004a00bc0608011001d02e6017814d018100be017827b017203e405c80a5042a16740178028817300bc02940a58172155c0528119025203e607c8cb6825302e42ab81190b3a00bc0c58033005104660178053014b009405c80a5021f0a3413c40c1805e09ea05cc025051a1214017827b0e2e0292017c02f04f9027e123810e805f027c012401b806e006c060400d801a00bc0d7408b889a068a035c48503d1015608781e700d600040458129021e0eb40fc8119090a07a410a8cb700aa346c05c8b750b2e05a208cc08b17fe01ae045810f075a08fc5c680551b8600d601a806a81170eb404580df075a046408dc485033d04665a5808b875a1214098406d8232046c3e7401783ba005c045806d037904a62428025010504261bb805e81d703ac1ed823f0406088c223848481d7077415080eb0276152408440eb83ba0a84549829903ba04a407581ea8253080c3a78ca70b95042614c8203167e1d3c09540eb83ba080c11f80eb04460f6c223868e81d70a6435982a0803316ec47c4007800e1fe404280710b6a275448580850ff201c400c87ad04ee03aa00cc5b513aa04b4075400792161fe400f886b000e00943d68c4702a9001e48587f9003e21ac0db826f006e04a41a98c4711e605541b887ad021200642b08006825b1fe4096808500e22732096c26d04d622e2075c7f911b203ac3518cbd0032176462388f281d7236409688f302aa050407585d882ab0a1c3a0414181de1fe42c7808500e231f43cb854500da020c2ab895c825b1fe40968c470bb104b646c80eb81d61a52086c10d06321e5c14382710b5e04b2086c141021a008a0a0c01f0bb216bc322410d8b5e043418c8797050e09c4096c6a3003223aa086c5af025a246c43c8d69197a1a8c141827711a223ac2e18141021a296a096c12d0dd905465738244829f0d44308414d80220a8200accc7002a169a0a2c2c5058627ba09ec34f0249048e02980390499012e544804b0ab10456185815481b30dbc368403181b200c43868dc30aa502360fd808c81e303c411e828e8223107c242410f890a0092026c245046a0132085ccb31bd9041e3a1877482071a34044826481b70aac5d180da81e71e843c740e181be0a641508a53054e2cba06fc0890541034e52282a714a502c63078bba80d707d468d824a807f13dc165806a807700ec01f826281532804157896280e7083413783530c1e02a2038c29d053e046408a406786a2085410b802b184d00f6033803d178a25aa033c03d178a121422680b1028e04fc06f806701a6038403980710ed5037e5a984cf17ea00fc2b4838901bd038624280b1028a034c097811301c203cc0378791022e04643b682d10f0d03ce2be8485089a0a8400040e181c233bc3ec40e180de33bc3bd406780ce278a06fcc4900d5) (ReplayFast.packedGroup 6 0x5c00780030f9a074c2208015009a081c56a40198032114c00b4019801e1a7c14c801906c90136007876a808b003c6b4803b016900fe00785c30f6d00ee10183db089207fa019c003001e1ebc3e6814303a617aa018c00f047e0f6c0ff802901da370c15e82cd08160382014c3db04063202011c23f001e008c1ed82031a8a11cc0288447083a0a8427583f9074202f435e803a804708fc1ed82031a8a128c0748c80803b000c091401b800617ea00cc2030ad5005e101873e802b114400a400b80160bb2004c009115d002e00580ba801b00242ab400b8a9a0022002c00f00b6346a001c0190452000c487800f0036005c00c8229001624a4438812703ce003c00b801d059e00140668023001a01fc02d8cb704f500160078005003601bc00b896b136a00346e1401d802e0834019401b847e005c1068223003208a40018001003a1fea00bc0190452200400c8229109200641148017022e24a200bc00f047e005c1148019000600144878009005224a418b8493095211e44e38cb3118a273c0b680970c422654146867b018e006c1f7859d093e274420c85e10859006e11f84b2802f000c00c8229121e00240148317001e08a400c8003121e002401489290952005c0188093003600dc0b5857109b200fc30e82b510e100c600b8019045200a400280090062025c67b88c48063003c002806f023e255200bc229003224a40028925016e005a014c085010e16d434389d4804703d40024019847e00c400c800104060a5c00ec0330909006602285b5003a00641068023010a01c44ea4019847e00140228019006200a4647801d04461184037804d009e0d041ac805304c625ac0078029006200cc6834053801e11842da8113016205842ec8970809f003c05980b112d5013642c884106c6092200cc37d06060062022c03100120c5c1888a2e806708fc02782228053003c0f3801d006200a46788879020a0d0416388588053003c18881e700620014004836305aa09fc09380c302f216b409783d310d6219418b8cd4803b08fc0148297003900a60078167008a00041888033009a00a402d872a8053003c022804d17fe059c29a8001062200cc0308028809b0014022800100de25aa019c03301a62d2c0294033801e0154004853517fe370c13d80330056085c0264055801e001416b83e3019635b407a404580620114027cc8f010208fc00780e105322f042c38d16808b003c0f381f7090a08fc02a8297148e040c08e8220808700ac021403180061ff4007800500de0df4001800903ba25ac1888a2f0642082c15d8211053e287c5298a0f04e609fc28d81c303b6197a002c00f00061edc11481b500621de4002878105a6323c3d6878303cd0016007876b0012000c3db8229036a0c442c787c7000a1eb418b8a2e8063003c3b580030f6e08a40da83110062323c3e380d90f0100c60078229036a01143b540038452000a00bc06f01c61eca001c00f0582000c2d881e6800708fc007805f00ba0be41ae82c10012000c106822308c2170c6238a5b08961c246a380670a7e152c00b81bf0b9a014c1a083430b5200c410a82bb056e21aa001c5c3047e017c027805d14b60be416080090e12000c14b820700de0e8c51882df12d9000e02f804f00ba296c1608d470e12311c17c835d08c232d4227800300ce14fc0df82a503da1d9403c884080cf034c5af827a8007311c1ae848b173a195c43c86b50bde000a02ec23f0002080c14b85c304ea296c221873e809f003c3b5800f058202d4007805f05f20d743e385c30da21de46238781009e1a8c03b87ac809f0d5c1688387024208fc007820d0062088c04580d709ea000c027805c80bf06d440085c312520b0452d8d4708f20bfc1b4805f1092045c25388f903be21c4033812f00f201bc0854079801e08fc0c6833b06660ce42a98009034e08e461b870301ee00dc0ca4067822e0b2202fc00b188e21c2027c12f08aa2e8c24280a9089e0942025c00f013a041c3e24043801e010a024c049053e01c42da80851bd5012614f80710b6a02144a0894d10b20c2c25582871152012406e89d90632246a024c29f00e20214185829f021a271a020c48503fd00ee150812b0a520f6c16d812b032e028a016c00f04aa092a012c00f0169005e01d8ba28013005c004823f176e161c5e08203004a1c5c004801719da03ac02087e4802f00242c3802d002e11945984017801e002401682270452000407280e90092011c025859d19ce005a025c009041a0232024c00900562c5200bc327002d010600781e719e2218a016c0090b0e00b400780090b0e011c0208b63082214b42aa850d0a0e056c1bb8261039a031c07840418452099c0078025001208a407480e50f3a1f140248327001e0024146859d03f6031c36980411b4101261148001004a017c023828d169609e40c94025801e08a401280090b0e012c113804907ba364403e8d1f1a660914193859d070615642d18a888093012c027802b0012012c2c38b1505b208a4004804f000206640128baf0aaa01246678326809f00242c3823f17f615c409d8baf1781012e0ff8067008e062400082070bbe00245758001008e019c027822900960ee403c81c700f501e6193875f150d012e0048aeb00ce011c114807901d201ec0e3804a80f7003c0c48c0112da267452e8a1103fa)) (q (ReplayFast.packedGroup 5 0x12408a88f8809300740108257188e243a00ec00106a2059c00e86650086024404d404380de25aa00ec01d02ce0244024827b00b6010a024c087013900b630e807501f600da015c01b04060d4407583db005a09d404580650fca1fbc17a802b044e33f46c181cb015500b60be82810ce2081c037804903a6018c119896b075a0e5c016827a8093311c07580090e46014201ac03901bd002e01a8077001500d614c80e7006a020a005c0050495000e00180490015001e0018006813b000c0a7409b80060542007c00f023d026600782fa8073000c01c4073801e01ca04bc1b30015025600180a28123003c29a408f801e000c0ba408d8006026a045c003102d021e00181848107003c6e14081801e1af2037c06f001501fe0078bba80fb000c05f407b800617d203cc00304d2002a03bc00f09e101d6679800a80cf003c68b406599f2002a030c0970015017e13f800a80bb033c00540578132002a02ac00f018d014e00780c480a3000c490404f800621fa026c00310d9011600188bc807f000c430403d8006206201dc277001500de00189448067000c497402b80062bca012c02b14a900660078003010602c404d8d06802b0f6c0ff84471902006c13781b7169e0382005c00f0f8e000c00787cd00161f240e98485002a00cc00081f90f8a119c0718127004a1edc4bd80190d9a021414a40258066007c03a400b8006003c219801500661f143e681d30056009401b800b014600345a5852f03ba00ec07187c680772aac54f8a770b8618ea01bc003001e00543e28ac3192a1f1c01d82be804b000c007803d006e1f340e980150066000422680391ad20094502878102661eda01bc00f00061f340e98015006609bc0db8057006e16d43518073158e00e406d403d801e1f1c0078003002a00ac00087c50f9a295464a81d305de00ee00a82cf169608ac00c4033804206d2013c0e31479005600a802186fa006a00ac003002a17ec007802104ea1f24237803305d60c5435185b50122009c00f8780804f003c0134033801e0dc44bd8df10d4616d4013c08502710086001800f0f9a07fc0e98021004e009600180250632055c4bd8018804b003c006808300320d3c148831503e604940ae4019801e1b3400c4021847e04fc0a3844d089e111425182e100420094006803c804b003c39180250d9a037c00c402580060c641b8834f05221b5466581250462126416d4019801e1a8c2da808513d5005e01d8d68802b003c00a87670f5e005c623877c802f000c00780150ece1ef40d487af0f9a01943cf80331846319200ac045004a006400a82a105320b8c0118030802b000c0128039007e) (q (ReplayFast.packedGroup 4 0x36740af886a800f0024001800b001e206c004800310f2011c10380690036045c6f6800d069a185c00388650c3e0c6c1ca80930dfd00460048003009d002e004800f000621e4023801b053e0c2c03685af0b6a2764017831913d6074c01e84a70099000e008801b003e002c0014011808e006c1ba8ae9000e006a006c2070055002600e80090002083400a8040801305f40378009086604d44b5809913e500260048021012a14bc01c8089054200340ee806f003a0094008801900350046037863b002204cc1b380af00ba05fa012c0391489006613781b70032259a00ec033001200740be80270042003401c8089012a0a84297806f004a01f40468003037601c404288310e0e019c4ac4027804200b45a58035004e03ec422403581f6211a019c009000200b601a80208013022c00e803f0036025c623805108560024023800d03a900ae03781648043074c529401d803a059c010802b090a07fc010402b83fe0f6c101802b088e0382015c2030102172c653824a8043059c02a802b000201bc4cd805700c2311c01b88bb0076074c4598c7d004100ae03c808f00560d1c01680fb00be0b7435a8225008900ae0b380550096266a00ec02b050a00ac00e800080430034023896e803b008400e8033009200ec47140498042007403789250956) (ReplayFast.packedGroup 2 0xd800304ea000400b8003001209d4002808b000e0004011803b0fb5001e0018275000a00a4000400583ca000e02180470006006c003826f036e03440398ae90cce01fc002831b0672004c02c813d0016086c03581a70062014a005c08700f63692003c00900060044005800f000e0bac0108095010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18072 : (runProg 6 (evenMask 217) (s18072,get4 s18072 0) p18072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s18072 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1007 24),(R (R Z7354 u40 40) u104 104),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R Z1976 u104 104),Z3318⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z5313,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1216 24),Z7695,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R (R (R Z2289 u100 100) u106 106) u124 124),Z3716⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5623 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1424,(R u49 Z2530 49),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6833,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u128 Z1639 128),(R u103 Z2816 103),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5079,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),(R (R Z7417 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2128 109),Z3454⟩,⟨⟨Z275,Z5369,Z275,Z275⟩,⟨Z1322,(R (R Z7741 u40 40) u104 104),Z1322,Z1322⟩,(R u45 Z2330 45),Z3830⟩,⟨⟨Z502,(R (R Z5703 u62 62) u126 126),Z502,Z502⟩,(R (R Z1462 u76 76) u124 124),(R u49 Z2588 49),Z4374⟩,⟨⟨Z905,Z6948,Z905,Z905⟩,Z1757,(R u49 Z2895 49),(R Z4816 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5125 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R (R Z7447 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2217,Z3547⟩,⟨⟨Z294,Z5455,Z294,Z294⟩,⟨Z1360,(R (R Z7801 u40 40) u104 104),Z1360,Z1360⟩,(R u109 Z2412 109),Z3990⟩,⟨⟨Z555,(R (R (R Z5800 u62 62) u106 106) u126 126),Z555,Z555⟩,Z1500,(R u60 Z2642 60),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨Z957,(R (R Z7173 u16 16) u80 80),Z957,Z957⟩,Z1821,(R u63 (R u60 Z3005 60) 63),(R (R Z4857 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5188 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),(R (R Z7474 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2242,Z3620⟩,⟨⟨(R u103 Z336 103),Z5538,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1408,(R u113 Z2509 113),(R Z4104 u76 76)⟩,⟨⟨(R Z588 u16 16),Z6770,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u29 Z1556 29),(R u113 Z2714 113),(R Z4735 u76 76)⟩,⟨⟨Z991,(R (R Z7257 u40 40) u104 104),Z991,Z991⟩,(R u109 (R u103 Z1911 103) 109),(R u60 Z3067 60),(R Z4940 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5017 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R Z7400 u16 16) u80 80),Z1018,Z1018⟩,(R u103 Z2021 103),Z3339⟩,⟨⟨(R u65 Z226 65),Z5323,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1221 24),(R (R Z7706 u40 40) u104 104),(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u45 Z2297 45),Z3735⟩,⟨⟨(R u65 Z440 65),(R (R Z5645 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u60 Z1428 60),(R u113 Z2550 113),Z4270⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z6857 u40 40) u104 104),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u103 Z2829 103),Z4787⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5090,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2157,Z3463⟩,⟨⟨Z282,(R (R (R Z5401 u62 62) u106 106) u126 126),Z282,Z282⟩,⟨Z1335,(R (R Z7745 u40 40) u104 104),Z1335,Z1335⟩,(R u45 Z2336 45),Z3861⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5736 u62 62) u106 106) u126 126),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u29 Z1468 29),(R u113 Z2602 113),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨Z921,(R (R Z7001 u40 40) u104 104),Z921,Z921⟩,(R (R Z1762 u100 100) u106 106),(R u113 Z2934 113),Z4827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5146 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,(R (R Z7455 u16 16) u80 80),Z1146,Z1146⟩,Z2222,Z3572⟩,⟨⟨Z298,(R (R (R Z5471 u62 62) u100 100) u126 126),Z298,Z298⟩,⟨Z1383,(R (R Z7806 u40 40) u104 104),Z1383,Z1383⟩,Z2435,(R (R Z4042 u62 62) u126 126)⟩,⟨⟨(R Z559 u76 76),(R Z5843 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1505 29),Z2651,(R Z4596 u106 106)⟩,⟨⟨Z967,(R (R Z7192 u16 16) u80 80),Z967,Z967⟩,Z1828,Z3041,(R (R Z4892 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5233 u62 62) u126 126),Z141,Z141⟩,⟨(R u24 Z1204 24),(R (R Z7483 u16 16) u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u60 Z2248 60),Z3642⟩,⟨⟨(R u103 Z345 103),(R Z5568 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1412,(R u113 Z2513 113),(R (R (R Z4116 u62 62) u76 76) u126 126)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z6782 u16 16) u80 80),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u63 (R u29 Z1566 29) 63),Z2763,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u24 Z995 24),Z7275,(R u24 Z995 24),(R u24 Z995 24)⟩,(R Z1946 u40 40),(R (R u60 Z3075 60) u64 64),(R (R (R Z4964 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5045 u62 62) u76 76) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R (R Z7404 u16 16) u80 80),Z1029,Z1029⟩,(R (R u103 Z2026 103) u104 104),Z3424⟩,⟨⟨(R Z244 u77 77),Z5335,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),(R (R Z7710 u40 40) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3758⟩,⟨⟨(R Z455 u77 77),(R Z5666 u100 100),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u60 Z1432 60),(R u113 Z2554 113),Z4318⟩,⟨⟨(R Z776 u77 77),(R (R Z6861 u40 40) u104 104),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u113 (R u65 Z1701 65) 113),(R u24 Z2844 24),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R (R Z7437 u16 16) u80 80),Z1091,Z1091⟩,Z2162,Z3489⟩,⟨⟨Z286,Z5420,Z286,Z286⟩,⟨Z1345,(R (R Z7771 u40 40) u104 104),Z1345,Z1345⟩,(R u109 Z2364 109),Z3868⟩,⟨⟨Z517,(R (R (R Z5759 u62 62) u100 100) u126 126),Z517,Z517⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2612 113),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z927,(R (R Z7013 u40 40) u104 104),Z927,Z927⟩,(R Z1787 u39 39),(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5161,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2229,Z3591⟩,⟨⟨Z317,(R (R (R Z5492 u62 62) u106 106) u126 126),Z317,Z317⟩,⟨Z1389,(R (R Z7813 u40 40) u104 104),Z1389,Z1389⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4058 u76 76)⟩,⟨⟨(R Z563 u76 76),(R (R Z5858 u62 62) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1528 93),(R Z2676 u124 124),(R (R (R Z4667 u62 62) u106 106) u126 126)⟩,⟨⟨Z980,(R (R Z7196 u16 16) u80 80),Z980,Z980⟩,Z1838,(R (R Z3050 u124 124) u127 127),(R Z4910 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z5266 u62 62) u126 126),Z160,Z160⟩,⟨(R u24 Z1208 24),Z7517,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u60 Z2254 60),Z3652⟩,⟨⟨Z354,Z5587,Z354,Z354⟩,Z1416,(R u113 Z2517 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R Z696 u13 13),(R (R Z6790 u16 16) u80 80),(R Z696 u13 13),(R Z696 u13 13)⟩,(R u93 Z1580 93),Z2776,Z4755⟩,⟨⟨Z999,(R (R Z7296 u16 16) u80 80),Z999,Z999⟩,Z1968,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4979 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5069,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R (R Z7408 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2083,Z3434⟩,⟨⟨Z262,(R Z5345 u106 106),Z262,Z262⟩,⟨(R u93 Z1293 93),Z7720,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2318 109),Z3765⟩,⟨⟨Z475,(R Z5689 u106 106),Z475,Z475⟩,Z1444,Z2574,Z4354⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6935 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1723,(R u128 Z2868 128),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R (R Z7441 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2199,Z3498⟩,⟨⟨Z290,(R (R Z5441 u62 62) u126 126),Z290,Z290⟩,⟨Z1356,(R (R Z7797 u40 40) u104 104),Z1356,Z1356⟩,(R u45 Z2395 45),Z3882⟩,⟨⟨Z536,(R Z5775 u100 100),Z536,Z536⟩,(R u93 Z1489 93),(R u113 Z2616 113),(R (R Z4507 u62 62) u126 126)⟩,⟨⟨Z933,(R (R Z7080 u16 16) u80 80),Z933,Z933⟩,(R u103 Z1809 103),(R (R Z2997 u106 106) u126 126),(R Z4849 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5176 u62 62) u106 106) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1193,Z1193⟩,Z2237,Z3615⟩,⟨⟨Z332,(R (R Z5519 u62 62) u126 126),Z332,Z332⟩,⟨Z1395,Z7840,Z1395,Z1395⟩,(R u49 Z2505 49),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨Z579,(R (R Z6749 u16 16) u80 80),Z579,Z579⟩,(R u93 Z1534 93),(R (R Z2680 u100 100) u124 124),(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z986,Z7245,Z986,Z986⟩,(R Z1844 u40 40),(R u60 Z3060 60),(R Z4921 u76 76)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5296 u62 62) u106 106) u126 126),Z173,Z173⟩,⟨(R u24 Z1212 24),(R (R Z7605 u40 40) u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u60 Z2258 60),Z3708⟩,⟨⟨Z380,(R (R Z5606 u62 62) u126 126),Z380,Z380⟩,(R u60 Z1420 60),Z2522,Z4194⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z6807,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u93 Z1591 93),(R Z2785 u126 126),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨Z1003,Z7330,Z1003,Z1003⟩,(R Z1972 u104 104),(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),(R (R (R Z4989 u62 62) u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1008 24),(R (R Z7362 u40 40) u104 104),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u103 Z2015 103),Z3323⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z5316,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1217 24),Z7698,(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3719⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5633 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1425,(R u49 Z2531 49),Z4254⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6840 u40 40) u104 104),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u128 Z1645 128),(R u103 Z2819 103),Z4784⟩⟩,⟨⟨⟨Z35,(R Z5081 u106 106),Z35,Z35⟩,⟨Z1042,(R (R Z7418 u16 16) u80 80),Z1042,Z1042⟩,(R Z2133 u106 106),Z3455⟩,⟨⟨Z276,(R (R Z5371 u62 62) u126 126),Z276,Z276⟩,⟨Z1327,(R (R Z7742 u40 40) u104 104),Z1327,Z1327⟩,(R u45 Z2331 45),Z3854⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5715 u62 62) u100 100) u126 126),(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1463 u76 76) u124 124),(R u49 Z2589 49),Z4378⟩,⟨⟨Z906,Z6952,Z906,Z906⟩,(R (R Z1759 u100 100) u106 106),(R u113 Z2921 113),Z4817⟩⟩,⟨⟨⟨Z87,Z5129,Z87,Z87⟩,⟨(R Z1143 u88 88),(R (R Z7450 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2218,Z3564⟩,⟨⟨Z295,Z5460,Z295,Z295⟩,⟨Z1369,(R (R Z7803 u40 40) u104 104),Z1369,Z1369⟩,(R u109 (R u103 Z2419 103) 109),Z3994⟩,⟨⟨Z556,(R (R Z5805 u62 62) u126 126),Z556,Z556⟩,(R u29 Z1501 29),(R u60 Z2645 60),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z958,(R (R Z7188 u16 16) u80 80),Z958,Z958⟩,Z1822,(R u63 (R u60 Z3006 60) 63),(R (R (R Z4866 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5206 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),(R (R Z7476 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2244,Z3632⟩,⟨⟨(R u103 Z341 103),(R (R Z5540 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1409,(R u113 Z2510 113),(R (R (R Z4113 u62 62) u76 76) u126 126)⟩,⟨⟨(R Z590 u16 16),(R (R Z6771 u40 40) u104 104),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u63 (R u29 Z1557 29) 63),(R Z2731 u125 125),(R Z4738 u76 76)⟩,⟨⟨Z992,(R (R Z7266 u40 40) u104 104),Z992,Z992⟩,(R u109 (R u103 Z1912 103) 109),(R u60 Z3068 60),(R Z4941 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5019 u62 62) u76 76) u100 100) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z7401 u16 16) u80 80),Z1023,Z1023⟩,(R u103 Z2022 103),Z3357⟩,⟨⟨(R u65 Z227 65),(R (R Z5325 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1224 24),(R (R Z7707 u40 40) u104 104),(R u24 Z1224 24),(R u24 Z1224 24)⟩,(R u45 Z2298 45),Z3737⟩,⟨⟨(R u65 Z441 65),(R (R Z5648 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u60 Z1429 60),(R u113 Z2551 113),(R (R Z4306 u62 62) u126 126)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6858 u40 40) u104 104),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R u103 Z2832 103),Z4788⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5091,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2158,Z3465⟩,⟨⟨Z283,(R (R Z5406 u62 62) u126 126),Z283,Z283⟩,⟨Z1336,(R (R Z7746 u40 40) u104 104),Z1336,Z1336⟩,(R u45 Z2338 45),Z3863⟩,⟨⟨(R Z510 u106 106),(R (R Z5741 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u29 Z1469 29),(R u113 Z2603 113),(R Z4431 u100 100)⟩,⟨⟨Z922,(R (R Z7009 u40 40) u104 104),Z922,Z922⟩,(R Z1763 u106 106),(R Z2942 u125 125),(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5150 u100 100) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R (R Z7456 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2223,Z3575⟩,⟨⟨Z299,Z5477,Z299,Z299⟩,⟨Z1384,(R (R Z7808 u40 40) u104 104),Z1384,Z1384⟩,(R (R Z2456 u40 40) u64 64),(R (R Z4043 u62 62) u126 126)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5845 u62 62) u106 106) u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u29 Z1506 29),Z2661,(R (R Z4614 u62 62) u126 126)⟩,⟨⟨Z968,(R (R Z7193 u16 16) u80 80),Z968,Z968⟩,Z1832,(R (R Z3046 u124 124) u127 127),(R (R Z4896 u62 62) u126 126)⟩⟩,⟨⟨⟨Z150,(R (R Z5245 u62 62) u126 126),Z150,Z150⟩,⟨(R u24 Z1205 24),Z7490,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u60 Z2250 60),Z3644⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1413,(R u113 Z2514 113),(R Z4151 u100 100)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u29 Z1567 29),Z2764,(R (R (R Z4749 u62 62) u76 76) u126 126)⟩,⟨⟨(R u24 Z996 24),Z7280,(R u24 Z996 24),(R u24 Z996 24)⟩,Z1956,(R (R u60 Z3077 60) u64 64),(R (R Z4969 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5047 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z7405 u16 16) u80 80),Z1030,Z1030⟩,(R (R u103 Z2027 103) u104 104),Z3427⟩,⟨⟨Z247,(R (R Z5338 u62 62) u126 126),Z247,Z247⟩,⟨(R u93 Z1286 93),Z7712,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2313 109),Z3759⟩,⟨⟨Z459,(R Z5668 u100 100),Z459,Z459⟩,(R u60 Z1433 60),(R u113 Z2555 113),Z4322⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6869,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u113 (R u65 Z1704 65) 113),(R u24 Z2847 24),(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5103,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z7438 u16 16) u80 80),Z1095,Z1095⟩,Z2189,Z3491⟩,⟨⟨Z287,Z5422,Z287,Z287⟩,⟨Z1349,(R (R Z7772 u40 40) u104 104),Z1349,Z1349⟩,(R u63 (R u45 Z2385 45) 63),Z3875⟩,⟨⟨Z518,(R (R Z5769 u100 100) u106 106),Z518,Z518⟩,(R u93 Z1484 93),(R u113 Z2613 113),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨Z930,Z7017,Z930,Z930⟩,Z1789,(R (R Z2994 u124 124) u126 126),Z4840⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5163 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1161,Z1161⟩,Z2230,Z3596⟩,⟨⟨Z328,(R (R Z5497 u62 62) u126 126),Z328,Z328⟩,⟨Z1390,Z7820,Z1390,Z1390⟩,(R u128 Z2467 128),(R Z4062 u76 76)⟩,⟨⟨Z567,(R (R Z5864 u62 62) u126 126),Z567,Z567⟩,(R u93 Z1529 93),(R Z2677 u100 100),(R (R (R Z4668 u62 62) u106 106) u126 126)⟩,⟨⟨Z983,(R (R Z7198 u16 16) u80 80),Z983,Z983⟩,(R Z1840 u40 40),(R u60 Z3054 60),(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5275 u62 62) u100 100) u126 126),Z161,Z161⟩,⟨(R u24 Z1209 24),Z7547,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2255,Z3656⟩,⟨⟨(R u24 Z356 24),(R (R Z5596 u62 62) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,(R u60 Z1417 60),(R u113 Z2518 113),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z6793,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u93 Z1581 93),(R Z2781 u126 126),Z4756⟩,⟨⟨(R u24 Z1000 24),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z1969,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5071 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u45 Z2084 45),Z3437⟩,⟨⟨Z263,(R (R Z5350 u62 62) u126 126),Z263,Z263⟩,⟨(R u93 Z1299 93),Z7721,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2319 109),Z3799⟩,⟨⟨Z478,(R (R (R Z5691 u62 62) u106 106) u126 126),Z478,Z478⟩,Z1450,(R u49 Z2579 49),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1725,(R u128 Z2871 128),Z4809⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5117 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R (R Z7444 u16 16) u80 80),Z1128,Z1128⟩,Z2209,Z3505⟩,⟨⟨Z291,Z5445,Z291,Z291⟩,⟨Z1357,(R (R Z7798 u40 40) u104 104),Z1357,Z1357⟩,(R u63 (R u45 Z2398 45) 63),Z3883⟩,⟨⟨Z550,(R (R (R Z5777 u62 62) u100 100) u126 126),Z550,Z550⟩,(R u93 Z1490 93),(R u113 Z2617 113),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z934,(R (R Z7129 u40 40) u104 104),Z934,Z934⟩,(R u103 Z1810 103),(R (R (R Z2998 u106 106) u124 124) u126 126),Z4850⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5181 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2239,Z3616⟩,⟨⟨(R u103 Z333 103),Z5521,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1396,(R u113 Z2506 113),(R (R Z4095 u76 76) u106 106)⟩,⟨⟨Z580,(R (R Z6756 u40 40) u104 104),Z580,Z580⟩,Z1553,(R u49 Z2682 49),(R (R Z4714 u62 62) u126 126)⟩,⟨⟨Z988,(R (R Z7249 u40 40) u104 104),Z988,Z988⟩,(R u109 (R u103 Z1899 103) 109),(R u60 Z3061 60),(R Z4923 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5301 u62 62) u126 126),Z179,Z179⟩,⟨(R u24 Z1213 24),(R (R Z7606 u40 40) u104 104),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u60 Z2259 60),Z3710⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5610 u100 100) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1421,(R u49 Z2525 49),Z4198⟩,⟨⟨(R Z722 u77 77),Z6809,(R Z722 u77 77),(R Z722 u77 77)⟩,(R u93 Z1593 93),(R Z2786 u126 126),Z4768⟩,⟨⟨Z1004,Z7344,Z1004,Z1004⟩,(R Z1973 u104 104),(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),(R Z4991 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5015 u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,(R (R Z7371 u40 40) u104 104),Z1009,Z1009⟩,(R u103 Z2016 103),Z3328⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z5318,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1218 24),Z7703,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),Z3722⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u60 Z1426 60),(R u49 Z2532 49),Z4258⟩,⟨⟨(R Z750 u13 13),(R (R Z6848 u40 40) u104 104),(R Z750 u13 13),(R Z750 u13 13)⟩,(R (R Z1653 u80 80) u88 88),Z2820,Z4785⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5086 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2150,Z3460⟩,⟨⟨Z277,(R (R (R Z5380 u62 62) u100 100) u126 126),Z277,Z277⟩,⟨Z1330,(R (R Z7743 u40 40) u104 104),Z1330,Z1330⟩,(R u45 Z2333 45),Z3859⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5723 u62 62) u126 126),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R (R Z1464 u76 76) u124 124),(R u49 Z2590 49),Z4406⟩,⟨⟨Z907,(R (R Z6984 u40 40) u104 104),Z907,Z907⟩,(R (R Z1760 u100 100) u106 106),(R u113 Z2928 113),(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5139,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2219,Z3566⟩,⟨⟨Z296,(R (R Z5462 u62 62) u126 126),Z296,Z296⟩,⟨Z1370,(R (R Z7804 u40 40) u104 104),Z1370,Z1370⟩,(R u109 Z2421 109),Z4006⟩,⟨⟨Z557,(R (R Z5812 u62 62) u126 126),Z557,Z557⟩,(R u29 Z1502 29),(R u60 Z2646 60),(R (R (R Z4583 u62 62) u100 100) u126 126)⟩,⟨⟨Z959,(R (R Z7189 u16 16) u80 80),Z959,Z959⟩,Z1826,(R u60 Z3009 60),(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5220 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),(R (R Z7480 u16 16) u80 80),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u60 Z2245 60),Z3639⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1410,(R u113 Z2511 113),(R (R (R Z4114 u62 62) u76 76) u126 126)⟩,⟨⟨(R Z591 u16 16),(R (R Z6779 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u29 Z1564 29),Z2734,(R Z4739 u76 76)⟩,⟨⟨Z993,(R (R Z7267 u40 40) u104 104),Z993,Z993⟩,Z1924,(R u60 Z3072 60),(R (R (R Z4950 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,(R (R Z7402 u16 16) u80 80),Z1024,Z1024⟩,(R (R u103 Z2024 103) u104 104),Z3359⟩,⟨⟨(R u65 Z232 65),Z5329,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1227 24),(R (R Z7708 u40 40) u104 104),(R u24 Z1227 24),(R u24 Z1227 24)⟩,(R u45 Z2302 45),Z3741⟩,⟨⟨(R u65 Z446 65),(R Z5653 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1430,(R u113 Z2552 113),(R (R Z4308 u62 62) u126 126)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6859 u40 40) u104 104),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R Z2835 u127 127),(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2159,Z3467⟩,⟨⟨Z284,(R (R Z5410 u62 62) u126 126),Z284,Z284⟩,⟨Z1337,(R (R Z7769 u40 40) u104 104),Z1337,Z1337⟩,(R u109 Z2357 109),Z3864⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5745 u62 62) u126 126),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u29 Z1473 29),(R u113 Z2604 113),(R Z4443 u106 106)⟩,⟨⟨Z923,(R (R Z7011 u40 40) u104 104),Z923,Z923⟩,Z1765,Z2946,(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),(R (R Z7457 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2224,Z3578⟩,⟨⟨Z300,(R (R Z5479 u62 62) u126 126),Z300,Z300⟩,⟨Z1385,(R (R Z7809 u40 40) u104 104),Z1385,Z1385⟩,(R (R Z2457 u16 16) u40 40),(R (R Z4044 u62 62) u126 126)⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5848 u62 62) u106 106) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u29 Z1508 29),Z2667,(R (R Z4615 u62 62) u126 126)⟩,⟨⟨Z969,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z969,Z969⟩,Z1833,(R (R Z3047 u124 124) u127 127),(R (R Z4899 u62 62) u126 126)⟩⟩,⟨⟨⟨Z158,Z5254,Z158,Z158⟩,⟨(R u24 Z1206 24),Z7495,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2251,Z3649⟩,⟨⟨Z347,(R (R Z5575 u62 62) u126 126),Z347,Z347⟩,Z1414,(R u113 Z2515 113),(R Z4163 u106 106)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z6786 u16 16) u80 80),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u63 (R u29 Z1568 29) 63),Z2772,Z4752⟩,⟨⟨Z997,Z7284,Z997,Z997⟩,Z1957,(R (R u60 Z3078 60) u64 64),(R Z4974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5049 u62 62) u76 76) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R (R Z7406 u16 16) u80 80),Z1031,Z1031⟩,(R (R u103 Z2028 103) u104 104),Z3432⟩,⟨⟨Z256,Z5340,Z256,Z256⟩,⟨(R u93 Z1287 93),Z7715,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2314 109),Z3762⟩,⟨⟨Z471,(R (R (R Z5670 u62 62) u100 100) u126 126),Z471,Z471⟩,Z1440,(R u113 Z2556 113),Z4326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6902 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u113 (R u65 Z1705 65) 113),(R u24 Z2853 24),Z4799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5105 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1107 24),(R (R Z7439 u16 16) u80 80),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2197,Z3495⟩,⟨⟨Z288,Z5426,Z288,Z288⟩,⟨Z1354,(R (R Z7773 u40 40) u104 104),Z1354,Z1354⟩,(R u45 Z2386 45),Z3880⟩,⟨⟨Z519,(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),Z519,Z519⟩,(R u93 Z1485 93),(R u113 Z2614 113),(R Z4476 u100 100)⟩,⟨⟨Z931,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z931,Z931⟩,(R Z1791 u39 39),(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5173 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1187,Z1187⟩,Z2235,Z3613⟩,⟨⟨(R u103 Z330 103),(R (R Z5501 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1391,Z7821,Z1391,Z1391⟩,(R u128 Z2473 128),(R Z4066 u76 76)⟩,⟨⟨Z568,(R (R Z6716 u16 16) u80 80),Z568,Z568⟩,(R u93 Z1531 93),(R (R Z2678 u100 100) u124 124),(R (R Z4702 u62 62) u126 126)⟩,⟨⟨Z984,(R (R Z7199 u16 16) u80 80),Z984,Z984⟩,Z1842,(R u60 Z3055 60),(R Z4916 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z5283 u62 62) u126 126),Z162,Z162⟩,⟨(R u24 Z1210 24),Z7582,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u60 Z2256 60),Z3675⟩,⟨⟨(R u24 Z359 24),(R Z5601 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,Z1418,(R u113 Z2519 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6795,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u93 Z1582 93),(R Z2782 u126 126),Z4757⟩,⟨⟨(R u24 Z1001 24),Z7318,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z1970,(R u63 (R Z3237 u61 61) 63),(R (R Z4981 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5073,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R (R Z7414 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2121 109),Z3451⟩,⟨⟨Z265,Z5352,Z265,Z265⟩,⟨Z1304,Z7730,Z1304,Z1304⟩,(R u109 Z2322 109),Z3800⟩,⟨⟨Z480,(R (R Z5696 u62 62) u126 126),Z480,Z480⟩,(R Z1460 u76 76),(R u49 Z2586 49),(R (R Z4363 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6939 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1736,(R u128 Z2877 128),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5118,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1131,Z1131⟩,Z2210,Z3506⟩,⟨⟨Z292,Z5450,Z292,Z292⟩,⟨Z1358,(R (R Z7799 u40 40) u104 104),Z1358,Z1358⟩,(R u109 Z2409 109),Z3885⟩,⟨⟨Z551,(R (R (R Z5781 u62 62) u100 100) u126 126),Z551,Z551⟩,(R u93 Z1493 93),Z2626,Z4538⟩,⟨⟨Z936,Z7134,Z936,Z936⟩,(R Z1815 u100 100),Z2999,(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5183,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R (R Z7468 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2240,Z3618⟩,⟨⟨Z334,(R Z5525 u106 106),Z334,Z334⟩,Z1406,(R u113 Z2507 113),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z581,Z6758,Z581,Z581⟩,(R u29 Z1554 29),(R u113 Z2708 113),(R (R Z4715 u62 62) u126 126)⟩,⟨⟨Z989,Z7250,Z989,Z989⟩,(R u109 Z1905 109),(R u60 Z3062 60),(R (R (R Z4935 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5305 u62 62) u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1214 24),(R (R Z7609 u40 40) u104 104),(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R u60 Z2261 60),Z3712⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z5615 u62 62) u100 100) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u60 Z1422 60),(R u49 Z2528 49),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z724,(R (R Z6810 u40 40) u104 104),Z724,Z724⟩,Z1606,Z2787,Z4773⟩,⟨⟨Z1005,Z7346,Z1005,Z1005⟩,(R Z1974 u104 104),(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),(R (R (R Z5000 u62 62) u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5016 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1017,(R (R Z7398 u16 16) u80 80),Z1017,Z1017⟩,(R u103 Z2019 103),Z3333⟩,⟨⟨(R u65 Z221 65),Z5322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1220 24),(R (R Z7705 u40 40) u104 104),(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),Z3733⟩,⟨⟨(R u65 Z434 65),(R (R Z5641 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1427,(R u113 Z2549 113),Z4266⟩,⟨⟨Z767,(R (R Z6856 u40 40) u104 104),Z767,Z767⟩,(R u49 (R u1 Z1669 1) 49),(R u103 Z2823 103),Z4786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5088,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2156,Z3462⟩,⟨⟨Z281,(R (R Z5388 u62 62) u126 126),Z281,Z281⟩,⟨Z1333,(R (R Z7744 u40 40) u104 104),Z1333,Z1333⟩,(R u45 Z2334 45),Z3860⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5734 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R (R Z1465 u76 76) u124 124),(R u49 Z2591 49),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z920,Z6987,Z920,Z920⟩,(R Z1761 u100 100),(R u113 Z2933 113),(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5141 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R (R Z7454 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2220,Z3570⟩,⟨⟨Z297,(R Z5469 u100 100),Z297,Z297⟩,⟨Z1382,(R (R Z7805 u40 40) u104 104),Z1382,Z1382⟩,(R u109 (R u103 Z2423 103) 109),Z4034⟩,⟨⟨Z558,(R (R (R Z5841 u62 62) u106 106) u126 126),Z558,Z558⟩,(R u29 Z1503 29),(R u60 Z2648 60),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨Z960,(R (R Z7191 u16 16) u80 80),Z960,Z960⟩,Z1827,(R u63 Z3018 63),(R (R (R Z4887 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5231,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),(R (R Z7481 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2246,Z3641⟩,⟨⟨(R u103 Z344 103),(R Z5567 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1411,(R u113 Z2512 113),(R (R (R Z4115 u62 62) u76 76) u126 126)⟩,⟨⟨Z671,(R (R Z6780 u16 16) u80 80),Z671,Z671⟩,(R u29 Z1565 29),Z2750,(R Z4740 u76 76)⟩,⟨⟨(R u24 Z994 24),(R (R Z7269 u40 40) u104 104),(R u24 Z994 24),(R u24 Z994 24)⟩,Z1943,(R (R u60 Z3074 60) u64 64),(R Z4961 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5037 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z1025,Z1025⟩,(R (R u103 Z2025 103) u104 104),Z3413⟩,⟨⟨(R u65 Z233 65),(R Z5330 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R (R Z7709 u40 40) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2306 45),Z3756⟩,⟨⟨(R u65 Z447 65),(R (R Z5661 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u60 Z1431 60),(R u113 Z2553 113),Z4314⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z6860 u40 40) u104 104),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2840,Z4790⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5100 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2160,Z3488⟩,⟨⟨Z285,(R (R Z5413 u62 62) u126 126),Z285,Z285⟩,⟨Z1344,(R (R Z7770 u40 40) u104 104),Z1344,Z1344⟩,(R u109 Z2359 109),Z3866⟩,⟨⟨Z512,(R (R Z5748 u62 62) u126 126),Z512,Z512⟩,(R u29 Z1477 29),(R u113 Z2605 113),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z926,(R (R Z7012 u40 40) u104 104),Z926,Z926⟩,(R Z1786 u39 39),(R u60 Z2962 60),Z4838⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5158 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),(R (R Z7458 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2225,Z3589⟩,⟨⟨Z308,(R Z5490 u106 106),Z308,Z308⟩,⟨Z1388,(R (R Z7812 u40 40) u104 104),Z1388,Z1388⟩,(R (R Z2458 u16 16) u64 64),(R Z4051 u76 76)⟩,⟨⟨(R Z562 u76 76),(R (R Z5855 u62 62) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1527 93),(R (R Z2675 u100 100) u124 124),(R (R (R Z4666 u62 62) u106 106) u126 126)⟩,⟨⟨Z979,(R (R Z7195 u16 16) u80 80),Z979,Z979⟩,Z1834,(R (R Z3048 u124 124) u127 127),(R Z4904 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5256 u62 62) u126 126),Z159,Z159⟩,⟨(R u24 Z1207 24),Z7516,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u60 Z2252 60),Z3651⟩,⟨⟨Z353,(R (R Z5579 u62 62) u126 126),Z353,Z353⟩,Z1415,(R u113 Z2516 113),Z4171⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z6787 u16 16) u80 80),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u63 (R u29 Z1569 29) 63),Z2773,Z4754⟩,⟨⟨Z998,(R (R Z7294 u16 16) u80 80),Z998,Z998⟩,Z1960,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4977 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,(R (R Z7407 u16 16) u80 80),Z1035,Z1035⟩,(R u103 Z2029 103),Z3433⟩,⟨⟨Z261,Z5341,Z261,Z261⟩,⟨(R u93 Z1292 93),Z7716,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2315 109),Z3763⟩,⟨⟨Z472,(R (R Z5678 u62 62) u126 126),Z472,Z472⟩,Z1441,(R u113 Z2558 113),Z4346⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1712,Z2867,Z4802⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5110,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R (R Z7440 u16 16) u80 80),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2198,Z3496⟩,⟨⟨Z289,Z5427,Z289,Z289⟩,⟨Z1355,(R (R Z7774 u40 40) u104 104),Z1355,Z1355⟩,(R u63 (R u45 Z2394 45) 63),Z3881⟩,⟨⟨Z522,(R Z5774 u100 100),Z522,Z522⟩,(R u93 Z1486 93),(R u113 Z2615 113),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z932,(R (R Z7079 u16 16) u80 80),Z932,Z932⟩,(R u103 Z1808 103),(R (R Z2996 u106 106) u124 124),(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5174 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1192,Z1192⟩,Z2236,Z3614⟩,⟨⟨Z331,(R (R Z5504 u62 62) u126 126),Z331,Z331⟩,⟨Z1394,Z7830,Z1394,Z1394⟩,(R (R Z2483 u80 80) u104 104),(R Z4074 u76 76)⟩,⟨⟨Z574,(R (R Z6723 u40 40) u104 104),Z574,Z574⟩,(R u93 Z1532 93),(R (R Z2679 u100 100) u124 124),(R (R Z4703 u62 62) u126 126)⟩,⟨⟨Z985,Z7243,Z985,Z985⟩,(R Z1843 u40 40),(R u60 Z3056 60),(R (R (R Z4919 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨Z164,(R Z5294 u106 106),Z164,Z164⟩,⟨(R u24 Z1211 24),(R (R Z7589 u40 40) u104 104),(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z2257,Z3707⟩,⟨⟨(R u24 Z365 24),Z5603,(R u24 Z365 24),(R u24 Z365 24)⟩,Z1419,(R u113 Z2521 113),Z4190⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6800,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u93 Z1590 93),(R Z2784 u126 126),(R Z4761 u106 106)⟩,⟨⟨(R u24 Z1002 24),Z7323,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R Z1971 u104 104),(R u128 Z3310 128),(R Z4986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5075,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2122 109),Z3452⟩,⟨⟨Z267,(R Z5363 u100 100),Z267,Z267⟩,⟨Z1307,(R (R Z7733 u40 40) u104 104),Z1307,Z1307⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3823⟩,⟨⟨Z491,(R (R Z5700 u62 62) u126 126),Z491,Z491⟩,(R Z1461 u124 124),(R u49 Z2587 49),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z894,(R (R Z6941 u16 16) u80 80),Z894,Z894⟩,Z1737,(R (R Z2889 u88 88) u104 104),Z4815⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R (R Z7446 u16 16) u80 80),Z1140,Z1140⟩,Z2212,Z3546⟩,⟨⟨Z293,(R (R Z5452 u62 62) u126 126),Z293,Z293⟩,⟨Z1359,(R (R Z7800 u40 40) u104 104),Z1359,Z1359⟩,(R u109 (R u103 Z2410 103) 109),Z3886⟩,⟨⟨Z554,(R (R (R Z5784 u62 62) u100 100) u126 126),Z554,Z554⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z2628,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z941,(R (R Z7145 u40 40) u104 104),Z941,Z941⟩,Z1820,(R u63 (R u60 Z3004 60) 63),Z4854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5185 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R (R Z7471 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2241,Z3619⟩,⟨⟨(R u103 Z335 103),(R Z5532 u100 100),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1407,(R u113 Z2508 113),(R Z4099 u76 76)⟩,⟨⟨Z585,Z6766,Z585,Z585⟩,(R u29 Z1555 29),(R u113 Z2713 113),(R Z4733 u76 76)⟩,⟨⟨(R u24 Z990 24),Z7254,(R u24 Z990 24),(R u24 Z990 24)⟩,(R u109 Z1906 109),(R u60 Z3066 60),(R Z4939 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5308 u62 62) u126 126),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1215 24),(R (R Z7689 u40 40) u104 104),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u60 Z2262 60),Z3713⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5618 u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u60 Z1423 60),(R u49 Z2529 49),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6812,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R (R Z1629 u16 16) u64 64),(R u63 Z2796 63),(R Z4777 u106 106)⟩,⟨⟨(R u24 Z1006 24),Z7351,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1975,(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z5005 u76 76) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18072 ok18072)
