import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31174 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3391829) (lf 91269531746326) (lf 548871)) (node (lf 88255274414891845003001860) (lf 774704900767711248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 810734801861902366) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040927463) (lf 1135030259721961550) (lf 16040927463) (lf 16040927463))) (node (node (lf 22541666230281) (lf 13086556176) (lf 135255768875116) (lf 22541666230281)) (node (lf 15906218149) (lf 13422362640) (lf 15906218149) (lf 15906218149)) (node (lf 14027399305) (lf 1008916274136809512) (lf 14027399305) (lf 14027399305)) (node (lf 13503516619794991923246) (lf 11141079078) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1224988445433233416) (lf 864780749256523806) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759956) (lf 918817892505059352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 8265105209906579554348) (lf 14430134423) (lf 14430134423)) (node (lf 2056435) (lf 17181925584) (lf 2056435) (lf 2056435))) (node (node (lf 7896026202252887867526) (lf 918839888039215168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 100066027552796) (lf 516147) (lf 516147)) (node (lf 123160269340830) (lf 123157382692916) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490079) (lf 1153049057083326472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3375457) (lf 9076870023447705403414) (lf 1335443)) (node (lf 127005875364007) (lf 86867055984656) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 7896125284738862252062) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 138552827412566) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 702645109250031640) (lf 1153055656032239652) (lf 9597722763)) (node (lf 11745419407) (lf 138546787516432) (lf 11745419407) (lf 11745419407)) (node (lf 12249124504285601153036) (lf 688168) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 15973179502) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 98966985670696) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 6641539521041959993372) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034024088) (lf 8265006131814288850990) (lf 15034024088) (lf 15034024088)) (node (lf 17249042656) (lf 8559928836122088685576) (lf 17249042656) (lf 17249042656))) (node (node (lf 10268893321) (lf 13690830915) (lf 10268893321) (lf 10268893321)) (node (lf 2056383) (lf 963856087936253980) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 1008906379606097974) (lf 843843) (lf 843843)) (node (lf 3506477) (lf 936849886958518284) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 17181229094) (lf 10000375941)) (node (lf 57727112224777) (lf 94563637493776) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834057990151) (lf 1008893185466564638) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 138002669043720) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 83570400452632) (lf 9003056044246666379320) (lf 112710479093899)) (node (lf 7717937171) (lf 810731499300388888) (lf 7717937171) (lf 7717937171)) (node (lf 8707854109071898132620) (lf 7527082324569524437036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461493) (lf 140754334023716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702645114753925252) (lf 94568939421740) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655861) (lf 85767544438812) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 123156980039726) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 107761266884616) (lf 3449251) (lf 3449251))) (node (node (lf 10478164980977407000588) (lf 1335380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 810734797835272222) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 8265105220901695832128) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 130851414065166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 13960265798) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 1008905279020367888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477220814650114056) (lf 900818886352863272) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139104127590573) (lf 1130512367651176462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789811215) (lf 918820090991370268) (lf 1099005866386817128) (lf 43432789811215)) (node (lf 101716973740197) (lf 7895990173451506008088) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771729391762) (lf 7896071249239915102252) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805928128694) (lf 1130537659237564472) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615582834835) (lf 98966985932852) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 7084333436405832597532) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 9298077846437966217268) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 8707610875103090622472) (lf 3277077) (lf 3277077))) (node (node (lf 999886538786652302) (lf 16913031292) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1008918473160163404) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 936831195797438484) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 127553416003606) (lf 1106053)) (node (lf 810742502000967812) (lf 85767544340496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559225) (lf 8264961087021922041886) (lf 12953559225) (lf 12953559225)) (node (lf 16577847527) (lf 117655261069396) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 100059182293008) (lf 135256305746036) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 13690830864) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1008918473160097832) (lf 1663051) (lf 1663051)) (node (lf 16040935598) (lf 13154607172) (lf 16040935598) (lf 16040935598))) (node (node (lf 149534722326536) (lf 107212987547678) (lf 149534722326536) (lf 149534722326536)) (node (lf 1499191) (lf 1134990677303214104) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 9298167914032467279916) (lf 16577650887) (lf 16577650887)) (node (lf 14020088513050675347516) (lf 140754334580840) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 7896071240443822080028) (lf 417835) (lf 417835)) (node (lf 193520556818524) (lf 864791189248278582) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309861) (lf 8559955859918876213260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 13959987236) (lf 2483101701)) (node (lf 1035927981531652258) (lf 100059182333968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 86867056377886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249700) (lf 16912449648) (lf 15638249700) (lf 15638249700))) (node (node (lf 13624270987) (lf 878296495538143256) (lf 9002839861568947552294) (lf 13624270987)) (node (lf 96218744414351) (lf 6346382606463792283672) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 123152819290152) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566579) (lf 16510050422) (lf 8389566579) (lf 8389566579))) (node (node (lf 46732801155093) (lf 138546786926627) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 711654508668895260) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 109962840309806) (lf 761883) (lf 761883)) (node (lf 17248813248) (lf 8559955857719852957704) (lf 17248813248) (lf 17248813248))) (node (node (lf 12416393365) (lf 138546787237955) (lf 12416393365) (lf 12416393365)) (node (lf 1400987) (lf 85769423847452) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 138550679928886) (lf 1925349) (lf 1925349)) (node (lf 3522863) (lf 1153051256375050252) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 127555697705016) (lf 13221666949)) (node (lf 10920940896786378424328) (lf 11543085072) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 127007083520135) (lf 10604118046) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722662989) (lf 1130534357481406472) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552835717) (lf 10201096216) (lf 1153055657374416952) (lf 112711552835717)) (node (lf 12282388627) (lf 918817891967893528) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339946054) (lf 810742498443296812) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 134706416615604) (lf 1044926383417786406) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733705035423876) (lf 11544059948) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772715033) (lf 10469310492) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 7084369478396991160372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 129751499767816) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 86866653413406) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 12885819456) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 8560027918612425900046) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 17181491270) (lf 11208302727)) (node (lf 59926403915789) (lf 100060793061392) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 1008905279020367912) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 1130494775867523092) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43433863667727) (lf 107212853379100) (lf 1108016364176457838) (lf 43433863667727)) (node (lf 134702322573477) (lf 7084360455804573614104) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200348022960848916) (lf 7896125292435443646508) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913385) (lf 1130537660042870852) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834823) (lf 1135014320561684532) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 7379508363183486566428) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832738461) (lf 1008905279020580916) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 8707691939896383438856) (lf 3408153) (lf 3408153))) (node (node (lf 303139) (lf 774702701744422928) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 94568603549726) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 117661435084876) (lf 16443547813) (lf 16443547813)) (node (lf 3424585) (lf 127553281785876) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 9076536757075279380502) (lf 1597573)) (node (lf 8412526040113556504708) (lf 86864103194640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8265006123018195828766) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 15033172052) (lf 16577781927) (lf 16577781927))) (node (node (lf 83572078723204) (lf 123158389325840) (lf 8560036937906308562980) (lf 83572078723204)) (node (lf 61026049777679) (lf 123151745450000) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 117653516173352) (lf 13758980235) (lf 13758980235)) (node (lf 202317723713644) (lf 13288562758) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 117657945423896) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 8264952088618760306734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 140754334695542) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261021641035644936) (lf 109956800512067) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 105565330604086) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 101164465455116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 17181212708) (lf 4630618117)) (node (lf 31338833174565) (lf 7516520464) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840311429) (lf 1134993975838097438) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638233288) (lf 16845438984) (lf 15638233288) (lf 15638233288))) (node (node (lf 24740152582155) (lf 900803493190197272) (lf 8707908129171172032550) (lf 24740152582155)) (node (lf 1425580) (lf 8264843990133075312664) (lf 1425580) (lf 1425580)) (node (lf 130306155323589) (lf 917544) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566565) (lf 2097403) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321931657363) (lf 1597480) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 86871887822876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 963865983540903982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 6789077433839769534472) (lf 3195139) (lf 3195139))) (node (node (lf 253979) (lf 1597518) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 117658213859356) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 112163071557696) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 8559964868217642598414) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 135252279214136) (lf 1006706695)) (node (lf 7181017131) (lf 1008901980485435408) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 94563637493800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 140754333794312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 107212853018652) (lf 1044949475913433156) (lf 918828891447050372)) (node (lf 31339638464533) (lf 10200875032) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 7527091331768779194412) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896951) (lf 140754334040102) (lf 7986896951) (lf 7986896951))) (node (node (lf 17044108140551) (lf 918829992434565166) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953542169) (lf 774704903049543708) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 8265006135112823734324) (lf 8389402717) (lf 8389402717)) (node (lf 3391755) (lf 6125057697579801018376) (lf 3391755) (lf 3391755))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 86868935114782) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 13422461000) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 9002839848374808018958) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 16376266868) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 12214255632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490512009) (lf 100060793061416) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413527748780) (lf 1130494776001740822) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206178758790) (lf 1134992876326379548) (lf 1153055660595642472) (lf 783713206178758790)) (node (lf 101716973625493) (lf 819738700300075032) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509764628) (lf 963864884029276204) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105818216) (lf 1130531063107223622) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 8264952078723155656732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338127) (lf 98963563380788) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 936856483759947784) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 918817891967762448) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 13691125836) (lf 7047274567) (lf 7047274567)) (node (lf 3440973) (lf 17181081620) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1153022669743390742) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 864777994168942608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 900806794409476126) (lf 680003) (lf 680003)) (node (lf 7584161895) (lf 1008923971792142422) (lf 7584161895) (lf 7584161895))) (node (node (lf 109961364447366) (lf 1335312) (lf 8707691955289546227748) (lf 109961364447366)) (node (lf 11745452199) (lf 14362001424) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 117653516222504) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 15570526312) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 10201464856) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101141145) (lf 8264961095818015064110) (lf 15101141145) (lf 15101141145)) (node (lf 9445872513900345000124) (lf 5534662808028219293704) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84122774184073) (lf 112155823800387) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 8265060165114212745244) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 12214452278) (lf 17248821469) (lf 17248821469)) (node (lf 3326251) (lf 129751768203276) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 127554489745446) (lf 9463472261)) (node (lf 57728185999399) (lf 810742494416699408) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 1134993975838146590) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1130494775062216712) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 107212584894488) (lf 1044949475108126776) (lf 42333143965709)) (node (lf 1466419) (lf 6641539518842936737816) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 783720898799976492) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852433461) (lf 1044925283906158628) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 900814488306475052) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 819740897712603164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 11677581358) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 1153003977105915912) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 138549404860500) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 1134992876326748188) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 12885540928) (lf 1990891) (lf 1990891)) (node (lf 3178809) (lf 107761669537806) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543626759) (lf 3162487) (lf 127556503011396) (lf 1543626759)) (node (lf 11611234443) (lf 900818886352863248) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 11543085096) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 1130531059214909452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17043571204107) (lf 819744752848519196) (lf 1107999870830952518) (lf 17043571204107)) (node (lf 93089501971846011145191444) (lf 8264916047727113371672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 9297978762848117375020) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 138002669436984) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 11677491246) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 774704905331245084) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 9298059832039456702516) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1153011673687425032) (lf 3440913) (lf 3440913))) (node (node (lf 10551960982613777399822) (lf 917571) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 7379472335485979164702) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 13422690376) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 9003074035555431710734) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 130857453863016) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 105560632983568) (lf 15906218155) (lf 15906218155)) (node (lf 15638012101) (lf 12214255656) (lf 15638012101) (lf 15638012101)) (node (lf 62129856897103) (lf 1107967979960582166) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95668115988614) (lf 774708756708950046) (lf 1153056760509939822) (lf 95668115988614)) (node (lf 134702859460773) (lf 8265006119719660945432) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 963864884029325356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206715971502136) (lf 138004548681836) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118209782145159) (lf 1135007172595253302) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 7084369465202851627036) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 963869283820683316) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 1044949471886901256) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 1134990677302771728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7379508364282998194206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 688206) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 1044949472692207636) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286739) (lf 3424597) (lf 101165136543766) (lf 286739)) (node (lf 88255274414894044026257412) (lf 810733698323546128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011896) (lf 9297969747952281223198) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577798375) (lf 15033172046) (lf 16577798375) (lf 16577798375))) (node (node (lf 40133852274697) (lf 94560953065488) (lf 17181802604) (lf 40133852274697)) (node (lf 12684992653) (lf 112155823800336) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 109958679560232) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040935654) (lf 16845684774) (lf 16040935654) (lf 16040935654))) (node (node (lf 1224988445433233416) (lf 900806791725080606) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002839869819446395028) (lf 112160387203096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 963864885774172204) (lf 14967038151) (lf 14967038151)) (node (lf 2056427) (lf 1130533264412213352) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551489900678) (lf 105564055650368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 7527136358968959959068) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1135006070466281524) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 1153055654153191432) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3408225) (lf 9076897045045469675542) (lf 1597587)) (node (lf 127005338427527) (lf 1008893184392282128) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 918821192918990878) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 1135030259722092640) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476770955) (lf 878287699444989976) (lf 936849888703348774) (lf 11476770955)) (node (lf 16040452263) (lf 917520) (lf 16040452263) (lf 16040452263)) (node (lf 12249124504285601103884) (lf 1008923970718318632) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 16846274670) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122323) (lf 105564055535656) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 7084261378811794538524) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 9298023799943902789678) (lf 778333) (lf 778333)) (node (lf 17249042624) (lf 9002650693891923230728) (lf 17249042624) (lf 17249042624))) (node (node (lf 12416393367) (lf 13691805772) (lf 12416393367) (lf 12416393367)) (node (lf 1466539) (lf 85769423798300) (lf 1466539) (lf 1466539)) (node (lf 942147) (lf 9298167919530025418806) (lf 942147) (lf 942147)) (node (lf 3522861) (lf 8707691942095406694412) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 107764488110136) (lf 11074117765)) (node (lf 57728185999369) (lf 1008900880973791248) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217785703672605851654) (lf 9298167906335885885470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722712141) (lf 1044920334828765192) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112711552835723) (lf 1134990677303123992) (lf 1153049060304551992) (lf 112711552835723)) (node (lf 12282405043) (lf 819738698689347608) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 810742496161595436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554908754148) (lf 828753601303609382) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 810733705035423890) (lf 107213927350316) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737953558569) (lf 1008892084880736284) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 1135002771931398190) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 108860778528776) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 688195) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 819741997224230942) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 117660629778496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 135249460641806) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 127556637229126) (lf 4765048839)) (node (lf 1417261) (lf 1135006070465789968) (lf 1417261) (lf 1417261)) (node (lf 1477237857281671176) (lf 98961281417256) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 130307497500845) (lf 1130531059349127182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863553039) (lf 89620667285532) (lf 1108013065641574504) (lf 43433863553039)) (node (lf 101716973740181) (lf 8264925054926368129048) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 9298023798844391161900) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 140754334187576) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 107214463991860) (lf 87421443301511) (lf 87421443301511)) (node (lf 94298575369917379513745432) (lf 783712102706954268) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16980386013) (lf 112162266251316) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 1153012773199069192) (lf 3277079) (lf 3277079))) (node (node (lf 999903581552459926) (lf 702645106632753168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 8264916051025648255006) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 1135019264605585484) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 1153003977911222292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 134150485868566) (lf 1138821)) (node (lf 1026919682631049378) (lf 85769423388688) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17248559293) (lf 100066161770526) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 14362001492) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 112161125400592) (lf 17181868148) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 5637783568) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1135019264605519912) (lf 5302231115) (lf 5302231115)) (node (lf 16040902830) (lf 13154345028) (lf 16040902830) (lf 16040902830))) (node (node (lf 1543675923) (lf 89620801552414) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 10201186328) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430036119) (lf 123156845821996) (lf 14430036119) (lf 14430036119)) (node (lf 14020088513050675216444) (lf 140754334613612) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31337759301653) (lf 13087801408) (lf 31337759301653) (lf 31337759301653)) (node (lf 352283) (lf 8265006121918684200988) (lf 352283) (lf 352283)) (node (lf 193520556818524) (lf 864791189650931766) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326245) (lf 8707538819708075819020) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 127554355527716) (lf 4630585349)) (node (lf 1035923583015338118) (lf 112155286634512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 963857187447881758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 1130481580922486792) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 810737553325326360) (lf 9076626837863919976486) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 6420169582758764707864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 1135030259721961512) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679221) (lf 16509788278) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190509573) (lf 138549404860456) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322663) (lf 8264852999531353325596) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 918829987132964910) (lf 778323) (lf 778323)) (node (lf 141304157438144) (lf 9002677715489687502856) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12416393353) (lf 639011) (lf 12416393353) (lf 12416393353)) (node (lf 2056363) (lf 1134992876326518812) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 109964048269376) (lf 1990885) (lf 1990885)) (node (lf 3375413) (lf 82472901722126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 129754720993336) (lf 13221798021)) (node (lf 1400875) (lf 819750793317302288) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 138549069316126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68727060930637) (lf 1130537656016338952) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 13087473688) (lf 1153056756886061112) (lf 112711552966797)) (node (lf 16308953267) (lf 83568521183256) (lf 16308953267) (lf 16308953267)) (node (lf 12322848423038629232654) (lf 9297969755648862617644) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 138554908639412) (lf 1130531060959739942) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 6641602571436743295004) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 8264961099116549947444) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 134149546344456) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873428) (lf 14362001475) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 86867056066590) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 138551351017536) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 1153012773601722382) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 15570960488) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 100061195714576) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399367) (lf 1135006070465789992) (lf 14027399367) (lf 14027399367)) (node (lf 1067481769849749676) (lf 1130531059751780372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81605370723237347941498886) (lf 89620667564060) (lf 140753864622196) (lf 81605370723237347941498886)) (node (lf 134702322573461) (lf 8264952076524132401176) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 8265060173910305767468) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913337) (lf 1130538759554515012) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 7527082315773431414812) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353181) (lf 1135006070466002996) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 9002839845076273135624) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 783709901133381648) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 7084333437505344225310) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 1008918474234003532) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 129752305074196) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 9076545764274534137878) (lf 1138823)) (node (lf 1368103) (lf 774706000279355408) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9298023791147809767454) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 138546787516500) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 13087146000) (lf 8707610890496253411364) (lf 900803497552822404)) (node (lf 11142328842320922066958) (lf 7516880912) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1053954476615417994) (lf 123151745400872) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317723713640) (lf 16845946950) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 12013723795) (lf 10603487262) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1008889886931681304) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255881) (lf 98967723868206) (lf 15101255881) (lf 15101255881)) (node (lf 141304224719037) (lf 5460866824533992112136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1261038683667218452) (lf 1135017065582231619) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548467) (lf 109961632350236) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 109963377180726) (lf 17248821471) (lf 17248821471)) (node (lf 3326247) (lf 108861046964236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 101166210285606) (lf 2483200005)) (node (lf 22542605918217) (lf 138546786926608) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649893058) (lf 10603839518) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449976939) (lf 738675560167014408) (lf 7449976939) (lf 7449976939))) (node (node (lf 42332338626571) (lf 918823944382414872) (lf 1153049059096592422) (lf 42332338626571)) (node (lf 12886327468) (lf 702645112269930520) (lf 12886327468) (lf 12886327468)) (node (lf 114912724033677) (lf 16912449576) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 747687708499165220) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190675) (lf 810742501865848876) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 774704900767809564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1008901980485697582) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 936831194992132104) (lf 3219847) (lf 3219847))) (node (node (lf 221195) (lf 123158389325908) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 1008892085954936860) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 105558754050112) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 90169483231246) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 17181376568) (lf 1543577607)) (node (lf 7181033515) (lf 1135002771930857488) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 963864884028997672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630988) (lf 10403020812) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828892453707914) (lf 774708756574732316) (lf 140751448604740) (lf 918828892453707914)) (node (lf 64325255864357) (lf 7379472332187444281368) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423944) (lf 819749695416352812) (lf 14027423944) (lf 14027423944)) (node (lf 7986798647) (lf 1130511270958104632) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 107214061568046) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 774704903452196892) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 9298023803242437673012) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 6789140484234552836104) (lf 3244303) (lf 3244303))) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 1134993975837786142) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 117661166649416) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 1044949472289554446) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 16510484598) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 105558351282192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399365) (lf 1008906378532012072) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1130511268676403222) (lf 1957999) (lf 1957999))) (node (node (lf 86871016292486) (lf 10940022812) (lf 1153056760107286632) (lf 86871016292486)) (node (lf 134702591025317) (lf 8264961083723387158552) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1008900880974069804) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 140754334302278) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100615985488007) (lf 100066497511478) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 810733702350274588) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338079) (lf 1135006070466052148) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 1153029265873731592) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 83568118398992) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 783713204097630238) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 138552156323916) (lf 7047274535) (lf 7047274535)) (node (lf 3457357) (lf 936849887495389204) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1044949472826425366) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 900806791724777488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 9298059819944828796958) (lf 1614019) (lf 1614019)) (node (lf 7584161893) (lf 9298167937122211463254) (lf 7584161893) (lf 7584161893))) (node (node (lf 109961364447364) (lf 548880) (lf 9002839860469435924516) (lf 109961364447364)) (node (lf 11745452175) (lf 123152819290128) (lf 11745452175) (lf 11745452175)) (node (lf 12249124504285601153092) (lf 123151745450024) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 111830139851395719213236274) (lf 16846225512) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15944596496403) (lf 94568939094056) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 138548666662936) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034138824) (lf 100067235512366) (lf 15034138824) (lf 15034138824)) (node (lf 9445872513899808129212) (lf 78074452492296) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462613) (lf 112163273179212) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 9298077833243826683932) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 1008906378532257846) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391789) (lf 130851279847436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 130853024677926) (lf 10000343173)) (node (lf 57727112241161) (lf 819749693805658128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878448541828) (lf 10603888670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 828747552714588168) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 89620398899224) (lf 1071971072872398904) (lf 42334217707533)) (node (lf 3691421747) (lf 7895918115857467949080) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 783720900679024684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329300565) (lf 1130531060825522212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99516071190661) (lf 918828892922937388) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 864776894657396764) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 11677630510) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 90169080578056) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 138546787287107) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 10469900316) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 963875879145603136) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 108861181181966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 134153572876356) (lf 2617368583)) (node (lf 15772000427) (lf 918833285130780688) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 95662746484776) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 10403037198) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204103) (lf 864780749122306076) (lf 140751448621126) (lf 17043571204103)) (node (lf 93091568025198314593337380) (lf 9297933715856727310360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 100067101294636) (lf 7718215763) (lf 7718215763)) (node (lf 135805189939383) (lf 1044936279022436408) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984199) (lf 13087653934) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953443865) (lf 9297933718055750565916) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 109963242962996) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 6789149491433807593480) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572064459407374) (lf 1597552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 7527046288075924013086) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 138551887888456) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 9003083042754686468110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 13086916643) (lf 134155988795496) (lf 1122313)) (node (lf 95119232770189) (lf 1135012667535654928) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 1008911876090232872) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897071) (lf 11007123492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 783713206178758790) (lf 878297595452440606) (lf 1153056760912593012) (lf 783713206178758790)) (node (lf 134702322458773) (lf 105563317338136) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 1008900880974118956) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1024123) (lf 138005085552756) (lf 1024123) (lf 1024123))) (node (node (lf 6715326495144419672198) (lf 12215148598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 819740899323330588) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 117659824472116) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 1107999866670202888) (lf 3408159) (lf 3408159))) (node (node (lf 29140078338053) (lf 10200743952) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 810734799580200990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798663) (lf 117655261069390) (lf 7986798663) (lf 7986798663)) (node (lf 3457359) (lf 9003056024455457079316) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548883) (lf 3473749) (lf 108861718052886) (lf 548883)) (node (lf 99517413499013) (lf 864776894657298448) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 98966650126366) (lf 12953575609) (lf 12953575609)) (node (lf 15638257863) (lf 917582) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926016521) (lf 107213926793232) (lf 135255903092846) (lf 40134926016521)) (node (lf 15906349229) (lf 112157702848528) (lf 15906349229) (lf 15906349229)) (node (lf 15638012041) (lf 13422362664) (lf 15638012041) (lf 15638012041)) (node (lf 131407344877742) (lf 12349300792) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 149534722342924) (lf 918823944785068062) (lf 149534722342924) (lf 149534722342924)) (node (lf 9002857884217955877012) (lf 83568521494552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716439) (lf 117659287601196) (lf 16577716439) (lf 16577716439)) (node (lf 2072701) (lf 1130534363923857512) (lf 2072701) (lf 2072701))) (node (node (lf 7896026205551422750854) (lf 105564055928896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 864776895597117468) (lf 516123) (lf 516123)) (node (lf 193520556818524) (lf 12080513076) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178789) (lf 78074720927756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1134993975837704208) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 15033303136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 711652308504789016) (lf 8560118003799113007142) (lf 13624254603)) (node (lf 12819226767) (lf 16912449552) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 117655261069352) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 16375832692) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 123158389325864) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 7526983236581629083676) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 105564793733166) (lf 761939) (lf 761939)) (node (lf 141304157438144) (lf 81372987424776) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101715094446217) (lf 13086916686) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 1134992876326469660) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 123157516910646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 1062963870664851468) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 108863999754296) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 94565516541968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 123155906297886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712109) (lf 1130531058946473992) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 95118293049477) (lf 10200834072) (lf 9003074058645175894072) (lf 95118293049477)) (node (lf 12148170899) (lf 864774695634141208) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 810742496564248620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 1130511269750145062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810731505810817156) (lf 1135001675037114412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558553) (lf 85769423487004) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 11677859886) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 13959757832) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 1597524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 864777994169024542) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 9298167925027583557696) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 17181032462) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 134153707094086) (lf 9597689991)) (node (lf 59926403964965) (lf 12080021520) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512069) (lf 98961684070440) (lf 13490512069) (lf 13490512069)) (node (lf 139104127393965) (lf 1071934784895041550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789794827) (lf 89620667334684) (lf 140753059315816) (lf 43432789794827)) (node (lf 134702591025331) (lf 95667712540696) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 105564659515436) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 138002669535300) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985504407) (lf 1008913530995081268) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 7895990175650529263644) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 98961684283444) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 936849886690082824) (lf 3293463) (lf 3293463))) (node (node (lf 999903581552459918) (lf 711652306021711888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 774706004842872862) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 13690896460) (lf 15906676901) (lf 15906676901)) (node (lf 3375433) (lf 101165002326036) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 135249997512726) (lf 1204357)) (node (lf 1026915284114751620) (lf 1134992876326060048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17248559289) (lf 7527136360068471586846) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 123152819290196) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370119) (lf 10939432976) (lf 17181884534) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 138546787237904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181295691) (lf 13690830888) (lf 7181295691) (lf 7181295691)) (node (lf 131407344877742) (lf 16845930564) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 107212987826206) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 83570400591896) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650839) (lf 11543642156) (lf 16577650839) (lf 16577650839)) (node (lf 14020088513050138345532) (lf 140754334629998) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31337759301641) (lf 918844280247222339) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007659) (lf 864776897878818844) (lf 1007659) (lf 1007659)) (node (lf 23623114846) (lf 8265006136212335362102) (lf 23623114846) (lf 23623114846)) (node (lf 3162407) (lf 90169349013516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 134151425392676) (lf 1409392645)) (node (lf 1035927981061849222) (lf 5637472272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1008893184392675358) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 1130485978969063432) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 819744752580083736) (lf 1153022670817132582) (lf 1155085)) (node (lf 12953444525) (lf 7526974227183351070744) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 15033172008) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415253) (lf 16846340214) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801187861) (lf 327715) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 711654510547943452) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 112161863598126) (lf 778315) (lf 778315)) (node (lf 3162371) (lf 1153002877594271752) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 1335374) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 10469670940) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 918839882737614912) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 6789077437138304417806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 130854232637496) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 900815587817930768) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 819749693805658152) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68727060930605) (lf 1130538755527983112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 734173611149213724) (lf 936857587298123844) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 1008889885857480728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879339945998) (lf 98967589650476) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 1130533259983028262) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 13087637548) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655833) (lf 6715389547731715719196) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 100067638165556) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 135249057988616) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980123837) (lf 963857187447570462) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 112163608428616) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 936849887092736014) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 15839395948) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 1008906378532012048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 12080021544) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930401964) (lf 140754333892628) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911371) (lf 85769423708188) (lf 140753998839926) (lf 96217938911371)) (node (lf 103916265447589) (lf 98966247473176) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 112161729380396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986815033) (lf 140754334285892) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 810733700068573212) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 12080234548) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 9076626821371245559816) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 810731499300257808) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 7379481342685233922078) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 9298167931624653324364) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 134150351650836) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 936849887629606934) (lf 1204359)) (node (lf 30239724216359) (lf 810734797835190288) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 105563719991326) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 917588) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109960357789828) (lf 138549404860432) (lf 1153012775078117412) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 138546787287056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 138546787237928) (lf 1679437) (lf 1679437)) (node (lf 202317723697256) (lf 1704091) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 9298167903037351002136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255833) (lf 7527091332868290822190) (lf 15101255833) (lf 15101255833)) (node (lf 9445872513900345131228) (lf 76974940848136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261038683667218440) (lf 13422362691) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548459) (lf 918820091528314908) (lf 1548459) (lf 1548459)) (node (lf 141302345490641) (lf 9298077847537477845046) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457321) (lf 13959790604) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 108862791794726) (lf 4630683653)) (node (lf 57727112241189) (lf 327696) (lf 57727112241189) (lf 57727112241189)) (node (lf 918844288368394372) (lf 1008893184392724510) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960235) (lf 1130493675550572552) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 918817891968114712) (lf 936856486981173304) (lf 15944059559941)) (node (lf 1573038) (lf 9297861658262689251352) (lf 1573038) (lf 1573038)) (node (lf 130306155323533) (lf 7084333445201925619756) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566517) (lf 1130494776941264932) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626131) (lf 819749701120606252) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 783712100156768284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 95665028448302) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 9002686722688942260232) (lf 3227907) (lf 3227907))) (node (node (lf 1286299) (lf 7516880963) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 9298167905236374257692) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 963875879145553984) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 91268994875406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 108864805060676) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 11677319184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1008900880973791272) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 16845471756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828892453707908) (lf 783715955829489692) (lf 1153049061109858372) (lf 918828892453707908)) (node (lf 64325255864341) (lf 7527046284777389129752) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097868) (lf 819749695819005996) (lf 15034097868) (lf 15034097868)) (node (lf 7986667575) (lf 1130512370469748792) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 11677319203) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638497305) (lf 7895981168451274506268) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820749) (lf 105565196386356) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 8560027915313891016712) (lf 3375377) (lf 3375377))) (node (node (lf 10551960965571011592206) (lf 917539) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 10603528222) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 1008916275210747976) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 1071971070053826574) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 2097360) (lf 13355901063)) (node (lf 11611234469) (lf 105558753935376) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035269) (lf 100063074762792) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856929871) (lf 1130512368188047382) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95667109314694) (lf 10469531676) (lf 1153055660864077932) (lf 95667109314694)) (node (lf 134702591025301) (lf 100065759117336) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 1135001672419491884) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818168) (lf 127557308735592) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 118208171532423) (lf 100066497560630) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 9297969746852769595420) (lf 105565532897432) (lf 105565532897432)) (node (lf 6376054863) (lf 12080283700) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 936857583271591944) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 83568521052176) (lf 1466531) (lf 1466531)) (node (lf 864796144030826654) (lf 9297942726354516951070) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986864231) (lf 117653516222542) (lf 7986864231) (lf 7986864231)) (node (lf 3490125) (lf 9002839851673342902292) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1107999867609726998) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 918821190502694928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 109961766567966) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 123159664394326) (lf 7584161865) (lf 7584161865))) (node (node (lf 1006739467) (lf 1597456) (lf 1153049058962374692) (lf 1006739467)) (node (lf 16040452267) (lf 1135030259721961488) (lf 16040452267) (lf 16040452267)) (node (lf 12249052438445024641036) (lf 7516880936) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 15838961772) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074131) (lf 107213926793256) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091751) (lf 711654505716105244) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034138776) (lf 7527136368864564609070) (lf 15034138776) (lf 15034138776)) (node (lf 9335178535360133824700) (lf 6051171642093026263048) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893333) (lf 1135019264605519939) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 112160655638556) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 12214501430) (lf 17248821457) (lf 17248821457)) (node (lf 3440941) (lf 135249326424076) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 134151559610406) (lf 11074084997)) (node (lf 31338833158153) (lf 864785690750451728) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834058006599) (lf 963857189192777758) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 1130504670667014152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 83568521404440) (lf 140751448506424) (lf 42334217805837)) (node (lf 3557187603) (lf 86871619387416) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 9297942734051098345516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 1130533259848810532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 918841537910636588) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 918820090991149084) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 117659421818926) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 91268592222216) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 138551552344148) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 138548935098396) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 1135012667535818816) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 13959806990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3309943) (lf 135253084520516) (lf 4764852231)) (node (lf 11745452171) (lf 98961281417232) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 11677319208) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 16845488142) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25839664226311) (lf 900805692213452828) (lf 1153049061244076102) (lf 25839664226311)) (node (lf 93091568025198314593337364) (lf 94568200896536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 864785691690139692) (lf 5704933395) (lf 5704933395)) (node (lf 135805928259798) (lf 1130531062167699512) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517546404981246148614) (lf 819754099167117364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543145) (lf 94568469331996) (lf 4362543145) (lf 4362543145)) (node (lf 6241755165) (lf 8265060178308352278580) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 936839991085285384) (lf 3490065) (lf 3490065))) (node (node (lf 105014031999119) (lf 16912769148) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592311) (lf 774706002561171486) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 13690847308) (lf 15638241477) (lf 15638241477)) (node (lf 3162439) (lf 1153052356020912142) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271623) (lf 107212584452112) (lf 135255500439656) (lf 13745036271623)) (node (lf 12684992677) (lf 12885426192) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 1135012667535654952) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856700463) (lf 16845668388) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 900803493995544600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 1135001672419541036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007731) (lf 138005219770486) (lf 1007731) (lf 1007731))) (node (node (lf 7895918115861830975622) (lf 12214362166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499739) (lf 819740899725983772) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 1008905280094470196) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 140751448113160) (lf 3440927) (lf 3440927))) (node (node (lf 55528894341157) (lf 711654505045000208) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 810734799982854174) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 14362001486) (lf 7986798631) (lf 7986798631)) (node (lf 3539279) (lf 1153051256911921172) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 13959872534) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 85767141687312) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559295) (lf 7084369466302363254814) (lf 17248559295) (lf 17248559295)) (node (lf 15638257831) (lf 16912449614) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926082057) (lf 107214061027344) (lf 17181818990) (lf 40134926082057)) (node (lf 15906218125) (lf 1135019264605519888) (lf 15906218125) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 963882476215304232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877742) (lf 16845832248) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 149534722342920) (lf 89620801503262) (lf 149534722342920) (lf 149534722342920)) (node (lf 9002857885867424645268) (lf 963853888912998424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038103) (lf 1008900882047959084) (lf 14967038103) (lf 14967038103)) (node (lf 14020088513050675347548) (lf 1130538761970434152) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 1007679) (lf 864776895999770652) (lf 1007679) (lf 1007679)) (node (lf 193520556818524) (lf 138550545711156) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195173) (lf 6789068428839538032652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3473761) (lf 101166076067876) (lf 1089541)) (node (lf 819750800901554310) (lf 10603446288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 138553498501216) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 8707691956389057855526) (lf 11476787339)) (node (lf 16040452239) (lf 702645107438092312) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323595) (lf 14362001448) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 16846323828) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 13087146024) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 711654508266242076) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 900815588220796974) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 936830095480487944) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10268876937) (lf 117653516173379) (lf 10268876937) (lf 10268876937)) (node (lf 2056371) (lf 10469621788) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 12214730806) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 1153049057351761932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 13960151096) (lf 11074183301)) (node (lf 10920940896786378440712) (lf 1135001672419213328) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023060679) (lf 1134993975838375966) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 1130533257969762312) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112710479093893) (lf 10939990040) (lf 1153051259327840312) (lf 112710479093893)) (node (lf 16308936883) (lf 900803493189976088) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 8264952087519248678956) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554908754100) (lf 1130512369261789222) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 810733704834072708) (lf 1135001672419401772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 1134992876326158364) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 138550143057966) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 127552476479496) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 14362001443) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 900806791724859422) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 123158187999296) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 6789140487533087719438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 135253218738246) (lf 10134560903)) (node (lf 59926403964941) (lf 864791188308672528) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 963869282075574312) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598604) (lf 140754333843470) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43432789794823) (lf 85767544659996) (lf 1099008065410072684) (lf 43432789794823)) (node (lf 99517816152213) (lf 6715425574329711493144) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879364) (lf 109962706092076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 1130531062973005892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171548823) (lf 1135006073083625524) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 95667980976156) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 963869282075787316) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 8560117987306438590472) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140077751713934) (lf 83565568262160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 963882477960216652) (lf 16443547845) (lf 16443547845)) (node (lf 3408201) (lf 13959856148) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 17181098006) (lf 1335429)) (node (lf 1026919682161262724) (lf 10469212176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151800) (lf 864777995511398430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1135030259721961556) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370117) (lf 13086916624) (lf 6789149506826970382372) (lf 110511187370117)) (node (lf 1433647) (lf 638992) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 5637783592) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946281) (lf 13288824902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 1134993975837745182) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 10201235480) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 138550008840236) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 140754334679156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 109956397858883) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 9298023790048298139676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 23623114844) (lf 9298023804341949300790) (lf 23623114844) (lf 23623114844)) (node (lf 3211559) (lf 91268860657676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 135250937036836) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 123151745089552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 86868935426078) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638249672) (lf 10402988040) (lf 15638249672) (lf 15638249672))) (node (node (lf 15944059559947) (lf 864780748853870616) (lf 1044949473900167206) (lf 15944059559947)) (node (lf 12886327468) (lf 702645109988229144) (lf 12886327468) (lf 12886327468)) (node (lf 130305886871693) (lf 138546787516456) (lf 130305886871693) (lf 130305886871693)) (node (lf 64329148440629) (lf 2097307) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 83418980840614172431630340) (lf 1335336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 9297870667660967264284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 95663149400110) (lf 680011) (lf 680011)) (node (lf 3187075) (lf 82472499068936) (lf 3187075) (lf 3187075))) (node (node (lf 237595) (lf 639043) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 963856089681149980) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 7896125303430559924288) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 936831195394785294) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3457393) (lf 134152767569976) (lf 1105927)) (node (lf 3020251147) (lf 95663149137936) (lf 3020251147) (lf 3020251147)) (node (lf 1035937878814244998) (lf 864785690750451752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129722466349) (lf 140747891343368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095354028164) (lf 89620666974236) (lf 1153030369411907652) (lf 918820095354028164)) (node (lf 1482805) (lf 1134990677302902808) (lf 1482805) (lf 1482805)) (node (lf 12322920488879339913230) (lf 7084369473998944649260) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896983) (lf 140748629696550) (lf 7986896983) (lf 7986896983))) (node (node (lf 47830433718291) (lf 819750800632234030) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953542185) (lf 7084324429206577840156) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 864790090139303988) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 17180983304) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 1008893184392364062) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 13422411848) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 8560117990604973473806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 15973613678) (lf 11208351879)) (node (lf 11068532857727317475340) (lf 1135007169977434128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638012103) (lf 864791188308672552) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 10403102742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 1134996726765027356) (lf 9076897090125446414440) (lf 96217938911367)) (node (lf 103916265447573) (lf 7084369463003828371480) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 94563637772332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 138002669551686) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 810733700471226396) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338135) (lf 1008905279020630068) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 1153022668803866632) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 900803493189845008) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 123158993305676) (lf 7449944167) (lf 7449944167)) (node (lf 3391821) (lf 135249863294996) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 9076626829067826954262) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 819741997224149008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 900806792530427934) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 16912449620) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 138551552344080) (lf 8560118002699601379364) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 688144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 639016) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 2056400) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 123155503644696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430052505) (lf 819750795330633774) (lf 14430052505) (lf 14430052505)) (node (lf 9445872513900345131196) (lf 8707493781512778776584) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1261038683667202056) (lf 13423370312) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548443) (lf 7896125283639350624284) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 112162400469046) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 127552744914956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 13960003622) (lf 4630814725)) (node (lf 31338833174537) (lf 783720896249823248) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 86868935475230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 747682759421771784) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 83568118751256) (lf 936857586492817464) (lf 24740957921293)) (node (lf 1573036) (lf 85772107743256) (lf 1573036) (lf 1573036)) (node (lf 121509793800333) (lf 783720898397323308) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852564533) (lf 828752501791981604) (lf 7852564533) (lf 7852564533))) (node (node (lf 86321931657349) (lf 864785697394393132) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 810733698323644444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1135002771931119662) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 9076473698983914684424) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 13087146068) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 123155772080156) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1135012667535769664) (lf 1892515) (lf 1892515)) (node (lf 3522871) (lf 101164599672846) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3506547) (lf 13960249412) (lf 4764803079)) (node (lf 11745468587) (lf 864790088797028368) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1135001672419213352) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824868412175078228012) (lf 138002669076492) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1044949476047650886) (lf 1171471)) (node (lf 64324987297813) (lf 774702704428941336) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097864) (lf 8264961094718503436332) (lf 15034097864) (lf 15034097864)) (node (lf 65427854778423) (lf 114361558589496) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47832447000599) (lf 11678277678) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639465) (lf 8264916049926136627228) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 900818889037381684) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 8707601867903835865096) (lf 3408145) (lf 3408145))) (node (node (lf 10551960982613777399830) (lf 1335408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 7084324430306089467934) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 123158724870216) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 140751448162318) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 129757942218856) (lf 13356032135)) (node (lf 11611234445) (lf 1008911876090232848) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 1135007169977434152) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929839) (lf 1130531059885998102) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95668115988618) (lf 13087506460) (lf 9076897093423981297774) (lf 95668115988618)) (node (lf 103915996881045) (lf 864774696573861912) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 11543363628) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105719864) (lf 138004280246376) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 118209782210711) (lf 107214598438966) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 98966515908636) (lf 105565532881048) (lf 105565532881048)) (node (lf 6376054815) (lf 8265105214304626065460) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 1153030365385375752) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 1008889885857349648) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 95668115193886) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 138546787287118) (lf 7449927751) (lf 7449927751)) (node (lf 3539277) (lf 1153022669609173012) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 9076843001849941131286) (lf 1597579)) (node (lf 100617059360903) (lf 86866653331472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 918821191039942686) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 14362214486) (lf 7584161833) (lf 7584161833))) (node (node (lf 80396297311661228071944203) (lf 734172511369134104) (lf 9003074047650059616292) (lf 80396297311661228071944203)) (node (lf 12819226791) (lf 15033171984) (lf 12819226791) (lf 12819226791)) (node (lf 12249124496039062568972) (lf 138546787287080) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662547) (lf 16846258284) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 107214061027368) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 6346391615862070296604) (lf 105015777091735) (lf 105015777091735)) (node (lf 14362935448) (lf 864786791604420654) (lf 14362935448) (lf 14362935448)) (node (lf 141304224555201) (lf 6789041405042750504968) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101715094462601) (lf 13691543628) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 85767544750108) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 117659958689846) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 17181016076) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 135251071254566) (lf 13221568645)) (node (lf 57728185999397) (lf 918828887084204048) (lf 57728185999397) (lf 57728185999397)) (node (lf 56630687948871) (lf 117658348077086) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 114359612276744) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 1008913529116033048) (lf 8707908139066776682552) (lf 95118293049483)) (node (lf 7717953587) (lf 774702701744554008) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 95669054717996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576181) (lf 140748495478820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 94568939372588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 85767141785628) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 1008901981559586862) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 101164197019656) (lf 3416479) (lf 3416479))) (node (node (lf 10478020865789331144716) (lf 688163) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 783713199668396062) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 12885590080) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 127552879132686) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3408249) (lf 17181474884) (lf 2617434119)) (node (lf 15772016811) (lf 98961684070416) (lf 15772016811) (lf 15772016811)) (node (lf 1477237857281687620) (lf 864790088797028392) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104127590605) (lf 1130511268139532302) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603766799) (lf 918823944650850332) (lf 9076897071433748742214) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 783709903281045528) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 864785692092792876) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 1130533261190987832) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301523) (lf 864790095440904244) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 6715398554930970476572) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 918833287546896436) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 8560036922513145774088) (lf 3522833) (lf 3522833))) (node (node (lf 855771350710796430) (lf 16912449603) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 774706002963824670) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 963882476215369804) (lf 15638241445) (lf 15638241445)) (node (lf 3211591) (lf 1153055654555844622) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271621) (lf 107212987154448) (lf 17181769832) (lf 13745036271621)) (node (lf 11611185293) (lf 109956397858832) (lf 11611185293) (lf 11611185293)) (node (lf 15638077641) (lf 12885426216) (lf 15638077641) (lf 15638077641)) (node (lf 13503521126143666995246) (lf 11141341222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1224988445433233416) (lf 819744752982736926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 109961363914776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 11543412780) (lf 14430134471) (lf 14430134471)) (node (lf 2072827) (lf 17181573275) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551489900690) (lf 13087719478) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007677) (lf 8264961085922410414108) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 9298167918430513791028) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 8707908112678497615880) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 85764591550480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 8264952079822667284510) (lf 175926223028284) (lf 175926223028284)) (node (lf 6912794663) (lf 123152819290190) (lf 6912794663) (lf 6912794663)) (node (lf 3375445) (lf 1153055654958497812) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p31174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcda90fc03923f917360f485cc8ea7216c3a9521d801a00240bd4845801205f2225c41d08951d8e4228762889f121404c430780e2113a181c30707260c0a8c3c077230d060e284844a82ff060c00a817ea437486c90e902b047a412290ec2410486409a90dcf471e7e08fc79d521983de010c104521787c215cc8e246cb86c20d7457446318c621b2a338c01b018244da336c6710b5219b290ac4810b3d484e26885610989484637d855b0176471c3288271241f21cc3cfc8510f3d483635a86b91b791e8e3e787a2a417093414a52098bd60842903c0a1019907961cb83910afa0792902c3ef065d480e086817c9fab169c2d486849733038c33e8fd483ff02ec5cc402f83d200bc13481fea40304340a251ff814203d28fec0a101a11b9637f87248dc31b842d986e4845f184411751fb81ea0964050828c8f7f0e3c3e787be8f6b218c3da51f98daa2bd20e6c1b5039947de05080cea3eb028407951f383e6096401251f1802e170a8f7c5ff0887105422151ed8c161a0a8f5c41500c611128f4c2c3075d40160d09004a3cf01240a051e5822a140427047878f0e298c3598a5e8f0f1ad435c8a94811302243c3886b0e991d2e434874aa3c7005400d80f2a3c3139c8efc8711007218c401511f8df6447a8eec41b08f600fc21c46a38b861c043518548a3b7180431451d987be0fea430c8710dea1d063a08860a3af154438344278826109a3eec8690fb9475629d85470979474e0f481fe8e131bec38451d180ce024a383c6fb0e0d1ee6380869f0a91173616885cd006608023c6c78d10d21ee28e7c257014e03c28e6c10d02810356245854f0939034e069800b01a944c61f89130a39706c41f2815303ad47260d883e701d207628ddc3df2375471e1e186510e1947162c583ff094720a441587ca83c706dc0f1449f893e149c25151b78ab6192c88f503589fa1c6e8c0877c8293159c38d41438dfe1c6438d869d0bc2170a04dc143001a052204cc09b00120262802c06701311cce02484348e631d3400387330e613eae05284a901a1114e03a84528ed7218c3b54453883a143c307845281f3014c02a805700a2013c07c8fbb200a40d415081f12386418c7d5861120ce1bb48228321044d3eae8e1906303e247141179045065a1bb48334e6f8b9a07fa07cc05300aa0144027841d236e39bc7d590010542184c07c8453232e15fc1f881e2a36f0154028804f236e3ef481b82a10c26470c8cb91c520d60cb482386ed20e547160f883210459470e0f8860704550aa605382a901e147062ed8628a37f0b2c1d751bd85860cc28ddc3b907fd46e60868180a36f013c226c41d089946d620d81ef009600928d9c4b109a946c625884d2a35f17ac02584368fb3207c3ec51ad90d61e1a226c50b08d611323c5c10f075d1cf639e878a815706ec055429f853e0a641d751ab883a11328d4c41d089d468e20e91a28e8f1e0c2c587471059467e2b9857919e51de68cf8778a34f132c8d2c7430efd468e309844ea343044c0bd510f8aca443a3fcc7f9233f21e4410519d883a114a8cdd1830b15466620e861308a545fe0da917ea32f07c4309822ea32b158426884bca2fb06d48be519390f21fe28c8c12f0fae1d8642287609077216c41d4b9b8ac615945cd518f8d3a1b0a8c6c56109791ec63a387b0a317158c1e991898dfe1c6a3e9c86b0fa5461e309822ca30b2084405c87910151fee3b788228e871d0c3fd479b90de1e6a8c1d11b1045204e4158812a3031d044075173836a45ca8bfc56922fb0f2c0e6517b8fb2207c3c451798ace130a888c569222145de3d788630ee145ce2b59172a2eb06dc0dd80f2a2e70f640e651718d6a0efc385516f8f5e218c43846c78d6a376a318c5ab0d8d18be31785a70c6145b61ab81f9204d45ae2d385a90d0545a63ba8874909f1d0c427513d878244f28aac3bd22a9459e19c916587460aaa8b1c0c7039945860f981f5075d457e2488548a2bb1bfc1eb86650e39456e30f8692a2671bec8995159846a40ba8abc06d01e5455637d855f0d6a1c2a8a9c7430eb604128a8c7c50edf21bc3b7514f8e920fea3aec7cb020a1d163a2875ca29b03bc0f2514b8f8a1eb643787aca293107c2108548a28f1364275514589b213f28a1c0c9040a0a328a0d11d0d2944fe3268270a27b157c326870ca2770b0c436511381c215e488c486d84ae0f3c1d74849835e157c0e14749a2361f1239fc6fb07861934348884910961d2439f87f910da1c342919112a2730f4409c81ca94ff29fc0748a1aa26f07340e483d1028944d615d8316a267157c3855131836e05940f1512f8bce10e2896c785225721a43c6468b81d244aa344c6890b621a2a895c67d1f8120be7e080f781ee004c07c47cd8e8e1f323d4c7470f511cbe397882f0b4944a61f982b2a24f0fac3915125852a21243d2c8790f49448e0868024a24306dc0f2511f8d221c3488ec84b223721bc436511983620f841ff81d9222f1f0c88ac8790ef11e064158780a227149c2665111836a032c887c3d5039944361ef910b876e06bc1ff80b70f9607143bac7450ee944260d780b7038a441e08291058ede21bc3ab44038ae2162a0e5c1b50395100620183790801440e0d78553076e070a880c1b10ae60f840eb50ff8cfa1a4a2c7c48f097516362c785230b1943f61a283dd0801) (ReplayFast.packedGroup 6 0x4b7e2f5804b08754b763e283fca5b700ac04552d98b7216a43644503809610e227fc50309fe152296bc04924414b5625087f30f794b4e178820ea5a3175c21352cf891e18f2966c2c306654b2e23f862ea5934b1c11685a7041e08341708275053e0ebc18e8226a58f09f41768208a58b184c115478d84ea0eba144c2ed05110d8e3c68362a58700d4168820080bf017c186821aa583167426b52bf900614c295ec5a723514aee2ef820ca5731f6c39e820085130a2410452b78bd6083a23bc03f08ee025295ac5eb04194ace13f820c833f019c0cf8090a56300f410452af82720f442b481ca898b17cc11d8218897f12fc29b84c4a55b16243cb8822a5570b0c17e52a98c2208aa953c25f0b854a96918805ca54716c433352a1814609828edd16b23b51806300882aa53f15a4947529d851e0ac294dc40d05694a6620682b6a52f158c38a52958ede440a18dc31b03014a4e2b084ba8ea7174c21440eb8ea603aa948c53f0b3d4a3e1e581caa51b0fb40ef528b87e2077a944c069012948f63019238a45b29741a98a72a4230b2408b51c7807202523a9c7530e6946de9188444a2e315f40f0516780d646aa8b1c49101551f861f79166888717c422147518fc21d4221bc5e3086d45361f8913f8afa448289ec565039144de151860d045544263098450822b452408a4e6f8bc248f243cc6fb236d21be0da913690d30f04884468d8c121a32431c3c32421215e1e1913e90a300e4048483580ca0242419c1a9245920ae2ec8628905307a4737481f8df6471a0e1c1af0385074e0d881d283b306c40ec481d8ad2458a387c6fb0e1d080e0f48202840307a410041c5835e07120dfc1af037d07060d781c08857104c21541db8362076a0ebc1b103ad07560d881d4843b07ac10e4445882a111210cc1eb0431085e0f5821690370fcc8a648198df644f23e7c6fb22e11c2e37d870a8e1b1bec38647b78f9e1eda3c1c7cf0f051dde3e787768ebf1f3c3af4807905620a23fac82b100d1fb641587f48f8320ac3f647378f821cda39dc7c10e751ce640f87388ecb207c3b247f390a21fca3f5c8510fd51e5642887948eb721443ad47e990c61fa23d7c8630f5d1e5e4378796871f21bc1c7409f90de027a3f7c86f0fdd1e6643c87988f6721e43d9472d90d21cb234dc8570d35169641a85a4902f20cc2d24531903614c23dec81d0a611e6640b85308f2f2064298438f8f7a0e3a12ac79704a91cde3cc8254800f1cdc00347358e6a001a396c72d000d1ce639c80068e771cec00352558b7219a202ec05d24a948be0d4922e8ea3018c3a84307883a0c1a904c1ef241100be2e8802ea3cb10848f251ef80c647ba0a4c6ff029147262bc91c88b9b08fc2e6473388361cca226c07508990aa603782a8a21f06d48874b9b8ac22e6a08bc1b9022d09860f98260845707c4115422983e208a2249c41f0925071e0da81c6839306d40e441cf836a073a108c1ef0421083e0f7820e841707bc105420d83de0832113c1f1044d10d620d84348877106c21d463d8e0618f238cc6ff0e311c5e37f87168e2b1bfc38a4451883a1142166c1f50599138621084e0841307bc10441e1836e07820f3c1b703cd077e0db81de8e3b1bfc38e5133878a44ca21bc41b086d10ce20d84328a1f183c287524783e6491a925c06f2495465e03b9196a35f106c8d7515d8ace4572943c3a3073a0cc2942c0250b6a08aa941c15f00494a0600d80cca4ff01ac30591a8a34711c403591a2866f11c420e8509066d49f60348090907f178c41f527b856a21b415b513b87de44ea3c9c7c10f2549e62068376a4ef1244260431986320eba93ac455246549a60329268a4e7182436e526d80ce49b2938c03f08f64742937c181003603d2936c181001a0242935c0a901e949a60489267801603d2932c1f106461844114422d83e208b41158319053d19c62b486708307183c0c1526389ce4986411880190de200292fd15107f104563dc8549022a138292ec2a123fd466603b91988d1b1a3436e4429882610a210dc1eb0435491e31c9246865b0f4c1d7422f80e607c4196822ea30f07c48c3480f8a62203c431881aa30f0c848c3486b80e2467242dc6110db9143e20e80750a1e1142227c1ab089d20e643588389087216c421525b803603ea91ac5dd24691eee43c87bb071d49662d88628a4af0f3c18252558bee131c2215253834e00ec049525183e2461a927c03b012110e620d8438907f106c022883e85cb0b94926c29b075d0bbe17782e3075d19563198654a4970a848e1522b8b6a16dc01247e1a4561f82924c01b001a033241fc4b9086d12de25b84ad0a911d2e3a5883ea48f0a6c13c80a704c1491635083ae86570c9c19583ae906321ac41885a4a487180c314524183e208b242cc86910b118b630284670bba18b291fc2f50d9146e60cd91b8a46b106c91a5227a44e199a91ec7110d851dee3b7877aa477097c1d752398d3a1b7291ac049246948de30386288ea307ac2ff821a813f1d4404f523588f210e2919c1ab013144be0048019225d0a0e1418277075d48c63e987dea45f002400a922d85ea0512915c81f0f2148a629f84ba8d1b16e434645078a0e14042a452278b721b0a912c0772345488e2f391dca443106c897474f8116207c3a751d18342474219bc60f00d6114219ac3350736)) (q (ReplayFast.packedGroup 6 0x3ade8cd870c9d67010ca114e4f9cf608cc73f4e438096296a71fc6011d3938ce7198eb91db538ce71d942b1c851806a0b85470a763adc3008e330bca296c1408043009612f492c8e3f1c6f3b0c7218e37047238ea71fceb71c661804a0b8e4f1c7e3b5c1218ef49c9f179491b4e338c02505c7198e4f1c7650aca128e429c9f505c3008e331c9e509476d4e4fa82e180471994251d7138ce7598e331c6e08c471d46019d6e505c2a3839f0a760e940db8ecf1d7e1764921862f0c52180423c85b30b62181c8ea8287097a199c94c922b253603dc03682ad06720dd428c87291c9d4a6e1d4839f05560ad42068e4ea5330ea41cb839f0a7600240269175247e0aac94d8718a3ab176430086290c0e18bc23c83a9036a0e7c0dd81b724b20ac48ea82ab019a00248fa4ecf8a8e0e5c29d85e514b60a0402193f1009612f494c87190cd93afea178e2e9c9f393c75f82331d9d496692c941ca7f701249fd4eb7a82e38bc75b8281056e506c9658ec99d0a090c74c4ec39d9250b275bd2cb285d3ace75b823d046e3aca75bcec304663adaa17ce7b04823a6276dcedb04823ada75cc2431d7150b676d823b1d853b2612182371d9150ae11f82431c653ae6721823d1d7150a60cc8090a84f180415554238bca0a2c1065417a84e505ca128e7ea82f505c74282312845509ea0b8e851d3208fca1154178356505aa12c607105511a62348094a84739eca10c03d14b5507e242862ea83b1764335541b881a3abaa00c1b903765002a0cc1b9037616ec2de8024a82f504474a54159cf6504e73f82351d315046240809894b70a049ca4a39947202f452d540fa25a474aa06c0410199022604491d2a817151c0da853b0376034c0668045097503ee15080faa813146428a844a81f706ec0db806f01f5501e2af83c50e19501688b83fca58b01dc96254038f3e1f229adc55f26b550062d685af00490bee02382fa896311cc2588432a7ff015c22253fd837206d40238140a7f706e40da8140a45706e40dd922aa7f315cc13953f78a120cca9fac3e107f94fce0aa81d4a7e30bcc10553ef817a071298cc54f017a071498c93e8a7db154c99653eba2e601049d9417582de05d401242fb85f64ef29f4c54f26e51afe35f86c10b854f9e0408108a7cb0fc42bf817703c54f8e2b78dc2a7c316cc2d386c8a7bf154c9e253dd87e205940ef53db8afe059c0f0481189961d0c40853d98afe059c0f153d787e205cc0ef53d58ae24f4e2a993c527a31fec2c553cf81c207643bcc7790b194f362c6810527971d7c41653c9810a04229e3c5e725ae10e406381ce84e71d1c0ec426f84e60dec13753c5878202dc0e253c38ae63052868c3ed0e513de68688f7908b2435a42cc7d110b21b629e0c3d90e314dee2ad930f26f54de62b59378a76715ac9d953bf876a4df28b7d16f05bd1ebe43887af27314ef62f48210a76b15ac9da539787a24e5a40fc54f2336207a9ddc4d90f314ee688d9324a76f159489c53b582724ece1ec81caa7630f648b984b502914e2635a83c30c9a1c2443888730f5e1e7c9c447ab8f661eaa9c8c56327214ebe3088228a75b15443e753ab849a218a9d4c3eb05614e9e1e6871f25fd4e961e69188a7470f1c1b5840ea74301bc113539f8a1e4424198539d8d6613649b6d36d10e14e6e3d886f8a7330eec0fc835705bd4e5e09c81c6a72b179410647a9852a1ea4266533d82324cf29c9c71f0e324624978c5e125e219aa9c8c71f23114e3e2ad870ca70f02b49c3538d8f020a529c5c073044d1e9e2f2820a8f031e043d3538983f209b41c482daa70f04640e353858796103a9c1c7a505294e062a68584a6ff17a42f2871ca6fb0934138537b8ca2156c387537987b246229bbc55b103d4dbe3cd87ad26dd4dd608c84e8a6e7122c25053718af6167a9b7c27107120b723d8c7b110cd4db640184eaa6d7087c90253698e72205a9b3c87726491a36197833102d61a329b2c2c306014d8e2f18438a6c3453c385535f85ba1eb496e535d8d7a4d1a9adc3fb26b31d2438653578ac61c629aad31709354d4e30f86f6a6a3159488781cb008202fc0988024a68f0efc9a347b58f6a1df29a7c56503954d368a793348feb13ac3fa8864a6971ddc40453498f9a219a9a3c2dd0f5e21c438553458c3e1a529a1d1730ad60a1c8c4534182720c0299fc84f0d254cf63538300a677122c266533986ae1ae430f90c0a66f201c2c253358aae1f3a999d1a509994cc62be91308f731ee4364532f8af2056421e91a703b54cb609281c2a657446c3e753298aae1acc38553278a5a1282992c6b322654c8e40184e6a6431594947531fa632127298ec60704511ea63d487fca6371d0443853198fe61dca98bc7ed10e94c562f4820aa62721c4988c7410df14c3e43987f309414c363b78768a617011c10453098e86132a983c5df04154c162b2917ca60715940e6530180ea46aa97fc3e906d2103a97ec75b0efd4bee0cc920293cb27cc4f580e913c94be601e820ca5ef04340ce80410289045629a8114a24701b4891432d8d921b0c161832c89df1e643ff84eea5eb043c166525b80da496c0c2475389ca1d4a979c7430f794bc62dc86c8a5df010c10652ed880e0eba281c5eb0a054bae2bf9120a5d31a8416652e78b3a1352972c0470bd20bec10752e3901a13e2970c0450869) (ReplayFast.packedGroup 6 0x46868d08d1918122bcc06f808106c23edc79f952d80ca550c04851a1869654b4819821515c602040a98f3f2006019c8d09510a6cf0f14424877726cd550e00580f0aa5b54b45f8553b9b4a54ec5718bf1010255061a4815320063cfc90e8067012154eea9d903306922c5aa9fc4e10a9154f61199026aa7708546d25539aa6e09d41d78e31046e3a0aa9bd537047a08dc81255379e7a08c479d5535aa6a08e411b8f46aa6b40e41218f3caa674d2c8a355318d1240eca97c67d1c0554b610a951aaa57514c1e795298e42103a173c2e7075d3ec616283ae9f5b49a40ef4f199e323eb41218fb0aa230f3c03395110121549e11f9024aa4b0f3c93e9511840a5442a91c21506923d6aa90c0fb1cb5215603381808ebf1d7c42a551f85520ebaa6ac3cf075e535409d91f2a39f3a147db83af00da473aa8ec0692551546e1a59032aa330fb41e7840eaa2f0fdca2955158106065a7accf59046a3e02a89c3dd068a0ff2a88c03b05f9543e0c082c5021a0bf2a86c3b90e15542e39290528dcb1b9475855098f861002a43d4871f65541e2a3863caa0b0f3ca1f82fcaa0718fc1385501a8e203848a951f18aaa47c29dfd403277d53fe1db83df29fb52dc8d454fb8ef646a2a25d44b056d53e68a48142a897512c71394f787a61ca48ea946ca9eb1ca482954f389aa411aa77c3cf29dd51766f7945d080153c605c910684a7094c33b8294a9df0a3438883029f6b3ecc98e8fb4a9db052c0d654eb876e46a2a74ceb122c1539e0d181e2a9cb0f84a384b2b96562f8aa2cd4591c492cae62094431655538e30e869496ff3684a218b7ea9c309741d754df8f864454a388e02a9bb14d42a184c2a9b70d74200549783ea527a2a5c54b22711fb63f6849ea507525c083416382c64a0aa6cc6a70605524e1dc949307fd52b603280949a7f52b469f549d81965272a6bc07b035953561e783af05fa08148f95153a2a61dfa3a2c7450f41534e1f381d8a9a3157c1e294cb038552a607794a8a99f4ddc98b9464a8bf037c1f3945ea99b3edc9d09032a99745a489954c98f3e1dcaa63d397298b44840509480a98701cc11554c18d860c02a5fc135027a0092a5ed11703a552ee1af834715e552e635386f4a96f45441ff54b5a22e0ffaa59c3e106be501494d54b1a22e0762a32c55b0ca25192a57c17503c552b606f8c40a9571244a4043a987460e541d492a6a95303b401254a785fe0c04a52c0470419528e3268ceaa943130c23984c0a93f0b14012538da3920f9c9c6549d8ad2073aa4dc6a70609206e2b483d1103a072c40d8671293304d401254978e8a1f2aa05c53b0a8e502c2605491839652440e652a7a2c24a9c1d752bb80864aeaa4ac043240d524e3e2911b24b1524602080d0a91f07340e5804123f952368a884009f673ecc7df8241046a3c6ca3a8fb4a9170b1c1d754898b56169c371425b875e458412d85c2a90f521469980e117e1521606f80e31859520ea0291caa903078c890806d01e951fe04884868f1b0f3c170878ca8fb011421d547b80360602a3cc56920ea12d40e65477896a1352a3ac069044d51ce0538260a8e303842bc81d8a8df417c3c49030a8db135483a546b85c20ebaa34c2e10519091e1488246a8cf19cc349546581764dcaa1dc6512875518e05d8104a8c3096c967545f8aee0762a2ec7c50ede46a2a2dc0e122315166a218bb690c70ee49bb886310ee0e0ca2bc7cd07fd51561f883aea8a7389ca25cdc70772512ca2952b380864acaa29c40106ba32b2a28c1590aee075aa27c64b22824e3aa26c7cd25d1512e3e2911b26523842a24c54309754e3e325938ea88f187c83f54458abe4f12a21c8190abe45a49e254418c9a420aa1fc3a3051950f61468257056950ee05d8270a8731e943e1543787a2072aa1ac0e31c0550ce05d93e6a65f0f9499741158a8604529e7c571279d4c661e09318a7e715342754671801619c29e3c5e7278d4e262b79144a68715dc9f9534186ae4e22996c3d126811a6e1eb934286370ef4996425582260c6a0d9c6fd0d35027e0d9809e83db07b412a473783da1cdaa18c3c127dd489e1e29226a4bb01bc92e52d1806e4b429f8c5e927e11d4e01a8752a5f7019c97d428980860a220c1c41d030550be1f6913e903b06d440e481b836e206a145c5e5051545ee175917aa25f179c89752b580964ad29c8c3cd27214f062b593c0a21301dc884520980964822a16c3ed27b150ae2a7858aa7df15749f75423839a4fac068533d878a157c3b7911b03864cf4899541d8aae049c1e281c2a78f10cc2b493c6a83715649e251a98aba46a29a8c3d526a1505e2b785530b114ba61af8400a06b40d40eb434386861002961c1d925fa041a94dc57702aa075a94cc16507e20cba92cc3b92651489e2af81c4a3e304143aa8757222a1fbc99381d8a3ab19940a451a981720712780c6e51e010a2e021828b042119fe319867e902315d426c881109f545ee08792e8898b0154262512f809210ea214c0370bae10a275fc1b903763afa896c5e1244d3bd62ce87209db7394c07e8e5a8963178c2584ed7a25e46a23c4c5d70f1129fe53f8a4c8f1300dc3c44ecf803247c23c4c42722f6474a3a7cecf031e1d3c3c44ecf8bae4b0a761cec313da049c5014ec3825a04a44f14829a25a20a275fc1ef0086009275cc5cb084d))) (q (q (ReplayFast.packedGroup 6 0x2edaa29d58328a5467e01f84be98e70f446394da19b8203bc03381de90cf219ca254d9b83322c56abf803d05f9219e1e3951907d6219c1b2952890cf219c6218da3162a0dacaa58fad1c012c564338da301f634247118cab162a0d2c6cd92af1bda19b4327904a9b37219c6d18c4301f63d7cabc8e00962b32ac6d18c43162a552caa0486790ce514a66bc45525a131ce09c92ef272d219e1e3886706ca54641f79528965703ec15b4867a8a652ec19d80fb10ce335c6d08c731b360f0c589c61f233e4ca2433d4bb081a52ec07d836b1656219c1e38b130c9a420ca3c866c90cf03ec1b5956710cd560606981ff1f2152eeac195810e4e414c6c6d58529763632ac2cdc7068a2c5aac1d51919e70f1c1f5952896272c4c6795581a89654641f58b7f8e424e8a595c0fb16fe2caa7b1c2391ec5467e35993129bd719446f54dff84ba03048b1470987ba0fe2132c2650e112c4e5898081195133ce6208fad1bfd2dfe5bf8f5b2af2380a433cbe319ae467c4338cf2a8b351646854fad8af2219e0708fac8e1f193438747b78f6e219a907c3c30c9a215c9078708959b081c639834d159955fe17e9559041955f603291f4aaf71794334523b8e0648eaabcc0e122a655c2abbc5d90c5255d62d8866882e705cc0b68024aae711fc26b557187ca51c2a45c70129153cee7a38f3d046a3ceaab7c00901e933ae6d28cad042a35020ffc1ff16ae02e4675556d8016024217ac2f5278155ae2068f9eaa97552c58a556990a200e400980ccaacf2b640408c54aacb019c42853bfa77e557a0ffc0b703fd558e3b793c4aac32edc58b81271c21557e1da83feaabb1df4a4cc76b032519c61e881b50ad24abc40e867129311cfe33e80e30e7d5266a4c9436aab70d840cb52efaab24bbc17e555985fa17a418055578fde200424e852f09cd1c3e1e18271241e1c3aa2ac2c328a94e36126938caaab1dac0c9955382324ecaaa8c2ff0bca529aaa7c3c326515536056917eaa9702046555549810232b207fd2fd01fd550e01d8140a3e3037c8f8553d80da05eaa9dc3610102065aa1ad4351a8154e68a892e8aa630ffc8a88e84aa4b1d241ff55218e9244caa8fc559024e13c29b3c12726cd546e1b08194aa3303ec158538d8cfa4e32a88c6d509b2056427e47318e62022aa65d4cb28892dfe5bf8cd696572cac6214d199a320ccaa77c3e718893d7e68480b717693d6e5db80b71a153d467ad8f51047e3d7aa6ad5351e7e40cc11d9048a99b2004275548781c6041217ac2f527655216250852f09d54ebe36a930d89b240d62bb9034a39f0f3c9d982f51f6546863949188a20b44140845197a61a065a742c5591d093ed61f783749f6715ac8b982870e393eb61f292c29e3f08cc8194edb8ab20edc742c1270385348611a90328d8302ac29b871c81f703eca2542a982d24daa07dc2ad195a03ec1b282a9080a10343608d212742089c91b80731a82077c7428281290a3eca742c0fb080a0d9469093a1044e01cc0ef82a9081a1b0491b83cf0e2e0bcca434d2181f6101478f4af3824e451a07dc2ad01f52b8e2da85bb0d051a361a58da481f703ec656421387da103a07dc68d05521bfc1e780fb036e0fb41098af31a420b0c57183af2a7240cc13a953d1e7d34861038fb51e7d2bce7d6951100ce0e8c4288091040a00eca774213aa3203ea103c34b06c22bca07dc68d05521bfc1e79197080e084c16182072a4a348490d827504fe0ebc07d83119db638ba103c2c3079e0cc47909511040e3a148e78f3f050603f47c84207aa6e081ca9a4213aa76084c11493af2742089ca3a860700e60c428cbc3cf081e0aa4346839b07d246848cb93af044e51d4690807324360a049d285350a66144428e468d8d1a0fb465694cd1b4a0b0c5719298a99b0c246a082151c4a5354a66861f06964122a6ac5a7045254c2a66c215246e546a360c3cf0d82198438b468da99a55242038da5195a311416182a90dfe0f3c6a089d31c4a037c30f868d1a425484a8f8fbe8d1b0b0c790868d02d20584aa194d4aa9353341e792ff1b4934863038d20a99b533462255478736103aa66c309195a350406f821506965332aa2c0b9038154b629f80bf0155545e1e291a88553545c1548dc6aa570f1442442a98552101415483e91b4a32b4203834b20a54996820830f20a50aa6a8b82a91b8d490e0708106a3ff14e4a1b4fb581022c5a7bac4571ee90aa615682a89e430b0c1974f1983c601b48904dc18122214401d81c69a7f47fc0ef4d218c520f3c78c4c118d860bfa103c20724852be601c8092855354ac79092c524ca545c1e78d3f1a4231ec7da82c306ce0c8457c80812a5a3d347a18e2f1c623cbc27b83af1b824f9460882a901be3c6aa96cd211f5a3044a9680df0e4a3f127dacc7b1a42084c11393a100e6077c60880df1cba54843c68fb49a7f0d942068229044e4e84303807303be3f1483f8cad0c3e34fa7accf591ec53c86656952b056a3c7e2068eaf081a4104758878d206208d4119907f1e9e18bc24190749e3b3c7478f823f1e413c6610385db05fd3b267648e2e95c70b0c571833303be3466308806f04552b8e0db82c3079e05940b995112386486c13a83af1c623a1c1218e9a86230c445718d1901020d2479f43119b4a521478c94cd06223f0aaa1c1bb1cfe3a8407882911cb5) (ReplayFast.packedGroup 6 0x475431f8def1ebe0ab48b992ff1c223504056958f23e13d7e8ea8def26f218fc2b582ad00b636046568b1706aa02041e58c451a8253bc06f92c3020e14b429187570eb21fbc3b584a1015a073c08c81968eeb389c7ad87731c4a016c6c08cad077e187ca27959c8ee70a5c622805b1b022edc1de87751ebe47546f791a901721dcc3ad810501c2380a7afc05b1b023d7c68547758eea2eda14bd441286a1a6ca20943500b6360465682971b8e0d3c1d98e251c4e10043e2911b2b3d50d602d8d81195a0a5c6e3834f076651045db877523aa51723bac05b1b02389c8b48e10852f51047128cad00b6360414b869b2222389c6f783bf0637187ca274297a882016c6c08bb7077a0a5c8ea8def235202e43b9875b020a0ab4a1a4297976e0fb4a2083c91c4a32b402d8d811c4e103c2af833b052e187c35a887110ea1d043ba86f306362c5ca1692ff2af1510615b8f5b9eb6016c6c08cad1a1607e41e595a726f251048b994772051569e02d8d81195a342c71293411c4d3d6e6568d0b00b636040fc8f5b2b4d56c605c9105235156be06f92c2ab5b32a40fc8d06ab571acc6b755a9a752103a7afd5a9195a016c0fc8f5f079a40c4a20d3150f4e1c5a7afccad03f2016c81895a70f4e51047af55a9995a016c5d98d07016e07e4ad3cf9f243240c2ad2c0ad22e5568e94c95a185424f72acfd38f2b3b44446f7559b87660b72127c24f016209c2accc0c70391565e9f594a8ab2b0ecc1ff559387721c32351c60f0d4552ae29f94aaab2304a48a3558f87ca36923a2c74504e156363d682dc8b0316042a454a3a7664fac0a24ded9bd637b4684864f1c4537ae6f5864b294537ae6f58d06a3ab0f5c8ea558b86a2523418d54fba9f651c2ac4c3d7075d561e1a98400ab0b179c36442fb877a0bec5665581803a005c078556b8cf6559630c8692aac31b5437a554b8036005407a483d8f2620f2a9ac6b91c1d219e1e28866a9bf537c1fe551982320b62a7ec2bb05b5538626b9074a9774f6437046838b6e16f434154998036033a9a3c6bd0aae04a49a35451876e0ffaa25c3b729f945a65669169266948f691e8d4085f704b417d540d85920cca0a4c55f02911d763ae8400a68703849a153ef8c7e1a9c38e535d8f36540a35bc63f27491aae35586b70b494ade35c82dca50f18142e1523daa5e38928bbc67d09993f269be94c927dd3c7ea4c87709e2b0d4c1fe4849878a21226d0c4d720e134669ee81651a324a626cdc5df041d348614c9286852f45546c04293852e0e0c1494c938bb618a42d986c4965708f47e4414982924552424c76f2236212416a9132959b0ef42ac812d038522fe2af812d26b904fe01d813e90cf545c8b4938e8f6b0f94a28468d8d6a532a089c113059917463b781c28097012c95b436382b215dc18b87b503ad0bee8bb82dc829321d43ba831a826b003400a809081f7007400780ce80b7219c0a4805b01f60cec1b2956a81f703ec433805b2a32052409a82b6840334848244135a7660b0c2b5892505f60f4c1f786ff036a0ebc12e9423026a48ec8b093eb22e64ed47d6829f1e420d8c1009027206608ccab28f3e86c73c841618331117e1afc012860300ce54d4656405b829203ec02d81ff86ca0ada02dc0fb056e016c07d951910ce1bfc1e9814905860fbc2e8840f03fe159c492871106c606e42a384c3256a479c17e43638586159c37f83d307de17448b0923b075e0a7c14d83311e42552c00680092a921b6c0be91210a7e1304261842f09ad07fe43383d32a3205241f780fb0dfe0b0c2e8868c80b703eca8c88670dfe0f4c0a482c307de174402d81ff1eb6394a0ffc86701f605241618567124a54641e983ef0dfe0a7c1988f211c4a05ac6cd923d195a187ca9a904880b7052407d951910ce1bfc1e982c307de174459583f7030e0c2414782cf03fe560472983af053e0a7414d8f211f1e3e6c7c28d9b00b617e478a821d046e0d8a2e8c5d1019a06eca0645d18086010417e42eb81a63e7a0a4c86702924ed42e888670292546464983f31f5a1034433951919260fcc0a48fad07a64ed45669173276615ac0db86ff01f653cc6d08f3f208e12d438e82eb05f6080414f8f1f204d3eb61e982f5081d05260a4944a8d1b03ec0ff8d8c829303ec346814929c11a363468acd029203ec7d6468d829203ec1b58d0b0d1a52ec7c84149a896558420680fb10ce034c1e98149096a41d2ab0d51910ce0f4c64983f32b0a2b3407d80d30ace06dc37f940d208e12d438e82eb2ac23f92ac2d51919260fcc9ec836b0dc21a3482895799b4a46b636a8e1c8d1b1a346564d8d89aa3e522e8cd8d2ad508061e986ff051e0b3c17582fb0e220a7c1d79027209640cc14d829d0ba23edc826805b0bf208643c791ad040200dc82384b3208555ae39482f520a553867ad956a9f5b3d6c7c84c9399263eb46d24c93a89603ec433836b29c24ed46d28f5b1f22324c1a58bce99273e44abc834b192553860568da51c0655e4622540da9c25032ac1c3b504e1559e0048140924b0f4caa8871c917f22fc1b08924aa974734abf554987a6004435f95418602011c17f540da81a4bbaa2cc013001203427d6cc45162e32b470180811f59514e00f80110199219e71394532a32219c07d8b2b078e0dac39094591b422c5caa48f4e9b430fcc6d054bb816e)) (q (ReplayFast.packedGroup 6 0x4a1a731c4551dee3b74b398f07089a39dc9fb92511d960c4c8f68e6300e246ac21183ab0a8a0e8429c965f09a6135c2618515008609fc90391ff06e5398e7318ecb07560e8478282ab0522346a9fbd67307420e9c91283389dbb11542268edd07420e9c73b93f71d960cbc11b830d18f14fde92893f7221158063818701083a5802b3ac70110b559ce380966eace3115c3a9566f8c1e142436e54ef8e021bfc17994eeacdb1c0436e86df09e60c243a8c75123d559ae28686dca50f1c0c380841d250d59a638086ff0d85599e03a850b08ca46aa770c6ff0dd2569c77056658dfe3bd2b31c499084d597e38186ff2cbd47b638191ecacc31c0c37f868f1c8e597e140957aa5b7117496d4ed99dfa1bb476c565d9dc61bb478853018a164c02b2dc5a70db958f6381870103de106c2f585c28b93172c2e48ee8a11f0f34b1e4eb780d2423a543c64b1d6d2a165438aa10ca22a12543c64f0c9a2a1ab2cc3cb038d595e79d824104764092b2ac1271e3e3a12139c0df04e54e36074938caca70f0c3268eb684e715cc2a88272aca30384acc45d5868e1c22101c57d07da078a019c0330baa080ab27c3a5073e0cbab26c0650125592e13f92b4a57709fc95d5649890618aa8f5c5ff23d5591e813903304663cfaad6c29715394266a5b91029afb56b46be4f5d84623d72849d603238d3d5e8498f571ed208c47b05093a13208f411b9092a133426411990a6aacf0054ab355f9878e57e42075645a7a2070238bc3cd0e2d590e2a6856f228e590693085868ee70fb43b9563f82a60f947aa563d8e3e1c62b1dc565039d51a61e783a328d158e62af8585230644cab1bc61f06961be2b1ac8612a19125e359855b0df613642b793811042208c400911b09ce1c2c383837d092e1e62b19c3b90c9a4d64aaf56318d2258be4278826ac5b0ff4b15c4a30b1958a62a98a0eac4f0cf41fd486590262192b12c5830e514b3e302844a8cb31964967533381d24ccab11c5832c431ca48ea561f8ade16229b6d3350d7a4db27e3c3bd03852cae5958fc6ac3b082410580090b4e49027d9c3d71f6554462bb9510aa8b1574aa241db87ca076a9f6c3bd27d94e4e2b19392a6df0eec9b74eb78aa23ada9cfc075273d47fe0da82f123fe333ab07c3b72c1d11462858450ac370f7c1ee8d1aac330bfc96b82fcac2f0f0c385561587820712b09c57317a958461c88332a50b07c4942560fa4be0712b06c5730ade30fa603c0df180d582e2b98a26ac130f8494d560780e6480aa69c0df29a55816aac833288a301d422856038026002406656018c26170aa35c4b928d557fe1dc91c4abfb0f040e155fb87a61c72afcc39b07220bfaafbc58d2beb128c20055f389323e52af8c111028157be2b5871cabdb121c20d842d0b8557ae96f8486abd3029c1d75455836e5152af3d4bf0395108621085bf0b6a1b7c28855e5876e0712af1c54f0a9a36b2541c54f0a9a2a0aaf0c16b1e41577e823906b04863d12aeed1af08661ccc2f38302abb715ac8b980a1284557668c782feabaf529c2d986c2abab176c2ef82feaba715442a68dbcaba32e446d880b914f9573e9e98ce4ab9b154c2a7854d1729572e2a9854d168157269b38de4aa7f0f4c35f871c827b0f4409e8045038d0b1ea4586c2858b0b141d382c72a7d571e0a58f54ab8b0f748e255c381722c7aae0c5e525f11d1e2b9874703a956fe83590710dde411a100c201204d096e1e7825aab7b200427355bb8aa2154c2a68baaab7344bc17f54b1a04e09a4825547d8bc610caa35c5e328f942961cd839106092f165e2835d068e2f0a5adc3b7076a0ee45ad50979f7a3e5407e8f44a12301ac847c03d01293d562b9874703ad2c9605d80b716493d4e1f094b0999f0bb4a354b79999e299c9e98b7895872b0c1a38ac49ea33d548478f53046a09047a8508f9eaa090c11c8f509ea73d4c11d908e9eab3d548488231047a3d42848d0a504663d9a7aad097212208dc7aa55b78a1a078aa84d1152a1156d62d984e0ab6701b40378f20a93f0f440da9161293e0ebaad5c7490801569e2d985a70d8530460f781f5182154961dc95252a1930462e085af1821453e92c83b9229d301e1f393f8978b2f141a58c06ab3f02ec9e6559d8aa2153c2a68de2ab3315cc1f08272aab30c0434e94c1aab25302acbc8070b194a0e9418400ab1f15bc27c4cb5996a0f0c691547b802651ea9bdc65107864dea0edc57702b2076a8a8d43122a2557aabcc5bf0b5a1b227e4c0bd0c9e3f223d5c7ab05b91ade95a87a7243212fa29dc53b0d6e38fa17dc6b905f555be0aa955d253555b60b4821f066954f690c930b038d0c9e193829ea9f306d42b594f8aa6b0ee488c54ef8bd21b12a6fd4df2a6a35faa6fc6b52b551d3e015874e9d9f560476785c2a95f01b40be401b803654f2a4ec0c5026e071aa3bc6bd025a3caaa2ec0652ada03ca8fbc03923ed5106005956e9f9f002c00480f281e300f4048401b803600540784f1d846240a2767cecf003e03c2595cf1d04862caa7e3cfc71f9e090478e4fa589aa3e921b1c3e506c550d6383911d26894b0e9d981312b2e4f728f8c569026e56627afc79b10ad3d6e1dc833d266a1d248ec47738afe52ba14bc05b1b0232b414b8c450ee6371c1d983e1069e537a3bac3d529391dce14b8c450ee60f2c7ad877526f2) (q (ReplayFast.packedGroup 6 0x38f637f81b50ad645224b1c6b312c538ae1618365060137561dc95129a4f0b0c1b283e9065d320ea188c818ff616324b1c6b512c52fb618281a905fd29367a78233208126f6a9b9646936f208c88d93349337049cb22497781d23f72188d1750621250e10a8976921b243406f8952927b278449e899b0ca2250a49ec64b0c9a24f245fc2bb117d25be1f692ea92d31bfc391489787e64f6241bc269106d212629981ca906f126449e478fa4c213a23a9c96f11ee04b47e34667937a1ae44b4442b896a45ca18ec893112e19344424097a36e3ae2018c697063a115420e841b136e00c482a905908b63d0441b858d1046446c899809703561bbc8214097803200440494031863a26dc22a8019149a116422b8f47012e412401880ad244e494c3b787771fd2208c43b858d22660b543c74031863a293422b89b708aa11647a3809720921c1400c80111f2e00c4333925323a2024c7f49009030e042c21588230b1a20da215c7531092464488d87532266174c21546678b7616b424a84990cce41da04bc0190022025a526c31d136e115420e80190022418c22e8f43149a025c8224a4d8e0a16b42df86c3063a10744db90630dde41924dbc455134b16d42d6862692cb11747ba427387ce09ca18ec31d0d2e20da43dc4e30f311a5e34b8e951d2e259483a441187e6078a18ec58d063a208c413876f22361d4c42792272266501c22185d30fa226dc32089b7134a21ec20886a90e5e19e4ab249b381724c7a2cac6b32c710c762ca831d0e0a1c822cdc67d22b516564d9831d083616542cd8e8d1d1245224d9c41b20ad25962cc8593229122463b8880309d120de3c7916913651e3e448805b12c91d4e3b7911b2a56139489946a38d4e0464a6846978b3a3abc2ce85910b2e3ac48a4431d8836417a18cc31d063118962d385b10cd518260948125168117b66328b37024e2b02044c057005202222f5c3c30c9a154438645cfa66252ea221c5cf088517262e48ca90c3a32022e4c61f0c4637521d6c563211d01860308307acca3ac20f3c3c526b50186030869725bd025e0d5809680c30eb403081e71cee3a6a10ec0672851079e1d681e700c3018430541e783ce0eb48f696651e19079e1d6821d0bd6079c2e4868f060e17b42358e870486320a2f6ce3d0dde39b4725421d8bd617b4b39821c8bdb53bc30b96651c5517ae0308e9283cf01842268481007a19cc18383ab0a820e8475b94ad012a3b1c73082ab00ce0a446938a4d03ce03845f645c9acbe3902226c46d21210eb60308eef1cee3bdc22680611dde39dc77b841d0e0615141d685410a7207bc2f486a329de3b62226cefb0dd259cc77e406180c23a5a221c0312cc50c8e26c92bf228d01862f5832300c259943778ee2864739b47534061a9de0184b328f0e80c3397c030821dacca3c42030c44d060e1c0c38096651ca217b42f884430dba1b7c279850d06120c8c0308063043a47ac34287e3051e1e4a030cec51cd239c43a98061236d110eb3286111da2182430894ef060e1134b328e510bda087418486e109e618948f5421da9de59942e48063060e087422186259c921f7a2e4ce490f1d087603194ef0b9217c4b328307043a396431288371c931f4c7244e598cfa3c32312c625090231d478645ed9dce39ac3a984e50fa244ac3ee8e590bda18443048ecb1e0a018c8f591ef09e639d43704e598e021b7436f84f3064647ac7654e51889a0c1c3808e4705e206a498585c50b4e17941b986dd064613cca088e511dce39147818ecb005647ac3ef87d304fe109c24c8e589ca33944768823b2cd9189673186249ceb0c2410e867d1c2939ce09a81449cdb17a4b344e5facca113472f8f089cc7394411d8ed09cbf1b3471594ef2cb939267878eed2ce239b2723c04725a517ae22685ea9c8359947854e2b9e121ba4787444d88fe11342694c759b9e19f46ec4bc3890618ba305d6651de50c1e3058306889b151429c965f2576130a186c6ff0e410c1e74d8307061a3a4c22d8e30861b0c1c22a803d089a31d46cd830d1de202640348067178639d2186cc75009600f46cd844d00ca019c034830d08ae3a6a186c4550a820e841d38ee71d8a397c7399233061a3b4a63ac45501320c1c63a8e2b0c163bc2715c44d00ce0c1c73a806917873b1c0328e610a820e841d3830d03563b52186c1e7067608e4186832f14522f0c0708c7098eb11341d0806700d20e9c63a84571c820cec1978e491c8e0e641d38e2b1ce539261cc83a71d8a38ae0d38e2a9c8f0c3411c8c789c830e641d381ab034e3b4c715d223060131d674d860b88aa18ba226c03d08aa0252183c3071cee11542268ee7235e182c34bc5450a72390cb2584c08c17113473b85eb8dfe3bd4784444d860e1bfc226963d0bd61bb43748ee129de3bec77a8f0e8bd7150420e81ef0a721c0c2a283ad0bd61a8c37f8efd1dea3c42226c701089a59bc775444d8dda1ba476994ef1dd10c1e731845d03de0c1cb008455212238e43808703083a170c3058e490a8214e42a283ad0d46393472083a1074e11347168339062659843118c74860f398c22e84550bd217942d385cb08260c1c95e804f00ea01dc0358e2d1c72391c7258e2b0be647b4724863305221a5cb398e4c8d2f07ac34b83130b4a1e4e3c9821c9cc739dc7318e4508aa424273bc1ef0bbe) (ReplayFast.packedGroup 6 0x3584665864f1b05224e2ec8668911f30941e18bda910f4d9c6e84885896647f2440c0610476090475a487f9bfa34f433e8e1e90fb180c36e48458e020e841d38331065e180cb3541998076019c0cc80928fc70f841db85530ea752dc0e24697824e0702333c3a3072a0bf2304c1f904dd17b68018f3f03123f922dfc5bf158a0d4c56045bf86b20d7c62f45bb8c1217b22dad46b2b0a1c722d6c00d10890cb60f485d7006e4da2008c32d0022246434b89d3113a27142a69651136110861db85d48023004434b89d311d216ec210832d0b6a16fc36e88fb104620b43b787cd11ee1d4c1db85d512fe067e1f8816506ce4b32008c5bb00224ed434b9579033e4f02008c5bb0d2e108400885bb0b6a16b42df86dd0e4a1b0c846908b0fc6199c1618367265920de40187f08b7716ec34b89d28b7700444c5858d105a1f342dd474f87c24f3a2ddd2e911951416837893d20c110ae94a8822883f0ecc1a883fc88370ee490b432d8022262a18ec23d0e9d08ae29c85410b3d067e39480118022227200fd4e7042500460cf8697002208ac00f911108560c7428284d520e508ae008819f0d2e10ac88884d520ea1c8441b8e3c806302040834011802200c434b89d311d21a5c4e98f75033e107c20d858b10461dbc46588f71dfa19942b384c3015a266c4e2402387d20cb200cc365237900460cf82ad004616d400c822b063a16b431486cd126216ec3f18011081a511c4434011926216d42d68019045618a400894d50a2e02522ddc369066a0684a6a431d8d9a50b448687e280470c7400fc19f055a008c00c8011003e4a1218ec31d0a0a10ae0cf82ad0856256a282c5b50b7e50b436e442b833e0ab42dd85b50b5a16fc767850513b62b8c2158fc08a0b21fc06f8908885719f44d8431d833e16d42d682ad0c520c7448f89530c3e41f218ec5b50b5a18a418e907d0c3e24c218ec927063a24344a1903e863b067c15685bb0b6a16b42df8ecf11263f0a0cfc42b0d2e274c0cf831d0a0a21f4411876f110222141e08e85111d220634b89d30aa621f4411876f278a253243ec6970b1a274a282c8a9114621f49ea88b888570c7447b441d87823a12196c36525990c761e589a30ad639b41e589a30ad6107438e95791c7a1a5c0da819f063a16ec00f842b06ca0cb4130851d0a0a3482215c9a31c7a1a5c0cf883711010cb62d685bf07d20cb220ec41d0856268e0cf841d063a1a5c2d685bf0d86268c74d872109ae147423f85051e19268e34b84d50839265e7ac8233048242ca48eca4d2061234612a83ae9103274c4e2854d11962464b1f897e906f15fc28e46e7aac6208a0cfc837285a00442d6820d0b6a00642df888101ae4a349ee92410dce1f8c498902f207e08c41199051033e3d32440c837285a00442d6820d083a16d42df88810dba234448687e3205e40fc4988233046a3d34b24907c921b0da40b2833491a316d400c95a124812206a1685b5003216fc00f80f527ba1b9c3f18fc2906f107434b89d3106e24344cb891d11022344b0993d2932f16d42d686290022083400c921b012a120490d490d8b6a16b43148369081a16d400c9241002216b4106903120fe410411a8930906f1a5c2da85ad0c5216fc1e588371cea1c8497f86df1e19221e2da85bb0b7e16b476788931f8920de1e5841d0022007c8b9856b276a034425a95790e3919be2b993d2883b221c41b866f0b6a16b420e841b121a15a41e581cb034e18a4243493d898e3ef247dcf750b11221e7818837932e20dc4d28edc906f19bc00c890d24a64a7a337c011003e03442dd85ad0cd6268c20d8f048c171c8497f431d8cde20dc29c86ff083e106c18e88870986514c29c917d096a3a7a18ec60b0cde035c29c86ff0d2e274c20f841b0c7e130c05693cd063919be41b85bb0dfe16b4337893d1c81182e41b88fb083a182a47dc83711f6599473348fb9362131c5718ea2910f16ec2d68668906f1bfc2dd85ad0a72106c20f88370cd212ea41bc6ff0b7616b43378ef90022007c0688061083640a477288371cad21fe43f888701c223ea43fc0e901c621fa7d3c55709b204a49b64f7987e2078a7bac57113613dc664093ec8ea71d4c4e24f1187c2557a4b1c9631e2243cc37590c29e231ba437790ca92c7432487d86ed21e1199e4b186669e1b423483f86e921153c1e1ef83fe9e0716d42d6841d0032004420d8f029e0b415caf9906c939b58c42c647e392fe1b544e647938f261f8a781c62928fd3bf644e89a311ee27144658efb824e551277bc3c11f91278630f8fa68063278401888f69deb454c0ec4ef38c9e4c62486c5bb0b5a107c20d9453097a12fc2b38668912724344494ef187c25142777c3b9271d3bb6b04911727e93bae0aa900e9dd30edcb2a4ee782aa401a770c553076e485a474c5530a9a23a276ec41d08363b747bc845708b63dc276ec41d083643344b290d69db33a1409391969dab128c1fe4ed38b0a4cac4114ec78aa621a2762c7fb27d93a6e0da856922913a4e1b2840e9d1b04940c94e7787ce56ba73ac5ad0b7e1b0a210c41d0afe059c9f284209ce31ae48a34e6d803e508a735cacd269613aa734c42520ad398e36a90aa9cc31d249fa4e5fa6921be20e7c3d9039d38ae1e38e2a86030f4c1804e598e520a5a1b1c2bb06821b541b14e5187724d82724c3bf2699))))) (q (q (q (ReplayFast.packedGroup 6 0x70c08c91491282442c44648958b5e170436181e712a223cc47e836711ae0cec1db855907fa1f143b781c302324524485894522162252485c8f303ce254447e833b06ce453c46bc3db27b2235a47ec33b12560edc47e89b912ea0f6c1f093d9121523f61db88fd12ce2b348c8c2fb0ede0e0496e48fd876e25d48b483db07c24f6447e495192a2079c8c888f292bb0d4c1a3895ca32327748c883db07c24f6448a51918abe24aca92495193ba07c40f38c11072257849ec88d711e607bc351c55f076e0ffc3519524927702dc05c893a9117254448280df1115227e1e783308907120c44f94d0a29307d40f792569caf136462f46a38d4e1f1472b8302866307d40f782ff0d460bf20f3c8f303ce17042db86dd13ba46440f881f506760d4c198914912d546462af81f303de27244a491970ede446c91394070f9e02b431f919112d5465e1db81f103ea1da43e293f507fa24541ed93310672231c0a581951132020449749c98abe271444c41e78b8216dc36e88f3076e07d40f789dd139225ec8cb855f07ba1b54210960f03ce25d43e286a70d6a1dbc4b5952b02320c141e7894904d240ba8cbc34712f5223644a9325111946461e7828c9c7308d471c51758aae1accb1a514987223042730c3b906a639843e751478aa225e489ad1832c3d1d263a48381268d448e15d9346999315cc8e549798aa254324bad52107f925860ac93ae91ff0edc66448e58f8a1dbc4638edb1381235e1f083dd11fd22ee4ba914f12f1227e46b889f1175235e46b88e512c1073e2b581cea22f0f0c54350f38ae6534a241c6b5090522ae1f683cd22c1227e455812d113d239609288e4a19b15f400b801d22e2078c1f980f48c5716dc2d781f1001e005c0f780950c563cea743ce8712293ceeb2b8f3b207208cc81550ab8b6e16bc0f881ef2062410411a823320fe59247a74f8da062414c1688f8ca11f193447c48ef91de1934469504581c20412812c6a705b93f861f089148e934cd43a4841e9f1b0b4ca6848d7824e04a446b4e418aee05547204ea791a602ec46f40fb801e007406691d501f53a1e44c947113593a0e34182aa9cfb06d437f83d922c1395637590528947128c200492b9256120c4b3492b8d6a2772490c9330d6a2512453c1b5114d07fe497892103fe07c400781f503de007449580cd01a206d42b482b707d20f2c947832f22c20874a9b8e86925707c40f78f8d1f1e08c47c8492183fe248472a8e53204a0ada490c00f003a033415b81b50b5e07c400781f3002e17040fa81ef07d20f2c1b48365075e024437f8e7d1d0638c436282331d4e248435a892a9f9303f47a741ff83fe24ba7a9c0b7015a45cc4794f339ea61002793c8cd01c2238a542c391065d120e359896083ff120c0ff48a787d20f2c8b041ff914e3ccc0ff8369056d22ce134902a83ff02ec0078017012207fc1bb83e9081222cc0408e311c5e4582459c0ad150a45fc45948a7801e005c7e488f91e663f8404888a7010238c471790251e4e24da812c3e9081245827f0c36706d224cc49b83e107660fe43e1911528e224fa7e4c1f1001e005c0fa81ef1f92591c94c80909f930fc49f285b703e217040fa8fc902ca1b7419c4fc9836e003c00b8091114e0204718916108120ada241c00f002e07bc0f89537012a3f24007801703de07c4a9b8095046208fc81c8483206d3f2681282392056120c8144f7587de0aaa799c1f1001e005c0f782012c8e025424190469e4f0fdc15b4f1f923602dc4674a85913e02dc4534a45817602e45ae4a3f950a28fc522864b148d11d626a84d708ea130a786cf0d1e6640540c78fe09e1b3c34793818d1fe53c360c581891ec93c1608393cb0b153c0e0098009019d3bf678f952a91a30fb42be8f19040650bc0db86ff079a4e4438f840f248e234277cc15906821b541f291349ddb50140eb4ee58aba02e4b074edd8df6155c3cb4ebf893a14bc2744eb587c252d4a694ea387e644fa74fc43d099d196612f865880230fcc008409381263cfa74dd3cb020d39ae1e58565260639ac0e54e978ade4e0273ac1191cdb1ae427544a389461622735c20313b650ba733c3b926b20ffa560d14715824a6a72bc1190ede54aa008c57d227e00440f14e4187c238f6aae81d69bab0d7c1dc8eec9abf44548e44d21a6664722665c3b72a61332692f8e8498bf15640968e6a95c705549864ac190061df2526c02904660154a07821a8d4b180c35285c2811b023c046802493b70284020801093a74ad4ae084be938b52349e249b18ac615f41ec81cb26064fac89f81e3014200420dfc12506a252340df49a580e246aa4d1c3b926521d246ea499b89b215bc27d460d8c1a0a8c18c822893170114a35843b0bce1c7231bc637014a124a008c01122451dce008877292ff0044af3425b8022096a4adc0112a7d254e0089496929b0044a4f4943802252fa0b9c01102e5058e0088162927b00449614671802219c240dc011103524c600894a8924f004495343a980220ea248fc0111d7d2466008935082eb00440ba46bf80221afa486c01123e5050e00881428b8700442e1402580220092484c721052d23ee83190650dde411247bd363098210d2474ceb12cca3a5a465c4d91173155c9b648a9807e10d2451d2a90666089a44ec89d114633043258cc8914719443268d5e913b) (ReplayFast.packedGroup 6 0xd42f785cb08261acc35486b50dde205c82881eb000640fc0979187201a06248d18f4c91c74b94985908905e21bbc82848df890241ca46cc009235521862a886b510c21f3a46bc3d92bdd23561b486e091a700340048180919f0f0cad5870c919b4fb43fd9416918f0edc8e248bb86a60ec2457c3e512c11a5e2ac86968d4b07d4352421d8076087231bce7d136100661f4801880670b5c01943a9873a0ea2257c4af0c6d22b632e946088db11b493f48ab80c23af2453c0611c69227e0308eba91170184760481b8dfe53e23fed2af10351f8e1e693928f530f7c9df478d87a225fa162c3a505891b7e00795488d170f0ca1d468780c21e32342c06125910eae0308cce87530eac1d4468386a63cca2fec3d922ba1994065877525ca50f22dac54d19410ff61ec947926f10fd61ef85230a4e13343d487fd06f6515a1d8ced50b110c466af882086170b240b09204852305dc4c341e78dfe56220e0d08705223f120bdc28f0b7a16dc34381c1210d00864c381f120820f6c1c885b70b5e005c01085c103ea07bc1dc895707e60fbc36f908d0d86422c4958c11060a0cec08c83fd0f8a1dbca9588f3027205ec80783131175075e0488722838319f44d64091812222620d2c33d0576566a07dd159207d02460d28e7d07b2024445680fa834b23cc1fa81f30dfe0c440e083f303ea06dc1d783d703fe003c00e80cd076216d40f88553034a066c7c781c50ede1f14411840107fe100c18589728337154c05b819b127e0f742b891c4838307042da81d7119a15cc0f386830bfa3c9c88c4683815a16d42b988eb062207cc0f7868311be0f5c2a7942b051a5664413882d0c7e035c42787cd0d22233c3398343128223622fec1c1076a234c1d880910dfe16dc2d781f103de475445691610c52505446741e783ae070446683e12a02238a0ebc1c10b6a154c1db81d70fc607143b788230806241a0ebc1c10b6a07cc0f780ad017202dc77085fd120907062da83f503e607bc46d89010ae64f4c49b83d7038202b405c889f051907061fa85b50ae6261446d93d3126e0f5c2a9858b104a1d04413875b10461dbc410911503ea07bc0e281c102120de41de811903ae257c182818903ce1a9c457836712e258dc49145fd91f20f5c46a431187ea0244188962105650c461fa85fd0622261a2fec8d7130d16d604889ce87eb16d473e83eb07e903ee8b985bd0b5e03ec34d94790cd516d61fa86ff055a003c00e80cd079a0fac8b085b70b5e07c40f78e7b1ca63c7c314941287eb22ac48a88ab07ea255cac080df080e3f121fac8ab2b020f3437f85bd0b6e07c48b0868512ae39fc72d82911d4103ee9bc80fa8663038c76341a591b624dc9ea89828337236405b8934822b0ef48d440919116024473e819b022a0fcc1f7833107b6069208ac09107ea04544ab43f59116066c0488e7d07b6231c1af81a591ca10020cdc88b07ee024473e868b03360fcc7d982b28337222c048868b033639f41fb83f51f6607fa0cdc0911cfa0fbc04893b712d627044458091276e17041ec868b0ac61c7431f93b322e602b42da8e7d07b61ae41d993b712ba17042db86df023207c40f7904f20b64224816903d07fa06940cd85d70bfa1f147a5900b06264dbc526488b91161c7c4c3488b930e02441ec8e7d0dfe16f42db85c1114e22ac1f586df0d0a56044a2468b8b5e17049db86c88d0724ec753462b87a65152188c3df12ad06fea7894ea819f0edc0df40918c56033c37f800f03e6005c0fa88fd0d060fa41e693a7075e02441884683802e00740798683128207cc0f781ff0d160f5c1468665111525060f881f31ee9222e00b801d01e6222c7c280b912822602445c68303e2222c05c8f8f1f360a444ab48fd8b8216dc36f8683002e007431580f303e207cc4a782ab07b60fac4c388fd11e5253e3418017003a18ac07986ff1282261c38f83cd128b07c47578fc5211a421c820916105221014932894e92831a0c00b801d01e63f8447e868a8c57033c2b186ff03e607d40db857d115625042cf862b128a0ebc1ed83f30566261c8ae88d791ae23ca4a2c8ab07ae0ada4a0c941115706dc37f88aa9283261c2ce81b7019e158c37f8f9f128245841eb8f53129125061c883db07e6462415988f30cca235e1db83ff0f8a1dbca75899e8c5706dc37f81f303ea07bc3888713051a44a41d740cf81f6167407d800f003a033c06686650dfe158c38f83d722ba235c2d781f30b8207d425d8547075e1b244a085190c5624ba4a0c00f004207d40f7814105fa3ed415a490ba0ae259483548d78b26235a47ec3b707fe23963e191151d0d235e007801d019e12cc2d780210b8210e428984e11d2a12da08ac57d1cfa0fb42b5828f0dfe06dc2de801d219a0acc8888fb309261524280811491ab199414648ad880e1ca244fc665130122561a395f4911b43cc06f91528d47068c1ba468b91d62354466868b11c5120e1e2855121320b5ca9241e783ea07bc1e782fc82ef22340f388f3112a277444f848302ee27244a4417782ee0cc61af8347115905de0f881ef06620e4479081770d45120e4ee888d090623ca44fc9dd111a23cc24189dd112a227c479417787ba3f840bb897a912b0cec44688f311ca1002446c1e712a223cc47e836711ae0cec1db85af0b821b0c44a89b90abe0ff43e2876f2236)) (q (ReplayFast.packedGroup 6 0x237e38f83cd07da080c20781a30a26234246dc5c111e922e6209841729d615744d948b7882a105c2bc91a703b122ae0708f3291331f0c1af888b87724fd2424c55b1077192c733481b8d665492277c6fb0826106420b85570d6613ba40ac3b729f51f7620a84170996038444d47bda6121ef23ebd3230ee114c62988579116d1f5620984190d66155c8f092588f0714643c188c88a63155c29847838a261f5c40089cb0aee1f5440a87832c121f744e1841313120eb435384ed2a3e046499088f48ffb104c1d686a709da046499088ec8fbb144c3eb89cb0aee270c0d88419082e3b744ef47d98d66155c27347d78a261f5c2bc8577134d1f5e40687d5139514c62098419082e1bec35993230a611f5620c841502aa13ea3c9c6a7075913c61e391e889db13b429284f08f1b1e3407180df185d1e3669a80e117e50fd607183df0ae20fd48e2840306f64e0c410427b84f60eaa3c2c6a70df11de62c693cb27cd1dce8618f81046e42ca3a4c3530e911d86ae48df286030b0c18046c5990e314c3278ca48d7f03843bc81d48d0b1fec08a4671882e10643cb4669a66a22e443a852b100e4e0232ac347069a0d045744653808252640a046338afa05cc0f14261806e0982124c84f0f2a1d6c30f808127ce0d849a28269049118362b98c3a8bf33204a0e45f387b2576a2f7c25d015517361ea81cc8b970e6c8b245c380c61e4c8f7400f801e276a046c00f0119004600780108b83003c73545bd801e1dca2dbc00f0f1916be007895a8933003caf64483801e250a226c00f103505ce007817282c7003c0b14443801e24f2214c00f0ce10ca600787fc864b003c4984175801e05d218cc00f0d7d0bb600789188287003c0a14291801e170a012c00f0049098621485d72571096e9228718842f14cc0f142098aa215c476941f58daa000a0f9c3d30d9107be32681ee83e319f44bb41ef8aa2447a0f5c7190ace19aa0ebd07f046a41020cdc9971eb2425411d909c82f7193488f4177a1fa054ca5e40918aa2100a017c0e12a6900762a8919b2669003e4eb800f01222772007c09103d61c8c0074017a3ca1522007c00f03d62264048801705220072010c67d210d007614b898720ea42ac0f790311d623abc0f890410b6e16bc2e081f511e605ec01091610506096c1428f9f12d6420c0178f8d09061e1419d83dd2256100410b87c90be617e499f4017812207ac00781b507aa05ec01094e8801f07ac04882b302ee066c147800f03e6005c00e81d70c9a08240108eb1129908262d785c10d8a248484541ff87e615f4a7341d78b5e16f43349082833707ac0eb417783d6024444c800f003a03340cd872b02ee24dca2188da833707fc1dc8177033507fe2d785bd0cd224dc46d864d016e3ea20cdc5af0b7a19a414b81ff21063e7c32688ef033624da0f5c09103d60f241e583c7081610242d785bd0cd207bc841864d11de3e3449941eb841209848b0854103d60bb400e94811229098617681b7122907ae17680910b7a16bc156866903d606dc8478e9c83d702442d785bd055a19a410481f122c207ac497826111563b341188ede83d702442d785bd055a19a420681eb1e16193448d42ed85da08240e88017003a03cc0f881f31d050bb60e88209113216f42db85af0b823b3c4ab80df1cb639748b042618c9a2522104c5c10b5e16f41f685b707d63b3c1f48407113207c44bd891512ae24bc06f82151f9507ae2db85af03e23b4444582350c523c22085c357213503ee1f981e681d73f147e48f9e80ef159c38e405f840a254a02ec329064a0eba02cc10b00b21cb201ac059013a03aa001c8e520ba23e483e800308aa115c22e906720e63d3401a9225089a03ea01ac8f920fa239482e800308ba3d34839845720ce00d4226902e806b00d4828800308aa239482e88f920fa115c83381eb08ba3d340359225207e494c7f785cd0f0a44ac02f88ea806b23e483e88e520ba000c22e85ee800741cc01a8f4d00ba419c02b800311ca417401582610116061c47c907d0be208243e887dd27fe13cc471807709a21472104c8f920fa00d47a688e520ba00ac104426191f241f4472803520ba3d34015874d0fa6082675c849500ef4b9c846405d88d6238a009c84903c5000e0019081002600d47a64013802640fc47c907d1d523ab4121824120a20bb4817403591be238a009c8f920fa08ec11a8f4d284240ba001c8e311f241f4001903f0476004a001c8e311f241f4001902f0482004e46f8f4c8007238c01a88e520ba23e483e85cb1d52004c89b90850d1e18cc34280431f3a110c24c87d10faa1f5c3ec87dd10761d8432a865304c6000c02e9066806b23e483e905111be00d2009c8f920fa239482e8ea91d5a004c004806f00d201dc7e18f4d20ce090c82892c7041209fc13a8f9d0c1a23f42214209a58e082410682e10b4e16a414f822904c20c62176c5e50502296c105800b00120bb4170822d053e16c41308319044d07ae47c907d0be607aa02ecea900ba3f0c150806f24ce1a12480c5b90cd523f6952908483bb0a1c158401b80da077400d48e391c641ca47cd2cb20e523ae980900c91cb41cc23988e3a58242322f7d2751e990be625992e083d7489481f41dd81ea0774af4412f88f218ba001c8e31fde000c84493f1262a0be41749051162a00d61218f4c8007) (ReplayFast.packedGroup 6 0x1ff4011896c8f831f0427647fd89de106448c400f87da15fc007896e8fe3452c0d245d5876617523f6c6030fcf176431447dd87b21f9c9e387dd039d031e06080c7004917662ed85d911ad1fa632688ce8f8315bc3e047e780924b5c9b188d68f1f104c20c854d0f1e4e023eed46b11ad13be22f89d109de15344e1453186a657da277c53113be13bc47a8419082e1f743f28917036215cc956856b0dfe06d4209841522e64ecc7458e9109fe12b423287328fcb15fc4b783ed22e64ecc007c00f03c51f764c488f50fba15ac3f2835f11491f763ee87e58f7a0df23eec35312d913be27789ca8fb315c440f453189da270c2988801104616323ebc419082e06c42b992ac8f8315c44d347bd8ae226ba3c9c571099519c620c8415125d077e1f9832503bd0e164e1856f082610642a693810ce20df441186eb2b790df620c84170b120e14410837f06fa1e62277c4ef13851e0e23289a48eef154489a87ce8bc71a9c8ae43858832105c1d88385070e4ab227cc727052d10ee1ec856b1316073c024912f0876178c46b44ef91ea13bc4ef845f09f22742338c419082a563c8c28e9689f315bc9c08823100214c2277c413083215ac1ec84ed0ade1534b20891a89db117c4e84461825224ca22fc461139613b4277845f13861e0c20a8417132a23d446d83cb135e226c070932f102225f40aa92ff119113b627687770aee13e43388155119119c622f87770aee13e40ac897d07d2052c4e18559035e13bc1b492ff274e0e4c4ef8671066513e64e18559035e117c2098419082a13ec27c880d0df620044ef879309cd1dde48b845f1386105420b942f0406035c0a58811135d13be277845f0e3e270c3c1899513be23d44ec93250eee24c2277c45f138606f42b2928f02321ef427688db036215dc27747bd88be1c7c4ef46718df61b343384777a2361f9a338c419082a19c2276c4611395127638f91d488c3118444d449b893a20dc274446188be1454209849b0f821ddc4cc88b508c21f9c4008531133a1ef45cd83ad11c24a3c353811909d91dde3e0845f0a2a104c20b8777117a11843f387ef0fae239c98280ad093a127c2ad863f272226ea3ebc413082e02e42ae849c8eef117c20984190eee15543eb880509d2046499087d911d61ef23ecc53111e11f5e3e0845f0a2a104c20b87eb0fe6118424e80ad01724c1445047c18936117c28a87830826105c4c688b1132215543bb89930fae14c446e88050f824c123bbc55508be104c20c841727220eb431f86a71171126e3c1849b0a2a26d44c8861d117a020c04c862f1e8d126e24d88ed09361ef440287eb0a2a1e0c3ee88090eee20143f5849b08be14543c1871f23aa1f6420e846112711f66209841511621fb446047bd8ab2117c28a8413083213a427381270d4e0eb4461449b8936117c28a87831142237423087e70fd22004426853111e24e443fe863f29c514c620984190fb1126e298845f0ac24a3c08c9305015a14543c184130f7a13b435383ad1326126c46147bd88be14543c187ff100a464c3f587bd0e3e1f764c9846111851ef622f85c10ac215ec2cf93b1135224442bc87dc8a63117c2b0928f0232170428a84130832155c27488050fd61ef43f28461036214c23dec5570f06240c0d8898f0832105420b87f101c215e41c387bc914b44e446447e588c222923e0c7f3015a127222fc45f131113e620c841511e5117e22f89d8899324544e5445f935e1f0430e845f11ea13244e18905126223243f4884d21fe226c4ac8897116d13263e0861d0f06106420a8417139615d449887e50fd2464c405884d0996132427d84f921fe035c339814b0d9a1b544ac897d0fc218bc88490628f4324ac34a445f88be26844ec87c113861f544ef9173276602b408c87a1255e232424d889a8f43104c4b686b912621e8427649338d7213b2498c413082a1fb2497c1590f6a1c6c27d4923808a488247ec73325c258ea45bc917135e0f843f8401187aa443c05f81cb018a00423f8c0e1116d19c633892e288c3104c20a808308c1117e22f89d88f4320043f347598dc2000a24dc0830826105408484610fd21d6222fc7c1093623f43d089bb0c3a104c20a85551246117c3f487f089371e843e084130832105420b89c30c3a155422f87e70fde200424d84e7125718fc35388d69173126c41b84e68f831e0c4ca47a191ea1e843c18413082a265430e845f0f823bc23f6c61d08bd1e8645c88f5125645cc05689170c6e0fcc1f884950f061e84269868927660fdc4d7895912fa19f41a390bb239e06a41b847a1882625644a5864f076a4df43f687a0925723f44ef49238826105c24d849d0c9e02b4887894691fb104c20b88fc917322e444d47c18f821f2a46cc8d90869204e40987ca92430d1447f491ba6ea072a47ec3b90ab623f2471c56507aa443c00781ca8f0714643c188e31191246635c8c5e91c7238c4e18905882610642ac812711223b6a3c1c9050a261e0c48b88f513be272c31b83f1122b25f4483c6e103e9241647187d5138523f63259355271d23e61a3914e91e719c440684fa8faf157c20984190fad23be9a58e8491d7157c20984190d66139a471c8e31312277c47588ed13851f5e35987d7283923b62af841308324c9435991e091d71e0c46dc8db122d23962be85650b3d238e4c48783122e))) (q (q (ReplayFast.packedGroup 6 0xb141d747ff81a624bc7cf431b9c3e1ebc1e28de90636329a3d7c34911321a0c4528bb1276e4c8488887ff023222c46bc8e091a0632941df87af265122c66bd8d052682329a452cbb106921a0c4588a99113222942b293b7079622f4156948e917b18c43ff82ad117a23c40708d6719e237ec9a08c9091e319b47ef8fd9081a227436283571fa122c61a48683114a2ec41a48899276e18c49db87ff153203dc46d868910fe3f6a452c5c117611a0e1a488991532370c1dc86831236157c998891111e11e3e9988911289637a2341cdc311320d244588a990f1e22945d88a99276e37f461f86831af522962be83f32242078c076816323e22ec23c7c78f120a2ec49db88a50ffe54923c7c78f00222ec248dcdfd222630fa45ecc2b1842533c5f0468381c215e434148b19b8622f43e2911b24b2382a452c5570ab6377a426c34723b11f5e472851909a50d263eb83f706911f5e70e8dc3077215443eb960d120a4712408c1df0a7a04c490847d78fae06dc6e1855107721c9c75888a120ea37f44088823105a13542b8876f22361f3488891c5176254ac4bc840112220b5445847ff9af61af470547d79c3a370c45e87cb100e1ffa3eac3d529391e3e6fe8d05299e37a2358c0c722fd0d264528dc315320d2415687d486930ab43c78a99069215c449d83c506fa1ac23c7c2ad127a226454c891b22fe4abc056878f0ae61f5a3c7c5510f1e162c411882722361d6c822884c92370ab448d493d9132030448d48178e72205a49dc571175e594c5aa40c18ad245fc8f8928f018204c40b181de923719b426a906d1236379c3288d0283db1ce40f649399b3e0d046bd49378c3e0d5c37c4935a0664c7482448db91b62fbc0718c2a8ef71dec9ef493384863d8a13ec27504fa0eba498c3c306f924be49780bb01722d52497cce9016e2e5a452c7211149246e336906d0c961934674491789aa23d634488f4922b04dc062965891eb21fc83748e1869a405a0bbc3e102ed226644c8e20917302647a84899962222643de8a991172241468289152abd22e601988e1113223d43de8a991a0a22e497487c50ede51145d848b98afa06dc19488b90f8a446c70f864d1c16155cac948e191321ef454c8de910c6341245cc8b90801226644c911111c124461ee8d9e92071c048df48998f7a240c4828a99187e244444c49158f8630fc488d11528e237f2482c3e1187d240e47a87bd153200cc0088bb111e637a2008c565002123d63de8d3d07be0d7c8a78e0a80b30fdc15940018002016201ac00100690cb6000832c8e63000439846ab80021aaa39ac0010e69001e00080068e77000439d472d80021cb240bc001102d20c600088308b4b00042d2472f80021cba39cc0010e7123cea9c94ea91e354943598e0a91db0f54276487981c619f443c47bd8f7a2c42475c0b911911ef63de88e091cf4a040be48e197624d9c70548798c9621e4348837b06f24492460d107244d1ef64608dc300661ef454c8c3f1c3e4c1488880ad1a0a37f4a80904507063d7c3ab47bd91ba2a646f48dfd299e1ef246eca99187e03dc344887f1f82236e06f80e11a6123463539398919f108c27348c981be04143aa8757222a1fbc99394d29183230401948c387a213b2460c5c11b8500ce70e8b11082600ca45ed1bb1a7922e61a88d7a916f0f7c69e40338066370a45ac3251bfd0fd633e83f4916344ec6bd48a58d1221fc84348a1880637f2402c805176100ce0198e1c913746b4001485d8ae22c1a1a4c349174107be1e181ee806700cc71082ad102337f46828e1f101b15c4b2948059bfa4f5468246b199f24f546fa43499bf6510c6784245a9161b72019ce2115322c440198e1f101a341488883488067000440289c71a7a2ec470f858d1022208c413876f22361e54427952b2266501cab581190d4e1ac435486411c561694122873d006521363e78d66906f0efc5434811976235ec76287fe901b387cb2988098ae237f2402cbb12886387a1a4cde90c9621fc4e64245994e367c1a48215010209123ffc0911bf91ff61a294828faf15c461547d59c36016c6bb8e191a024d0465147c1881a409a3dec2ad1a091e3e5f0965318791e0e2a88ed28ecb0b0cad146d98d664c4c99245a3858634622d0d3a1044e01cc94645098c3e4e641ab939a89df008cb03801889db159498181cb008213261f88633014244fa22fd31b2c6d10662bc867d01d247248d2933a882f454432780bd28620e0ca649582882b565c43a401f8afa0fb41e6871f003e2342209c35f2bed0e169d9813122e64fac0ef80c102c50df6994918327010c4e38f8fac800b052c011400189da1ef4000898913861f544ef87fd12da13bc2768553082610649c0878f06fa208c08c833b068e20044be87ff09cd00060028001122e50b43e084ef09da154c0d784130832105420b84c9255a4f7474587831d21001627784ed1192270c09387bd0f1d000600084ef09da154c1c387d680030e1427684ef0aa6117c20984150fae3d547458e910a12119429084f31d56105474880050002061c2d0815d0626489474045a1882a3a442d185a10eca217436c83090626494474046718bce10ca1c2c67107091ffe3538300870b13b44c48385139519c6276857309de154c3eb83871eaa052c2c488211016106420a89cb0ce2563c36689c312fa) (ReplayFast.packedGroup 6 0x153454a493392661dca4b6c47908fe12fa4b5cdb901c634924b3ce9b0b1913ae35984ea85cf0184173494b817e252a4b0c96115ea0cf457649659a7649646a34961868a0d446a6495d825219a24acc58d279604224abc4031b71254e6d88df11a5a0fd46ee490d921a458a4a5c0c502e9251e01d81ce8e9702fc3a548058a9a20124a2cd6d076622ea49ec2c903cd17361ea853509be17340e580c5028924d639493c0873b0e7478c890c82df15fc1f9912103c605bc1924911a22224162c1893c91b715342a78c1e916f46ec6c348058a9e37923fcc54f0d66192c8eb887110e621d440187f3100e1614296852b09424e1c9f947b9904a0d5c30f93108d8b0d5c30f93128adb15c445f87f9270112d633e8b0a815702fc05585370b990cfe19f912285eb12bc33087b8834f015415681a70b060b2c34191d509aa236a0d3c05507da2a64165868323aa032c5d88de912be4e8c0d3858c85971a0c02a871f1c3a0b2c065880485970154156868300aa1c7c54c8e1d12b20b2c1f483691c3e329c30f82f51af60d5c82392cb20910bd62d18905187d0b2e70f8d3d081a367c653834b042a187c49a41a790461dbc08a8d7a81971a0c0d3805501960f349d988b7059606a420783eb12b90b2e34181a70d350a2e0b4936b2ada0b2c36e84e127c2251446b41a795321a0c02a83cd019615ac89c917d0e3e0bd40d383e906d2255c9f5828b276604c4056856b036a1bfc36280c7004a028c052890309c215242b684b51aee328c8b68d008d8b05a49b5956d043e0e8c16592730556019448844b5a76604644a3858b1046209c3f788010eb6042403d84b5137a486c11087e6896b251c6338c990d8a1ae44a541a785ea1a0c02a871f0ad6032c8be80ad227222dc1e68a9912a60fac4b0856b227245f4056871f12a64fac145840d0dc2000c9d9856b22fa0f340da86ff096a45ec14f8ca7034e26f225ac8d7096a411c375907092c34ecc2b581b50dfe256ea4880a312030ebc8bd92f511ae16ac48042f58d0601542b5917d0e3e02b445b8a99055a254a065c68327d64ecc2b5805522fa06d41e686ff0196256c9d293c10bc256a417a837307d24bdc419923f245e4f84087869d045a0ce24afc5830a3925766828e1f187e34f49c68dfc92b7015434189598e3e14723e0c35703f21f024abc0550d061c7c2b5917d015a22dc54c89539c3a30fc4468d3c81971a0c34d868300aa15ac8be88b715321c7c15680cb1c3925162578580923700540048144819702b4653891b01962514446877915c1246eb06891b187e209c446875b27ce2b8246dca9911b603dc7eb495183123fda4a7c4a709a9253601d8e729297321c6298c99017652124a2cabb187a2f845e6858d0492209a48dc9470b1524162c68821222a43cc69e428ba77a0a2c46b48b780aa22dc482891b01820ac248dc0550d0624142b5928f116e17cc0ce928c922326f4653490580aa23d62e0851c916f01542e0911109aa0ab447a405580aa387a3c7c3532322506a02acdc31532241402a8bb1076e246a0fec0b72a0105762bc815c80ab24146e18a990f1e07f43418bb11c160154682855922162444998889916210156332915d07ae2ec4705857d036e01541f9825703ce1a8444c8b1126623a8c0f180ed02be058c8a182cc91330d7c3a9d48d1db501566fe89c7076e382c2ac887f116e34f41ff875301c61f0c3e287c9015e02d43d2876f0eb6213c1498e850386041c34980550476048444c47539762382c1db85590ea523ce35c86f8902b0e0417d478f9b8607f454c89051bd223cc40a8bb10f1e2c42479c8f3176124166e18a9903fa1a0c4a58939120a25124a5c1fd0d0621fc344906f0566167434d49459bfa30fcad2950092730fcc31b4917850e3e7a40acbb1120a30fc40a8dfc900b201454c48a185920a0a0fec1fd1c391d2e062802489c71864340874b25b507f60fe86831532138c4029621127237a45d894eb0ede208c45044e383fa1a0c54c8b8927c64f4c67084e32c4236ba271c1fd17122a642718db483fb387c341872907fa2a6448b8dc31a0a25146f441fb83f607f440b49178d0617f448b89478a9e37a248bc683128e245c6e18729129a4de44a58139050e073a4a6c7d5187d252e54c87d5120a58348e296510766359a48bc2b32222245a271c55308062084411876f0fde15c42a981af017246a4aa280d509160dfc3cc84e31b751d8e07c87308de7187c9a293ef0de505761da945a800f05743b18006928f251c70e485990b24b424a4c72907f9251e6e18413162125161da854f0176193c4a3942b0a5a12843fb87cd0f4625124a3c3b5104620b43cd87cd128b25041c1955e92871ae409493f2928302ec3278270927f19f4905493d89aa24ee39490749273154c2a78b96925f20b4478c7cd2b0d237635c81292b35192630d86490d2922fe2b880e3117b19f499d48b185760d0417d47d587e6095c1ea87d50026077c19281632a5a4482009c15f0262004a452c40d2141226630e87308f5f1feca754683858a38821a4c5ab24a90c6e78191f4858b387c44c83490d061ebc1628519055a0c6a162c8dd06921ebc44c82c51c3e146418dcd051ba6206430e864d22810b1644c83490d060c6c47493310f5e0b146bd8d9f127222fc70542c58afa1584a1783c907da06dca4080a9014e)) (q (ReplayFast.packedGroup 6 0x486c7648911135e45742f486a113a126be26a95ea8f13026c7f64171803628d40b38583081a1e240b88973939e26a20b8d26902e212144d747898c5e0264a6a4739946228b44f38a3326ce27fc88887f91455189e5328acd141d176652a8aa3151e289c20c8a88845f1764313401b82ce0ab400d8739045e120483a401b8e72145c39c822f12e6006c07b907508aa12541318f4f01d609fc259903120be1e2412092cb20fd006e39c845502ce08bc4b984950792160c1f6896f20ea006c207495192a2406200dc3ed0afe06dc1e48263298a3ac40f193e52742006c1b994690d0e46cc48e946e8e73160c26b8738934f10bc24349738b06135439cc22f20e91b6e37490ea8d1f0fa448145bd81b6036439c422f82ce0ab4117454384421b6a187c6b9187108be11785170d1d0ba60718bc8845f0c3c34781670b06103420385bd02e203dc2bf8f1927ca089c4e7417189aa0c3420683c905d21c844e792c502e212042b3866508fe11cc90d827504fe45e429f85470656150a0b8c66500e605c411791c3019210bca6e91790a7e25ca174c4d5081a1c84332915d0ace273c114947508fe4f8490d82e904fe24442a394a08b7b0c3c2c184d5061a059c4d380f728821c842b385bc934f25bc2da89a693a30ba436449738a8e12044b949cf890211fca6a49cbaab2008a4e1caa7159e4c94565430f8d1e11540b389c301ee15fc1f6942d24d2078c9f293a1081a26a42799047206e142c286906100060c3c3a849c39386059a4e4c5332451271e2b990f3222a20849c08e1493873ef44b7898e938340dc78e90468d1f059c2c1868f01ee50b4290468f8b06059c26b862f20d610344b78fbd0f1a1a3c4e0861d190927068359047135e08fc75b90288d1f3ef43c69097050e41b434789bb8d1241ba36dc6db066910de21b92d70e3926e62a989b58a9a2eb24cec0df1339263e4da80df131d26d661980e317ed26ce81489b31eca08cc85149b3847a3d72100c201126724cc11c9526926740ac11890388ee71dcc4998f6f047642b24d8d029136208fc11890ae936342e411a90a28b7b0fb42bf81b703c616f40548506935f41ac8238239206d26b62d392a29353411c7a28237206d269e5ea8c0718b926760708d368f1706e43c5498f81c234e2055c259015525cea6a921b258a018413a805d0a21244603083c904ea4bb2482c3bf077a2e3a331c55327a23a1229ac6a72b35059e29a816714f914d648896250a6a47540b38662902b263c83f46639b7e2e444ca8dca8a6b059c488858d1042208c3b787ef1b7e2e446d880d51b710c461888402812f1154240846b08e611fc78d8fbb1f723efc02b85fb0056025a0b3d625133e145cb12890523aa20543318eb11d5e44ec0b3897282f314d4a24417182f205c448646639222059cb1489052c4a47544cf851712e64f94b058663133a16224d0d44d1059267e2c194e0933b20b4a2689e4930f0f741ef8a4a92cb160ca3641678b06059c3728965130e3b841db88150e523abc89d89992c560ffa4ccc3dd181525960b389871dc20edcb158f0717ed059e4c381670aa6100c41687cd10461dbc8818965102a0f3c0db83f304ae522c08c83b70b061ca483a84d523aa0ffc20083dd06765304161899386ba31e24b2c987076e154c0b38403105a1f3478388230ede53ac88d85830e5234b48ea896492a70f7c69c4167836e261c40a858302ce1ca44a991d51bf21634411911b24b2381a4a9c58309aa254c780913a92a737746cc83dd2895059e4c383b7102a0f3c2c189530e5247546fc858d104620b43b787cd22063b6c08c899302ce266416183f106ce58124ccd61b07fd264e58491bb15bd254e4c3858d10461dbca758952930f24144c989110b061ca48ea95bb0806208c88d8bbd24b22eb249dc54d173d21ee2b385ae902b244443d881514ae28145398a750ae224be4978acc899715c424584ca902b244443d88151276283c4c3882313171dbc5668a96930f15c49c08a96927721ec5324815940e2a2c52e8acd0ede1f1491688152b2924be3b78823270121ee43d892f1222160c49d89870aa6100c411876f22362b344c591552c4236f24c3c911125e2e4249dcdb3132e2e1243dc92f1aa903562a981af0ae246a405c848b2a8a0dfc43d80d4925f24ec4888987133226742a98ee1125e265c614499d8aa63b841db8bfb0806208c3b78bfd1d0a145c55c499993320ecc1a9899d133e4fd4598499f8ae21f0c3e59115100e4e04a728b28933b2c9c5cf857307c215341d8499996da2c84b28854d16dd261e49d85830a2e261a4cbcc811599265620a9324930f4f944c3499392222e9a497c92f080526462a9854d170d263e22b9068931b1ad46ba493b8b06135c49d40fb84ae03ea4c5c1151f8e04b46d64985813626147f8498987be56524c3c3710caa53d2486c90d018600924c2cec3141227d40928a5e9307140c9b1828c93030f84aca497fa35e17747a8497d87aa072a32dc65b25b2235a32ac97f0caa25f24bfc65506be0d4c573497d95de0d646a4497ba41a354c3598d4e92f30d3463745438a2214842a194a092ef15c45474975a23629f45529259152d198eb0585891046446c331959914f9198e5108a1924b2289219cc2c306711976331865d05212436486802492e729f44fd8aa5152e268c53849718aa2) (q (ReplayFast.packedGroup 6 0x2c6c4648add13f6533c58540bd817a02ec05c8aa8817b278c05e89e891932c0c58c88c913d6170455e49eb98be2c6a464c2ad1636192c2ad89eb260a02b457288c913f527ae55b886713d610644f94c5f93f6219c55b48638c321874222486190c22c5c57d8b0316322c6c1dc938f10ee1f348dd8ae510920f8455e801113f6218c56e4c538e96443a430cb03156e2c6458d886713f5205e36a8860887f10fc2208816987b027c4af4c2b87ca1b5481a4c218eda202c8a2441f87be107a608c36525551ffe04f80cb0ffd2fce040951a942f055c0aa8a1697df428c11d90b897cb09745ac4be1876a0ecc66649a1934216225e4c74129712e6e900940d02892e5e3c5814491c31b544704b898daa31e2584c12719411ffe54c82cb034e1ffa27ec1570daa13f2580cb01104d18261dd835503f2182413680ad07122c225b6cd6d1f4e37e2543d3eb24024eca525c6e103eb07d46c84a318daa302a4eac15702aa302a404c56f1011210e040896688570edc2a9857307c216241d8842b1ea91b9e3fd8402813f027c581809f1512006c6f8858d104e33b41248c8c8d0f1b9c2c6409f813e210c34389d502de28c44fd93d5299e2adc9f58b1a9463210c58549d580362b72421c413013e153c42189d50fca28c452580bb1b92193c4ab88230fde4fa46dc4a4b8fca29f2518c7e5003633924eac01b0b06034c4ea8a3101763632518c01b14622d742c688230ede1a5c67f49d58036292a421c5830e4251b23c2c34d07760aec09492b68e6b15c46dc467f87722a1a04fc67f013e2af233fc573013e153c00d858b10462c644fd8add0fde193c05d9373161517de5f28651188d0546374871120e1027e2c6801b0a9e208c3f7809f16da2fa462480bb0c9e4dcc619409f96da006c04f8686820320943a08827109e4d1430f83610c7e1e1204fc54f051e027c413875b10461fbc08080bb2866193c9b98c968203209c3ad8cf701c200c462c409f8ae6209c3ad88230fde20848c991150a9e38144ea8d0d091651c4070933b099602ec1c181d5020217dc250809f02a2053403f867f10861cd25b6c827109e006c5518a490c9e4d1451a4b5987de47a2593c9fd017a284a584d519039d1e163c288d6960f0ed468746cb86ee414c2dfc5bf06aa1b2a580c84f268907be33e81ee95d356344114ae7a7661bfc1e581b507d213c43c594a295c307e45684adf8ca238a255dc57119ed27660a9834d1c79237620c8b0a8d0f237469688dd15121a1c46e89d90aa22aec5708ddd184e0f9c9e74abb8aa62e7220ac4150bd5276634388dd13b2309c56f8abb15c31f946f94adf91ba006c6ee8ced1bca15c44984abb9512006c6ee8ced06622e72387c24d0e1d276646e83e713b2377246ec8dd15762b7c57080bb130e350c327858d10461fbc9f48d36930f153c4c34ae195be2aec46e8ae114a52b7e55d801b11ba32ec65e864b0b1a208c88d91d70d6632e255dc68711ba2b7c57380bb0a9e301c9e680d701c625bc55d4ae795be006c6878ae7079634343fc8cfe95cf1634411876f2236545c5ac864b23ae1acc5a94adf95be2a94570c41526ed2b7e00d8a48959f02ecae14acb98964ddc5f44abba75630c255cc47f243529fe325864f17cd297e325864f19b1295e5d391c9166129361ac8e8c9497283c6418a489463291450780bd149123762c184d511ba03dc0eb8fbc91bb160c34384d500361f94069868911ba28c46a248dd949641bc7ca88dd01763432525ca0f14923bdc5514a319a722d9c7798cbe91bb19f45d38ef719ed1ef60938d3a8857062c21541d7931e075a21bc049086d0bde1af88dc85cf0bdc17345ff8e0a1ef22e1c5ff0b8513c61f484f08c670fc43194905876624124ccc3e113310b1638282c4834f006c0d34a2b80ca21424f2c3e11dd916ee0c385ba889b0f642264329836a0ca24efc3df07c22fda4eec3df14a9276e2a895fe93b334b407493f893af154c1db83b08d0f275c343896a93af1a1c69249858ae230ca343c68708262612343d5e313ae1a1c9e1858b104244548e48db893af1a1c60a4985930a2bec3438abd2b3203a458549d18f9a25924e7cd2d10c632fa4d7c3050c7e50fa4c3c81f26ee1944296930e930b153c2a68b0092e70d7cb16496b88262b924b2c3df2abd251e33e89468d0f4f9434349478c9e1a42488c3b523b11ce6686864b1a1d1a1e00d868714fa261c39c8571150647142c583b5105a51344f44739882627ca343c01b0d0e25ac672959f1b611a1e343854f08262c0a343d61b0d0e15c420191c5105a0ed43e68add21fa336a343c4131615084610880470086073a2ecc039128d059e81392092085006e0b382ad0035075e52a8a2701d22a3a0e0d115122229520b8c1c12081006e00d816702e250b451a851701ee160c31784d71f7a41ac3118a7e82e305c400d8167079217640eb873912ca44444c286870d430fa47494687954608a430f860720fd17660b891d512c9075e2ec83c90e722594888898503ae1a1c4b989cf050209fc23d84be8d0f1a1c83a41d7a062247424281d68d0f3abc24084050d0e24722ecc5830a4105c600d8171146a160c39092c502ce1764350926924fa25bc9f5960b2c52162452a8821222a244654791c9144d1a8635085208bb3160c390801b02ce492c91b896f0bb645742ec46a1881a) (ReplayFast.packedGroup 6 0x2e4461e8dcb1b9215442c68415104633944008775034e04642758dbe8067198c1e38583156e2c6c4b5803313d3003c04f496b961e15444b58497160525ae58786b3222215a456e94372c2e04649ce485387da0d94ad993d68f2b282c50685eb1401198e3318c3c801f15a4947800f0399198e12384b5a2220ac2123cbbb141e1634413875b0f2a213c5a4808106c2456c30f824700610dee2b88ad11632187c25a8693266e214a198c6d51b510a564b582950aa62a8c33e8403104e213c551915b14690a562a98403104e213c14a8b19096a456c56842958aa6100c41087a50b06278407183310ae2343467f867d0cc60dec1bc829493c3006c28e496b92d630f24e7cb0b12eb4d9c6fc496b951e2c2c4b58e0712ea251c67b4975834e45743538df9024e590a4b5c5f91bf1251e64093de916f0d1c45b49358dc2000c68d86d51a7921ae68286d519b521762a691c4903715c45d347bd8ade217212cce070cfa38a20f0c25922c5016602c8d1300b2295402c881b03c21ef49da83f70b061ca48ea89350b191ef60f083f70b061ef44358c3c8f7b069c5b3941710461dbc88187bd15c924d6411876f16ce53ac69641e192d64ed465f81e116cd206e02c881b034e15bc6a3891987720df469d481b997e07845b3896b255e273c6a341e18aa6251a02cc1e114ca078440d83f70b0624645bb8059034e4ecc49a81190d4e590c6ba4919876e246478381a70f96201ca0b48b78daa45d240dc1e1103620b43e688b6903707841ef881b0aa2361a40dc4031ad6206c6b249738a9a2a5a48bd629118e47141da8a0083c3016448b81e090d715ac435491787ee160ca7b48cf8ace21ae332878087371a9c46741e183c22a941dc83f707be0ffc4ba87c483c3245c4b991390a6644c41e8939702720fdc2c194c507361c9402c81a70036031405f827f0dc2058c182800303c2403cad3886b134313dc834497387be25cc0d3856f13b615bc1ef88c7177925ce1ef8b5b07fe1f143e5876f100e25cc2a88091103633bca228b9e92e7254cadd840292a733d49ef8ba4922f245c0d3856f07be276c2b78b1b12a6385a48bc3df122e15448dd87cb100e100c40d8df8922f0f7c48b89731635254e2a689a0928f442c9ea89529243201c74b49198aa60edc8868f070f96201c2018cc2922f0ee4583490782321dd2463c553118d099615d83bb0f8a09943d694fc8f6f3be43db956084cb1bec3e187c50f76446c13248f3a66a1af4096916e82c30584a06423b8abe58ca0c2c393022d00360068009030908de11d82370472090c7b04237a16208dc7bf423ba17e3da411d90a691bb01d40be489b821a479a38ed47d0e39203e26c880f2a211ec63d888f290c3536c1ae89e8908f049c2ac953290830e4c54247fd87ba2482301c3650586575431492370c0600623fbd52f1a811ea61a593528f470f743fe478187a6468239bc6e111363692003c121000d076e074867d03b61e0490543198cb2088418c471b86be3902388c65f10f50e3e1da838e84230f642b5937f04211bf6a88871b03b51bce9f092388da3122c27146ab8f5a1f14488469987e2346209dc36702751a2e38895508d034f848e0413b858631ca099c1330276009233cc56b22724de497893c08ceb19e433a86aa8cd7136448c46618786513a328c51309a519262b1871f0b3d190e1e283c3155113ae26c84ea8c73081401246358916156c37d86510176519496a87f707161e8c34544e38aea4eea1cad3170e0d0e3e9be9403122102ce0598ad085d70e5412e949084a33f3cb2640bd8f864454a728b0a81132c5c43080bd011108b63448fc0817b2c6405e82ad045902f605e8b18845b1c7c48b40bd8dfe158c1e6871f272218941d685e10cd618d431c822d01a602f44f88ad5155a02dc31489e1159102f637f8563079a1c7c9c88625075a178433586350c7202f4116d305122e06d41f5840f28b2523c11682aa811321840448b1915f62c0c56e825105d6105c55589650f92213c4a38aae85d709443279173015a1ea4572425195f60bac5818939051e2b7455e89fb0c9e0ed478883e101761f143e495010f361fbc3ad884f1282127c08281090d2a4d14348825101b6138a175cb0315ba105c55b40bd817a0baa059c08515fd022658c8b030112218457d8ac707ae2b944fd88dd157a13b457a910f068e02b43ae80d722e2252c48380ca81132c64581886101122bec0da80110ac60a3c1eb82630dfe231455e89fb15a2278ca6d861f03620f843e187c50f921f1c88a884f0e8253949a286930c921bcc32185f50d02210442388310dfa1b4434c8af522762bb41d9838f0e6e0364059875c8113218404489f307ae158c37f82570b3a2b14330923715e206dc75189eb01ae12144d48aa695e32bec55b8abd13f60f84a254ac595a2187c8354aa793ce2a9c0df8ac48e3b4b7c146466187ae19842ed871c958f2b9457d8ab729fe27ea4f9c62f15fe1874269906a93d70ddc5ac83748113218434d8088927b095c1f7893c922f1a2484385d7896a2b92044c86107ae158c8c4826313d6115483a84b120be0a0448b90310bae11ac240847f20d23d3c83f8241011202e455349eb8ac60f5c8c48281206218bc04c907f1e9e090430e8ac693d3187c72f49e386ba2b42475caf1068e2bda464c55d11d5218658b8b0310c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160c29082cf0ff215fc1f981e3034e05bc1e389e9059e1fe4266896f08aa03b406b849502ea142c2868027085e000c0a88485034e163482b8f4520c2208c02b85fb0ede11143c087df0fa6109c96885c50ba640a491b907105e626a20a8c4872ad212fc0a8906a90f721ec32f8290899b1334339c96f02dd13360b781a70b060b3c3fc84d7078e27a4235847f0b1a20848c986d70ae2035c2b386ff0afe0fcc0db81e30a0e1434244848f094e13342d78673054218523c0d5cb16921cac4f38ec7157d1cae5848b4903860f0462c416f859e1fe402a8583013e05bc013849507e61e04395857f03c6160cadb80030a1641a42fd9075122b135c23f847308aa120483f905f1e9e3ae491893fe8f0315fc16787f907e6160c04f81e3036e1bfc2b387810b061ca4283894f20e9228ead392390045223e3da8159222a2084b0f852518551a861e386a090a730dc2f58bde907309245ea48318a9a2c3a40fcb2327a628623fcc1ef0eeb13cc4af41ef834e008402c81ef187e1dd42a98c0715311dd60658baf16aa4e345d0474d9a1e1d345ae47638c964d123a6c59519fd1b3e50686cf14110c461888a8e8d9f24c450041ef8d9e07ba36bc8230ede2c2c6fc8ba7083a33da367c059004215cc12385270a9a38546fc867d1a41091e1f382468d5b4ed4612888f06fa307a306d4cb27a61acc30645a594262884b0589308adb10545964497944a2f9c4a38b2e87c730bc20a8bdc83df016401083e300362fa424b81ef082a30ba0f7c3c30ae207bc1be8c36892f311c5128c31141630e21f1c7051866312461d81d707c512361f38573122d106e51e893114e90b0607480df151907666db8db3126233720e2c5530a9a2ca2095c5510a9a30e2090c1b31749039e2a8854d1bed03969c08df8805b0ed475a4007876e154c1f08573270200b4acc83b11eaa208c07380e5068e1dbc00381c480b30014689403589b20484356843f0e76563c36b85a4805b154c1f085731042208c88a876f2202076488195e50256048401a40058042106c016805917ee12340d385512c3e208488a87b51046006c1b583c70582125c00242c1a2364c9499e82c31a2d00162a8961f104620042b983c70e0a2d8c2b682c109d60de416181191eaa55640024497878e4abc24b8da71a2e1fe468a4497a27214e409c81b506d60f1c1f482c304fa4aaa246c021083600b45fb8573091a32e451b837d06f24f3c65b448d8ae60f0c1be8a4f103e34ac957848d16c50166010802d17ee01642b9891880b3008420d802d17ee15cc2a885891046446c02c8b61264a347a02cc1390e0a016468f8775034e125c68e439b834e0aca016c41b00421b3c5fb802d1a8d0b063b18b64805b4ed42b981b116ce154c2c488211046209c88a876f1002213c16081a70f6a34ec6a28d1b14aa136462e93450c7e00b41bc8387038a070c8d48799015a046469684891c56159c1cd84c2805b075c0ec4007838600b400346cf80421d344188d2314a60f843674831883634949da8ee12bee0d7459a476396c622bc5af474d97d657dc1ae8bbe8837008420d46cfa79e34da20dcc3d17ee160c20d89e10581168e4518d26858315cc160441ba2222b942c6882714aa32fc6a2824918b9091e0eb93f880b32fac2b980588367154420d40599a3e348c65a837c8043016401081b31a2634941f6942d06d6168c49a41b38042344c0d98021187a2b9412391110b1a069c4118801078e2d9c2a986cf05860d9499e8d3b1a8e178c57946cf9042202c2b78d3b13e2346a123ca550d9e091c2c688230ede2d9c9ef8cbe8d9f295400d86cf128e32fa367c3c7001e2d9a2b6c37d16c512369ea8d2e85832d9c52a93d3197d091e2148853126906ce01080591a490086010856d14c9022e2a9856f0b16209c427956b0eb620848c9880701c619f445e9487048e456c3498691099a3a7c05780b501f2022c3b185c70a5e12343a688391062195c35486cf058206ca2b6c2b1004215b40d38b771b0a31b42a9861f2c3e209c42786930cfa35b22b6c2b1004244446b68d851ac615b46ba40ab922a02ac0b1928c950b02e405b8cc09417038c1f1495396ea2d2cb298b7292a34f546b6481d903a4a3c900891b1a7d218e4a8818f031a3f8a3a8cf391ede062c7964587992a4c946474033ab76161c411876f006626544a943e38cfa15c49c08821104e1e948c9884f117a133c4e6829322b61a4c26680630c361874431848d0ea21f7c1f18839127e195a22fcba3173e2d445d28b7b167e1acc22f85ea93e72e146db93671b6527c626c84fc93d70f0c20a9329175125ae4b58adb128e2ad24b5c96b132a2b5ca218b0c92d72aa420a8ab290d7038c266437b940229049b38a46842b2a84505941d152500ce5cf93d319dd00860198059042a0dec010459b8daa29c21bdc3ed274650b4165836b0b461b84a0b8003104e213c36a8d9918f2166c6d342958ade4f4c43540218b061ca46e48db90d12008210ac29507da50b49d182cb06f60daca1683ed0b4616845a486e117020d2c10a8e6286f70fb489c8533298d0a565c893b5255e29f46e58db11b7e4eac24b8ce500361a0a019c29500b200ca123c0e31d36100a019c033161e2c2c2a6837a806725ac01982470b061f9428e496b8066160c61e85671b921e0431f89cd0cc719f46dc40338066) (ReplayFast.packedGroup 6 0x1b3cb14876f02de446c0d886fb078a4cf4a0382b90586076413387bf07ca106a0ecd3251481025e01e8033012d06ce09e85731431039e01e8be88067048410a8047036600cc1d8831d03b2363c63e834b01cd0c76023813900f60c720ecc1b30ae615442c488232236208488a8047042a00cc1d881210b2a07621d8c13907a20b0c1b38b14806704840d9857300660ec41f5804706d60f1c2c1952887c704cc58a43b1971e4f4c6714033836615ccadd85891046446c09083b107c60c24add85730b12208488a95710066117a1f1c04706d60f1c2b995bb0b12208c88d83e327a6585c35384a3058638ac17f80610265128e3598b7c87c715cc3a643b187624f4cb0b86b3170d0ec666f9325169d06ce090821500f600f41d884a3036615c41f144a3808e04e418e8c128367011c09c803d03660c76b2c80ad12b106ce607893117ad04862c38121008e152c0d984a3242e0d7418e4587808e048409c83d107ee085401e95f706762f141618b1482432d6c0909629242e00f4508835d08021f2cb059336824304841d8c03d1662312c3068be882430f8477093cf02410d0e5678b2517b50856023821506d60d0c53e8047042a0dac2e993b50686161c2b995cf17210d0e2c380470ba64ed410a836706d60cec1f08573122e15cc1f089d7279e24ec4eb8589076220b41da87cd0b6a0d0c5a64587808e174c9da821506d60cec01e85d10b0e10049e14587807a011c9da81c50b0e1f122e9c5d3008e08541b3836b0676039a2e9c047042a0dac19d803d0ba64e5c95780ad2bee304c5eb89871819174e023821506d600f419d85d12bee4f0a2e2c56f0ba217144c88589104244543da8b788b8b15bc1f085c50802275c3e5892116f917460e28589105a1f34200881f17ad1716a8487b48b5f03849fc40e781ce15cc2c488211046445488d84a303b204f42cad3cf2ae20de46c593291b1d128e2b984a28a3705644f240e7aba625c43a780e6863b0ed462b413385860aa411e8132852b463ca534215807a011c18e851b07a64ed42ca8583042a0fac20782950a2e18bc26b95de842b160c39482150a2e267a2cad613146a31649e98b488a37160c67982b688371654535431d807a011c1f782c305520c7437f83d3047a04ccabf92ef039e06b40a5816b056e180c207868b0596583420d80190d9a1634410880b271253545168b4127a6314220dc3d30dfe0b0c11082a3053e0a64a8386de863b0fbc2c182b7078e54a2130c573130908f60dd8be4827b106c53d405796720d1c59d403d8b5e0fcc1678047007a4ed49579397027244e429982172242052c8fe921f008604f49ec880900aa56742c187251e9e3fc482f903127b2160ca73851b0b12414c22a8821047a0c74130880b00ae266a01ec3f3008e17141618165033e0d9c154920504424f6489893dd0a7a03b409981ad022e077c01e9239060517162d783f3008e4f6410ac21500a916de2a68e9709b2498a2dacc4f189a108459945af808e0dac3b2804707e64e8c2c185af276a1c822d7c047285a0fcc9d182958596085637080030daa2e0414a8a7082a3000c80384f720c1011e61e8047079e0b3c3fc825702a2160c2d78721055a16d40d3801b0dca08547578b588b6b160c16787f902a2011c61e85af0e420ab41e78257034e15bc3728eaf16b23054625899913b516be15688ce8b53305459888991875169641185878ede2cc451393c517d114161f28af4899b15c45ee4047808e30f2235c5532c8910be8e6936486330f04b2a42a78b4e16a43884223a3c652ba10ac17f1dd6085204bc5a51449011e15b895f008e12542798583133e41d4235847f08e61204834907f20be3d3c2f8802b1229011e16787f902a2160c390840d0ace011c06b82a1054e3f3c32c8835099a26f4b0980970b1a208441191150ede10bc3c0954d2799011e2c187210ace103416787f902a2011c0da8dff22fe4ecc2db80ad0232088c04b831884470fac1e382a30532088c2c34319863201ec2c6895910422094b0591150ed610bcaad89fa885f279c51491cb14210c662c1858d0b6a208441391150eb62f5418c8cc915a10c6663890451451011e2c187210ace103416787f9092a054404b8047085e0c64151927d0cb2133490d94250c0e16ba266ca5b041a169c2d7431987d60f1c2da8135028255fc1d182ab23b645ac1068200812f159c1618925012e0a8c18c409785860fac197850d0031011e00484f30b0648742c686d7085e171415192512482184430385050006135c24080972436011c2e884cd13f517461b085ec885f10bc56845c58b6a00f44e08bc3040116d64d4957329a9161ea45865910f514864b6862e899b038455e442f8b1a1fec2da842e888b192c9b944278ba2208a1bdca2b233d0bce431875085cb01cc920421589e61b848fc800283870f042a981c282a31dd40a8416fa44e585452341518b06054404f851c82a3257c0d3816f02a219cc06b83c713d21634411876f22360bcc10a884305c9085610a879506f617ac20e8a9485e725ac22242e58b1a208c88d876f13860bcc1728427099a4f7ca0e8c56899b2d1c4f58b32888b27e44fa8643265110be3958b48884f327c64e880d18a10bce5198a2d0bf227fa172c587167d05460b783c7059e1fe437f856712de054438c83c707e606dc172840e82a3)) (q (ReplayFast.packedGroup 6 0x3a60748bbc818306940c280210182385c1048df8834b069406081b31bf2061469d80e322e602b49e641d99bf234ec6df83f51c2906960608a96830b03040d9815f000e061454b8e1719fe37e4a678de4830b07640afd1f1030a057c45a8162830b0fcc0ef81e30262004c29e8184818306cc06081a504ce50b49ed88971b6229f46728d250be64eac6e54267818206cc065856f04ce0084153854d0762161400e8821154a37cc7039193070b22fc71442a78366030406593b30232099c1be802084cf15bc2a680070b0a2084411879b03b2099c00e8aa51a1e37cc70383bb0176122c65981f904d60e2c1c684e284cf001c6668d6d1ac61f646c341d987e606dc37f93b30ad6110c1ec949104ba24020d2c0c10366001c5f081a501964f6c9ec889727ca035c2f983db004207641ff87c50f92446c3ad8105266a343c05d8df283b30a9c55241a587ee03042a681b3000e160c2b784d903b2069413386310e4a1ae484542678a9a15bc2c2882310024ecc08c8e7083b315bc2a6802103b2099a153ca551eb629c2133c56f0a9a0e120ecc5f327ba586c1e941a5800e29946668d6d1ac6099c31a84431b0d03062a681b3000e15a40d280c109e650b49ec93e5054e1cd467283911b221ae41dd81cb05760d042c2811915d103060d281b30ad2153400380cb10120304010845f07c64a3c08c81d888bf001c06080212766108608c841b8a9a0766b208e70834b06cc2b4854d000e160c1fb81d927b2225c9f2839107b600840e581cd023202b40d286310e4a0f4c84585710d7a381a0d2c3d30ae22aec69c81a51b3107660d9854d019620240ec802106fa04649d9838587620f7c1e9437d8d72590a0ecc1b310120fdc8f8854d000e160c1c281d90c621c94133837d0d7a422a060c0c1070a35541f1c01d1b950f4e0038be123890ec600e8d4686fb001c5f095c51b51099e0038be12b8a35320ecd13102ca20420d2c24d07660cf43558911034a1f14353879b2a06235a095c6b9025506ce0ec81b304ce0c0667f93d51bf1099e0d98a9683b32eb40d9c1b304ce001c0ec876f10463a5c15391690a9a0df402a8e2105960c041e692fe86fb50b44ab4301800e07643b788231d2e22c46cf42a79aaa50b46bd426783660edc2a6800703b2099c3b78823054e100c3c78cf6854f25dc9c04267800e29944a88ccc83b32b34532941b199906ce158800716ee153444b88090b1220943a08bbb02f71ae449b8b48827b1b545c0412b86825582074c341102d00f61e1817a805b00b49c040338c9e2c042c2402dac5e1a52003c2cf000e008402381ef0ade00cc0d9802d007a4abc09585891046446c56586ac807b2ca458f8931165d00b607481b3059e001c0f7856f000a04f401e95d3005a25c209ec2cf008e001c00281ef01d2099c1b382c3036600cc2b78589180e20b4367813d0f9a4cb44b286a7228e291a074c047036603a42a595ba81d30b3c023836b000e00141f381b3006607bc2b793f9180e3d5407486cf02b204e40ec83b114d1099e2b782670a9a0a9c4478a6b005a362a153c88f19a9099e1f3856f1eaa1624603826702b220b44e88a668367001c0198047276a26d416781ef000a15bc01085891042445452b4033837a0b3c00381ef0ade008415381b300660f049e98a2106fa2892019c2cf000e008401941b3854e154c167800703de15bc002804707ce0c04161836703660f4ca0b8f55104620b40a5876f0f9a57f44b28119027a0f1c4e543d38ef6517a0d9c553037a06cc603882314824ee4523430187ce154c18094171eaa208c0ac911b14de4c9453542a78aa606f4167800703de00841e981bd059e001c00282a70602123453e43018aa6301a153c3e3054e0b3c003800507ce011c1b3855303de13ccb0f8f551046052c3b78d27004657f4308811924720c021f1c2cf000e00142a98c0714910a9e2a981bd059e001c0f78021000a0a9c1e9c5a5282d0a9e2a9856f07ce099c44793d327f203a4534426787ce301c7aa81591475085603092aa83b3571c0d641c59b220f940e1c1591ea905be524965119ed048639c8cec81cf4ed4023403d8aa2153467e403397be2c7c5f383c5099a0df2003c04700664ed40738215006600f40038a272c52283c02386ff07a604842b98589104a1d0452488230ede0daca1881c3023229c451a8a8915460a9cb1b92f929b1001e0739629008e085401986ff07a6048401e828f030e07142b98589105a1f340b784f303b2001c7888a04800f13cc2b98589105a1f341478047030e001c2108a7c800f299c5358889000d076651e8a011482220c003416fac5215cc2c4882d0f9a208488a8a9902de1ed47888a66838b039c01e8a2681cf011c01993b501ce15cc0e2804700660f4c2c688270eb6208488a82150dfe048403d81d92ae24f4c5d341d98ae64f4c13341c581ce011c01983d30b1a209c3ad8821222a085437f8121038a55c467b41c580f60762073c03d038a039c18ec58d10461dbc9e28b3084cf490c5bd41d9a486334a0b7c0550b8a05bc0d9d4171d2e2d4a0b7c573104220b488a87cd0f6a16d41ae8b7882430b0c1b383e2812f100c5ee40338242085401e8033012e06cc0238139255e5964a2c866d007228fc04a848120d9025e0199629024200f402381b3078e0dac04b85730b12208c4168aa50ae6) (ReplayFast.packedGroup 6 0x39d218ecacd1bc90b4e1ef84a284fb0ab400e413386ce04ca12dc57110d507ee1de88f283df4b8438e41e1878e180a0d2c55709d506162ac8af282cf0f2c4f4412380c209f2084c3e107a5003e1e5800e81f706e449e40e5836e03ea06cc0591a21031e0c3804681870b3c0f7409781860782002c2cf000901460c38c3c809f15bc35f40338e02096a016c473087100ae03991c2803b007467f801d1a1a00b4015801d0d7215cc9c087b918b100b600e81a480570cf400ec01d0182001c2c1802d0c62013c2b980c70056384c35a81fa8057001c00e802d0182025c015804f0ae6031cb2983cb2a7a327c0198050818f35ccb298d70809f2ff461b8c3926822f2a016c097003a00ac0038211005a328402780518f8240c2016c01d0b0d00ae060801d005a01442b9802a80a3007454b402d805a2882027cd7503f23282019cd7303f2327a016cb2927aa30a2015d3d31759007607285731262007428b8007012e013c06380e5005a1a0c74b88270eb60b4c00e81850cda3a5c41091150f6a15cc04b83cb0a9a001ca9e802b06d200ca015ce97104e1d6c41188010a9a025c0c38167005602eca588357191500ae22a8109020a01ec015805101b20c7449481230e610b4e2b9849f22fe02b48228d6a805b007428b8007009e1e1c5508a630c6203942b98097018e007434182d714de0da4169866d147e43149c0802d21ce0df441086ed0902046440594ed22890b4e3418185879615a40e5811906f905ee16982d12c850396027801d0a9a030400380e507860f6c43a880702f60fd428b868282f715342a540e5809e001c3188097018e03046238c030d72300c1e5953d17a60394452851a818f013c063857302f610544cb804f018e15cc0c24415800e4f4c4a9417b809e001c063857302f6265c367417b9262298a063c04f0182001c063817b0776109c2b68b2e82f7300c60094431641031e51289fd142a04b4334404f800e030400e804f018e05ec9d9811906fa145c065431d83f240a4818840d157105ee8b980ad180a1634413875b208a35b2063c04f0182001c063817b132e2eea0bdc0070182013c063854d063a15cc9e9858b104a1d040bd431d809e030418e40c7818e15cc9e98b76818f15343438b20809f2a8c00385b514ca4ecc08c86b90a1228d200ec0c1000e007402786310b06031c2b985a50d8e07ee390908a818f306c20a8c18809f030400e85b7092e001c1089173015a4ecc08c8c1d0ae64e0441187ad009e1ae49cc8c84809f25643178c6100f606a490d401d8b6e125c003804f0c6200742b98583018e1ae46d040c78a9a1614411911b2a9e025c1e580072a7a18bc2a68585104e1d6c6c18c6b0c3a00b445993c8803b001c0278097092e030406386b903f6046494796590ad202b400e852d18964dec613401d8a9a161400e882309ba30920fdc6691895031e2a68c0307864ca443a88070a95013e2db8497000e0844271854d0ae61614413875b276604648b980ad026217142a685730b0a208c4008e6d09b6048c35c80ad104e1d6c9e488250e82213c3178cb1093624b430e80c7005a4f3434986f12056013c32280d90bea07ea2e2d3c9208a318a271c4970182001c60293b30232138c5ea45b79502030400385c50b6e17442b9801d154917462a68a630f0e585c43a8807080629722e2c497000e29949d9811909c628d22dbca15144a082450f44978b6e001c0608497132e2e4a2dbc5b50a9a0304003831d0ae616dc2a68585104a1d043438bbb0d72187437c8357169116de3438b76863b153418e45b58182001c2a6960b0b12208c3b786268b4b355cb298d58892f2da452c866f17f1109e2a6812d22d2109c24b45958c0e1f9a2c3c0071ae9152e2018bfa8067369c6ca803318ed109e2b984270b11127e6c1854b1ac1126e4028587093e385424d8dd8893f161441187ef0c9e00cc24f8ca1084a32122c3cde51b9a138c64645819c2e0b5c6d4454b8a9e445c0198c6a8a7b54446a6451b86ae07e430f909b260e430226ec4252aad048e35c84dd02464fca271c6b906ae188c3d8939885af1ae41a087b682cf3a5c411880109b2001c2db84e905aa0b5c0b344cd838a370a24dc54f084a133441185850a5a14ac24d44cd8fde200475f438b87c20e2a22fc7f108bd128e2b788ba891b0f7c5fa445f87ba589a1f1c4e10b010a9e6c382a71b510e363268df282df30147388c3a81cb300c0fc8bd2812f025c67280971b92030404b93c301ca163404b8dc9012e05bc2c1872926f218fc413884f268a31fa072d6531b95025e07283e30182117c04b8573071a1f0c88a94e5270233ba1c6c5731302001c1c6409797be153404b43e388be03940608821105a1f345f4911507c2539407280072b2a330a072c3e308be3c443e191150ae61f2c40394e501c9117e1f1800708be2a5c2b9938088bf20b43e683e12b2a29921fac9b71d2d0f8e06080070b1a20b44788c0487b7001c2f5870b10a61af460043d387ce34921d8c14703590e369c08cc4871715cc45d416f82de099e5c88a7d1b724f54672416f8182099c2a9838b02de2fa21c5c2671dc2099c060838b27aa30ca1c5c0c1144d099e5ae8267141e3c443e1911529ca2e9a19ec0c117d10a9e19e851a84cf030459841df93be56520d9c6850b1506960038ccc830b2d745dd96531779))) (q (q (ReplayFast.packedGroup 6 0x1400e87d50182444461340c1806a152c2b78005003a1f542a7858b1046446c13e8c150182312c7778c48818300d4002801d0faa152c2a7856f0b1609f460a882d0f9a039c2008c05069e2f5201ac2690042201401a83e10a9615bc06080dd038636a46cb867f1b4d0376060803507c2001400e83d5036a037408a813922760d9c10a41159b0a358c4248d8681bb0f841e9854a818300d4b2883e10a9615bc9da8944806b00d40d8854b003a00142d780e108060e1c3a388210182122c1568db08183464c2b7879909ea1e4a01ac01d000a0ab46dc402193f600d4002801d00420ab4002801d0faa095c1ea854b036a29945528a7d018204e48a383a700c2526a010c005003a0ab40104035806a13ac1ec86ff036a001400e854b04ae1f54060c00514ca289c5ac888f14e100d6010897713f608f42a54021800a27ec54b8a7d003a15341d987d50716289a002c0dd018200d4002802116ce34e42a9811481bb030406e800500a2008416781870279037601a8d2508260306060854b006a2b92060c0c1006a00140108d3b0a9a0fd474b84d9067a351a060c035000a008469d866b16cd02c6a168166806b001401080b10182257401a80dd0eee069c1808bac81bb001401080c10162014406e8005004203041df80b112ba15446df816f1bf100d606080b1006a0014010895d02922eb208ac6e727d900d60028021018202c4028803501bb003c08a40c18182001401080b101ba0b3c0c38051027a1634410882323261dbc0a793ed0a5e2eec5d3867d04b5053e0a789b90ede20049f68e6d175904f61f68569079620748bf40dd81ba02c40028021027a0e6a0a7c129024a2eb209ec8cd027a2e4206ec0c10162001401080dd027a372a06ec0b1000a00840ec839b0252014426c96430bc603742a68dbf027b0d44afb40ddac3e208c4138825105a1e6c400884f0ed61f3420f8dbf1b923394094964309d209341dd86a70d5e037446b863f049e09b4348817b0cee19ec0c9814f0659030605880c1000a0084507962927da1dbc4118403151d030601a80b100a200140108aa5151e2a8c344867d07fa0d64206904c806b0014010897714fa2a5c1ef8034816302c409e80c1156e00140109169161d02c60028021027a02c400e413d818204f40d98ab7000a00844cb8b0e836700740d3856f000a00840d98bbd125e385a0d9c005003a26e40d3856f004245743538589104a1d040d98e57194224dc70a41b3969224dc5dd413d8182001401095cd028e00740d382d30279051eae6809f156e2c0c4fd87bd036504f604f80c1000a008409e8b0f156e1ef4497413d9372001401082cf003a069c2b7824705b204f40b283690d324f7416480d728823c140a394d6827b001400e81a7004215bc4dc809f0dc216240018823027a1dbc1de91a906390b662b78273972236fcae8812d08d5091e0028021152e265c50740c1800a0084060824704d22c3c1fa9335162221dc0b387cd15f625948888adc848f03040028021013e04563bb80ca81830014010811501820ecc1348b0b161e15340b7c57107be4712060c021059e44440608b1b15f6528c543954b25190456402809f019615bc2c58821232604545528df3070a381a08ac09f01964ecc08c856f000a00842c1868909aa41bc20d8e150cfa37e2061cabd180a257461d408b96364eb457640598b5e2c2a01ac3b310b9001602c8c49000a069c00e80c3022a1254123805917ee30ec6028be9157a163441287410ed6209c427882310021eb409483bb0d72250c230878506b255aca8a82df09b6216437a4005822a091c02c816f000a001c1e780470ade244c61d8e971042208c416880b0ede446c3e6808b189646ec60a92af06d62cc499e9639244e54aca0382c30d7602d40578641181600d4619408b9226001c13180c701ce2cc40458c3282df045402c856f1876301474b84d9104624bc4008b3104d2250c55e4115822a152c3ff4115813e5834123805911b6162c410882323261dbc4008115000a309c45f8c32822b301408a8c27106e312a08ac8db184e0454598955302dd091e02c8a2683bf160c4a4405984e6077c1238d451a76255402c82d9034e007465f8ae500a634e216cc0590ae615342c588230ede2b345b3911100b2007420a8ae484e7091c4e3824721e61dfc3a180df0ae6301c13985270aa622340569177174e45cc703424794aa25cc18841df8ae6091c16c81df00b234b441b8d4483bf027c02c85731a5a351c69e942b104620b43b787cd022a2d9c2b5805903be349494784211a750b664028c06848f29545418246847b15ac9478421152d056e1e78367047a04cc16192ab055218e201ac57109b200d4220815b09f50b064ce82c084d3444400e409f813e006c00e414d87c21232058c777034d013e0d8856f01c216bc027848b09960e1c27a879680a70eec2c688270eb6208c3d68821222a0d642b980e1279e490c82281d50702062403f80530162053416c82dd0e7609a433a89cc8a97069c00e40dd80fa03744b344eb808e27b2271d57129ca364226ec13d17610b061608a528947041497e81d4893f019c0be449b9fa608fc7e6449787660d3c1fc4473a4324c2c0e4445587265842213c6d51b2110562b793810a9a1ae4930959087b71ddc58d43d38766128a169c3b305a50cf641193b31002) (ReplayFast.packedGroup 6 0x35400e80dd264204644658a9681bb035400e8a750aae29e42b287cf119621cc08c879f227a072c05683d5147a093442b40d5800a00743828909000a1ad454d8a91266a21c43a08937145d031e0028d4080c7001454f401d818e018c00e8bf50aee0ecc1609118818f018c62580c7003a0ecc031814d28be44543e18f14818f018c55240b18aee3ad2031c01d00c602c44ef83d9260602b452a8bf72a0234e2058c00507662fc45288577223203846994063803a02c406393b30232289c1ef83b3187631244c486b90f861f2422f87a52326213c0318c32818f0ecc2bb8eb501872a8c54b835313121ae43e387410df2187428c8a808163001400e80b113121f1c3a080c3181204ac61a40c3800a00740588c41144626243e4884f0f86464c3d283df061230b4031c5750cfa038c49f88bd0d220a4c8ad869304a6133cab585c70cae018c41e821a816300141d985771d6a2a7a00ec4b5003902466878e291c2e1ae42848cb28117444415940599b46014606f86fc808f0014701401d803a014402c80f70aea312c6a38df31c52385c0eb8689036209640234059859e03dc02c871f27220eb434d92f080b3001434484d51c4a2a7c5cc8d4080a700146e3405181ee15d460a8d251b7e36c46e481d70d1206c4331804789b2155424588bd1cca4bca00ec01d1b7237e470382cf276604643f18005153e38946f78d411a1615541dd824d12821e744018e70803b37e46dc8e07003a30cc16b8d98804300146d282d71889007600284d927664e9c7d981191c4a37bc65686a70aaa1fd449b401b90f237e2003c369066a1bcc7d94005803a011c2a5856f004201640458021003a001c023800500b2154412b801b00a20fcc029854b0ade162c41687cd13261002045c3dd13b5008602c808b07ba008400e80470a9615bc463408b80b2008400e8007008e001412b801b00a20fcc02982ad0b0636a453888cf0b1a1ebc6cb4059803a001c0238005055a095c00d805107e6014c525854a804300740038047000a095c00d805107e6014c2a5856f055a00842c18bbd17222e0446795cd112a162a029c3cf28aa05941b3819f2cea3c82028c05300a21c1400e8007008e001415685830a9615bc3938eaf1d6244ec02c8c151332231a02cc01d000e0014156858300a21c143938eaf1d6244ec02985511dc20074023854b000e001415681c480a701442a8801d000a001c1568021141e2cc45c89651174d014600e8007000a0ab42c18053119e014400e8007000a0ab402c8c4a80a701442a9801d008e152c2b78007000a0ab40298c27144e30543d7858a80a7014400e8007000a0ab402980599dc2372a029c005003a001c02380350aa60ab400d8ee10999014600e80470a96001c0108005177a2cc401a888f170100d637f80fb02b5007601a80211aea2ddc00e89951b0d007601a8a65004226e45bb8d75003a2bb4028858d0d0e208c6668801034e45743538184803b00844dc803516ee35d4002801d0a9615bca0b84d910461dbc400805322ba199435384e7084601641568d5480b306bc46395e5070e02b4956848922f1014e010803516ee152ca0b88230fde1dbc4108a651ac603546b6404f855a2b7201ac035009e014c00e8005055a01642a59417105a1f343bb8dcb0baa36a202cc54b004203a45c0404f806a013c029c05300b202440d3814913f61a3456e40599ee22c6a029c03500422ef4010881b0f05013e027803500b2022c04881a70d06014c9f28ee10186312a048c8cd07b5022e01a854b0eee14c46e54059804224145de8b910aa201649f28777058900d604880350116031c01081a7119a505c8fc814715ea20948ae83411791022e002801d0a9615bca0b8823105a1dbc3e682ad0042588c13985d51b2e53ac5384035812202c40458035018f3dc42a989fb0d0e2b72045c553018e014c06e805527ca039c770808a81cf27ec2158a2681bb15bc46689fb27a62b72063c021034e2334b1181468163001400e82ad003a152c2b780212c4614c41394091816200840488ab708262e42058c02101222adc50780051776163441382ad16ba09245a440918b1a024441687cd0042536c5a44091800a007401082ad1721022e55e8be906a2271202cd2171661014e0108266809f007401ac2ad000900860108413006a0084063805114ca35548bf80ad0ef231b201ac021082600840c38035009e1ddc2ff80b10aa20984769404f806a08246dc4035806a013c0298e290042163441380512222343c1248cb280a7016406580b10042014c624858d104e1d6c658808124863812029c059019602c4010805301161632029c021000a014404f858d020231644968053192d022e0808bd480b30084279818712bd013e6e5802103be014201ac035154a2a8c0d38a490042163441188250f361eb43a08a3501ce182201ac021082a2a5a010c035009e00d40238aed0a6200d40108abd008e2bb457d93b301620464065837d161d008601a8021009f011c58d808b10ea201c0488b0a804300d44188021006a0014027809f15ba011c57683bb0ae6162c02c882307061e6c3d680dc81cf24ac49b40dd95a207e4135826d015a18fc0e788d70232234204fc2ad0bf9013e01a8021013e032c581854f0ae6162c41088232326153c0278b0a818306d409c8367255601845ac4035806a)) (q (ReplayFast.packedGroup 6 0x16c1f593a3276a4edc390405b800a004c9db80c10276024402d8138812300140588013000e0fcc89c82170296030409d8091276e0b3c08a8da31a12380470786d507ba0d1c1da8575228a204c1fd40b1800a004c9db805b00264edc060813b016103060488013276e0f4400382570faa0304058800509f102c61678101028d02469da8013800e004c04880b101ba444406193210232361c6668d7502170164aa740dd800e004c05880c3012203746368d871ac63614666861f0cc1037600382ad0163024400380b102be04c406e8c051b0e0f84a498d7481bb02c4003815f0122301409880dd07c245cc05680912a0235b206ec09114c902c604880b10256037404887dd021504c60488d54825702c4048800707aa095c0f7810b89a635d46b18e691ab50376336889d01b31c8c84140b18a32004a048c0b1000e004c06193210232170404880d9077e1ad44658d9d18760aec1a087ab1df103662c08c4a81874c84098813707d61c7c1d68833270902469908119274e0ab41b4863101221ad44658e151942146c67f40b1800e004c06c87050e4604ac06180b102161b5406e8c0a8257057c3eb40dd81ba3672085c4f301621d6206cc0c309e602c43708013000e0d4c06c8723021636a436a90cb03fe312a085c3b30aee0a9a06cc0071272042c60580d91875042e1b19173015a001c49c899914e254046cc40c38162109c27986e10026001c0618939182a364416b8dbe81b304ac9a485d4816302c438287230c621ad484540b180264cc40858c49021603640099331027a312c9d9811917d22f540588c3a827b001c1f793310aca06d41ea82572222072c08c8c3b06a61ae409e885f0f5a2004acd8e71057215540f38c24827b1ae449b8bd4821703641a983b302162a8c9fa87c3222a5394702410b81b20adc00383ef002615940da83d504ae0bb40e5821f023204f435c810b0572079c1d787230c623c3a09ec57706a60ecc88c840101ae32843e482ab0c3e213ca33410b87c20d4c1d986b926bd036615b80130aca001c17683d50396372c27981b507de0f5412b89031f664f8436e81a92ad9004e0098162817f00147134021800a32b2009c00500261c14028863129be001c1e5815b2a7a02fc06c802102be15a40b3928f052e046409e81f9081a042a010c0050e0a537c318866d1bda053420690f48027056c05f800700a20fac009815f004105be0028c44804300140108e1082cf00145368a9105ae288a009c005002619e4ad64013861a1c8400993b282b7001c1568050817f014405f870502dd04f6002813c829b001406c87051bd619b4862909f03f20b4409ec8cb1935036600283bf1a0e315467d86c5265102fe0028051000e0da415680bf2766046406c844318822f8c61a80b1179d036602893b3026245cc1b4856b07964bfc003830d09e606d40e880d905161ac206cc051000e0f2c15692ff03a245cc9d981310ad60c3427981b505d6524434780a507c502fe0028cab1a12388ca6f86310a3502c635c850881570efc1fd8e510a520992037c0051a1501460028e5900c5001e0038051276e344c028800700de02ac9908119260a02b49db8d751b0a1acc2ab81a50e1e200c666887122221c1c3258d62815701440378007015602c49db85c1027902c69db93a71b0d01be02893b7000e02c4998806f01b235d445b8d4c80df0acc0038051276e361c02882ed016215f488780bf1e320e8400a911109e615949db81b50cb601ba06cc051000e036209ecc0528be1df48c0853d1ae902c602880070156036409e8051276e001c6028be1016104f60288007221e02b49db8c0507be15dc06f8ef481b34edc6aa40ab80a24edc0038a6480b3477c0d24051800a001c02880d9029e2942028c00700a202ac382805907da2dfc0b14059800a001c02880590156396409cc00514ee04e454840ab800a001c0a64059800a44c429991391b0101460028007027a02ac002815b00a24ed46218059153904f600381670e0a04f40b7c3cb0c1504f60038167000a001c09e805b00c5059e002814d829a058e0028d8082b700146b793b51c1d05360a6814f800a016a0a6d3b51539051e0028a90827b00146a88005077229840588bfe80a300145308d4b00a22ffa08ac0051b8a4ed46a84101822a040209cc005116e29b208ac00500b6288c4578a6c820300146a588af17fd03a68b881e30722523a073c0051b4902ae382801b92122a7a003c0070156006c2e0872311ca1464159911109a502ae00d85c1011602aa061c7230c6225ec87d40ab8036170415993b3026245cc2b286ff09e615f416781b50cb602fc037c4930a92138434f8fb2803b001472c4007803a006c16784f3000e0ac2009d17307b215ac0da895a800f001414b90d112120f6400993eb22e61ca405f874b0156058c03780070e6d007652a801d0186018a00ec01b00c6170453e401b81ce006c00e89df06a6392461d40e78aee006c4ef801d077e0d4c0738eb5229e34ea073c01d0036277c1a98e49152d03762ab8e6081ab001407080df1a65006e00d80d501d200749908119119634ea00dc0dd01aa03a400e80e7003a006c9908119260a02b44658cff049a1ad4907401b8036039e70a80e72641006e88893210232232c00d8de481d3035400e82b31b7e15941ea81cb01cf046446540dd94aa) (q (ReplayFast.packedGroup 6 0x7160fd8d8482e705cc12683b7038905ce1d983bd039d035606a828b01c605ca0b6c3f128aa078c0b6839c842f27548fc412d978204b458e4215946230fa103c6b9175507fe2d5965a83f71ad435c8e1283f304ac49341eb8b2e141a0efd0b5216e11647b241d9879e549473386a7135d070e238916683730d7c4bc41b397de3d920d4c6e1034f000c0d2cb89194d017e02f8122833f34b433e8ddc83134d8c21a922100ed05ee29b929082d7169caeb41618afa192446f84d282b7137c0a241479c6e13c2063c67d1b31023e6fe8b6d1c0d023692383ae80df0ab403782ad1a1901be037808d00ba343a046c61f209e324c824406f86ae333202ec6b50d66331200dc01b018e018c0ad802100de0174046814706220a5c20586ff06ae05ec0b1408d80ba0d5c129405d80de0c440a382ad034a091c188819f00ba06240a383110c5e023404789bd1e7e3e4415080fd1f6d023614b862f07d60c4420586ff02c2051c0bd81a7011a09740b5408d804a02340b483b082d71bfc1f581bb0d1e0ebc8ed85cb064a02a4a7985670352196432f86a5066a05ac1f141a988ea49da0d3c2a1284a48dc14c821f0bb61b04012416183720c2c193816080bb0c440cf82ad0312492414b862f055a034c2b386ff08160c440a383eb034e06a406681bb04ba124402e8bc308fa12eca12942680bb05ec1d8805d23b60aaa0d4c0d3008200e40d6847f137a509414c940b00b9069e0a383110542028404689bc833f0c4400380cb02d6150c3f381898c3e4122037c2ad028e0c4414b814f00de0d5c13087c1069609b2037d027031201ba0adc0c700c60c440a382ad02b6067c03741a5829e0a9c813419f830e0084103814f204e06260fc816282b7031c0318311055a056c0108081037a061c1b08f3f2ad23e4405b806e82b7031c031814f030e0a5c1888147055a00840ad81c50f8207620adc15b137a165490d415ba766056c10e82010fda0cd20bdc1332555051e15683eb00c205ec206840927e20a5c13e81a7031238fc0a387a70bca4e541d5800905360a7412f81eb06f9051e10d81a706761c5c0cf83c31626051a0c4c63f04b105ee15682d90f4e4864983930b25624c540d28297081654f40e181a90366085c0c48d85016e077c096817a83671e9c98a81a925624c2c98381f7036619340ec8261042a07ec35e9477025a090c7fd41b38f4e4c540d493070366098499c821483671e9c98a81a925624c2c98392190c9e06cc1248273016e09a409681df9f123e1c1218f12836701dc12d826b0d72146a0d4c1a903fe193c32681b300ee077a0e1c2ad05b24ac498387a7047a06a40d28297055a0b6490c87a708164c2c958830d046e4c1c11e93150386077c03b8387036508f67a4904b048641da11bc7a71d3a4ac4985930700c207fc1498237035a587414c805c83871c14a9e92b1260e1e9c0fb823d046e0e140e1423d8f4e3a74a9e92b126160184b0e829900ba510c0d6823c834b0ab416c93150f4e069412cc21b04fa0c04326819f079a01da0d2c2d904b2069c156931525624c2c98387a700c208dcb0e8299034a431c7fe82d521e9069674e840b061a01740d681a4871706dc14d8fb106490e1e24a864f01763e921c2c0b704de1e6c3cf884b10e620649a281de86fb0fac1a4833f07520aac278924086c74504a03434f937a470c90d402b9b3600ac4de413f9fca3cfc09a813e86830e0c3a2433f8b4e55d20c5d01b2172062c7fc412182420cfc327838c867f2b7c6f8433d94fe2f6c3268c24865b17dc6114301947e4e4403142fd874e018417e415b8bb249f2007c5c1001e018a05fd3130e0d003e2e0815b07960fb4180857f03c6252c0e68539038e50b400780891e3225bc3f293e501ce02fc133833f02c60cb46e0802101020ab42d09523018d0c36206830c82b70c042e0800f0fca056c0378047299e02fa196c1b50906029c177431d85e211ca188c40d061f0a5c031430da0963d240c78fea8603032c00388f485db1a24002906e84a7053c12942dd80a60b641a9816285b3053c03141ed83da1eea16bc47d007e10e2169c3b729650016002923c85a300143fb42c5800a33aa044c00501110b060028908854f00146be4297800a0a5a103c005040d0a4e0028ad8851700145f8427d800a2a6a139c005176909b60028d4a84d700146f04269800a383a133c0051c2109960028bfe84c30014663425b800a357212cc00514c1094e0028aea849b00146a84249800a35fa123c005162d08f60028ab0843700145214217800a341a10ac00519f508260028c6883ff001462a41ef800a31ea0efc005195507660028b56839f00145c541c5800a2dc20e1c005168506ce0028c888353001465441a7800a28ba0d2c00513ed067e0028a9c831300145d9417b800a38320b9c0051859059e0028d6882bf0014712415b800a37ba0a6c07500ce121a09ec59d090d04ee7a781891fe104e60b99156826f15dc0aa8ae315821bac71e41318daa451443287a882571c043818290822b1594a1b4101800a2eda06ec0dd17fa1acc60140dd8d6a0c3a061c579115503060028dd68123004c15680070196145404840b18162327c35a8c6481631acc35c8c6a8037001400d4091800a001c06585170b9218bc91e868920f1016e00385150195004e00380cb0a2a0142003c013000e) (ReplayFast.packedGroup 6 0x418a1b7c30d062641521b3cf93061a3e5a1abc4a909250d4607b80f500da080a1a5d10906690d160048438852b07fc14a434386c218bc18080871ecd01660938058864715d4191433d8b5a580c473432da56a4a4c759918c8623021473b402b8056486a135c0871db1099e317826b0526435a02cc059265109962dc9472849b26f498e921a82e70a4c5514167876e56c20b1c1e7056d053ea1e82b68203457415b40538026283a023c30105262f42010c36706d2004c01093e500aa04040b1866b04cd008619d814f06ce0da4009817300c60084126826507c2059c1fc4021829e0da4029802102de018c1f084970f864454a728046829f0c44029806307ee053a00fc463003d0c96310801e8627117400f4085810a007a186c45b003d0c2e22c801e8613115c00f43018c46007a0d8c577036108de1b2823685fb003c00e42eb84ae0baa174c55b08890b5e0c385be85ab067444d42c586260b62155c39905f90a962ee82d684e709ccafd41b18362203a14bc1870d9508462b2913d007621ba0f9d18903e61c520edc297154505660ac82e9177d056606f80e118b5020e041801e811b0844184800f157a1414044911115ba27ec2b283cb264206d415586ff27221c7c1d693b126e245ec58c8b0b019605fc070815903b63ebc57282a501190aae58d8ad1161e155c044911115ba1acc58c864d28690846044911116322b741088b1b0c9a2b449a2884b2236553c587421195ea0fa4044911115ba1c7c7d6821127622bb4570902884b70cf4196425984b2096a153c2171e61077e00f85bf06ee02640ef4297951e19f452a417d80ce21548a6817c8527187400f428b86be065213ec6130c0e086a139c56305b109b600f881520bd09ae21e801e82cf1f0c88a94e502cd09a6092812719890986359898c84a7166c54c42438c6216ec0588ff4847b51ec46980cc81cf003c073414f829e0dba0dcc1b906c20d741a58aee837306e45614087810e007a10dc4871216007a0b2c425003f086c00f8daa81833084742401f8486030400f8165172608f438f825315023744093841d2a8a339c8ea8dcc84a705945c9808915fa27bc8ea941b15a5090e00f87710ed605945c98aff1ba22a0464281272a7508f611e816504862e4a11ecaff003f030428a801e82cb094c0608165047a001c9d385150d0508f657f826104a6030411e801f1bb615ec12f4261847a094c0608261260a02b48888a8119ce37446ec8dcf0d66483c1c1950084c3094c0078c1704a60304007823d22222f6450d93210232553c438876b2a762f1a0b2c253001e307411e8253018205942bd825f0a2a364c990811907ca376c57f8dd10d66155c1a6815313b2064c29594cd0ed1097e38f93b10c9108f611e8dd884bb0d84589423d8182094c11e825d1b9a376c2ad825f0e0e1acc6e8425f8ab64c1405688730fe64dcc6e7425d84ba08f611e871f04a509766ed864b1b99094e10d8daa847b159400f84d326e1086e11e8a81043634a46ec80c11b9e31d434480e304a6097467391d50b3a41ba12ec3df12ca50e449f425384361a246948c7509a641ba11ec21b1a52376c6e883df2925086e10d823d1b9e0574540421b803e30741f993d915fe086c6ed93e51ba2268c6c9421b8182307449c8b93003e0fcc9ec821a847b339c11e8c1d150209745c9911104a50976060801f0a2a086e10d8afe8487221c6ed423d84ba339c5c983f3036e007c9ec8aff047a376c07282b90486356cac5812506a215742008dcd0f8a45743d68534848723a41fb913b048508f6474855f2b16356c89d8d93047a0d1447f8dd084bb03040088ce681ab0a7c3f04075856a004415b401f81aa2bfc03a8b93003e36ac10dc8991ba1007e03a8b931ba6035457f80c104ba356c09283bd06b2007c60e81552ade293477e83810ed2376c3d690250759007e06a8aff04ba356c1ac807517260494060801f0406086c6ed425d950201d45c980d515fe03041e3825d183a007c10181651bb6052c1618365267a1da45f98c8484bb2a046e980d515fe05546428bf30ece44549a18dce81ab097403a8b9302ca2a0406093a71bb64cc460e8dd92886339c1568c850c5e0354694425d9502374c0608075172605949988c1d0aee36ac1db911901c2373a03ac165018215946e9830904ba36ac007928f000e2a046e98aff183a055408c8c8501320d840408bf32ade3cbc3b383e7240601d403991151e863cf49a185c284bb374c12e8ddb04be03046ea8c1d1186356c3a48dd084bb374c06083d909da3074130825d15fd094e1298dcc84c3001c6e9425f800e2bfa12ed5530e35096e5018a4516d509665428a3884130d0c5938a1c83df07bc1ad8355049907be0f783510411094e1fb83e128962e4c009808906be10043e1911528e2373a124c38b0536515446941eb8a0658620b0c57d036e158c37f8203003e4e4438f859f03d6129c0b042439b262bfc6d58b930ffa374211ec3dd1b2508b6147801a82cb1d646e986d51b25035606f861f01ee3efa04ac063012a0ab407b800581aa0014116409585b20244187840d055a08f40b293dd0d120014a20954b0762019404a848120dd08f615685a1000a1a24162903a846f0b0c1f485a281cf04040738063029e058c45882668437052c77e41fb878e30420e7c565227a072c57c806503c9))))) (q (q (q (ReplayFast.packedGroup 6 0x10344ea822d046908e67988f3706c22e2211ac0031e5e400c5c4927d090a25341738932845b0a6480080031e5e400c5c484850472402210bc8e1181501e616080a90dc20ac41f5829d001e05fc002868326424c142b283cb036a4e1418e837305c60b14a2c84d104560bbc14f829b205201e422781a7042e43b20d3d0010dc2402411a81a680f305fc03c822d08de066a162c37307d603541e5800f036a370421482eb05de38b410b8e4c8583144c054429d80b602a206ac0050582035402d808c81ab020c28980d4845b1b84116868281ab035437080050d060204116cb89000503560418081030e4c1499080410aca00141e5800f036a0fa4289868301aa103c2c9815b058613bc0ff918f25660bfa0adc041028a2e6c9008111021e0cbcb3a832b0a920a7c141863b254103560c383650c6202c49008bd502aa402a051c57b260a4c840208565036a1524051815a81530b04002c0a9000a0c3c02d80d527520b141b9938481ab4ecc2b583cb0e320c3c02d917326f2178437f81b50d422b9c36492f705620e8c14e92470d3a0352054c69b000b001438f801b051e003c07b40058e3e08b438f800f0009028605480a123290ae697f92891081022e05883250389008628a80210572022a15dd23503590ae600d84d7051e0bb2045c2dd01150976044824d95460f1454b809584ba28d2028c051049a025494e801a849b4f9428e401f89ca007a0f7c6e104a6000a0d8c2c306ca0f1cadc81fa8167442405940a3836a0f1c1f482c309e20a0c051949081d3018c98280ad15122a5c547855501d21c7c5518aa505d2192c359839481d3018c9db808915122a3c54b85550916003c51385650d4229c40a980e90ca24dc2074c0cb02fe1b841298e79036101d603a9111057501d603a800f002501d6074807505b103a60748075801e01d2074c2fd03de003c0318565057203a400580c5008652440f28377001e0abc15089bd146903a603182b90aca07bc00784c906da093407491fd03ca48040e5424d80c628d4008827f049907be0f7910f057507be007808903de45cc1c540e98aca15f407442bb801e0ada15cc2b900ce0874428913c857315f48b881e300ca0e446e0428d8ac249da137c0a90142130a135c5570fd1091e85a8f65062642e2120c35f2a12582211dc3ef22124e7c9024207840e2dd20fbcf4f20be0c2c83441f39b4e297c6ca864d19a107b60e1805e83b316cc2d3862503e5047e37080031e76069205ec57d0436577405e94e682070d6c13540fb86fa387a07cc30d1e8903be1b78f4481db049c0948b2081cb2eac09280e39ae6049c5ba40bda5be10cc39985e7214902ce693850f003102ae04181948117135c823405fa0c2415c184906a809f095c1f7913b172d00f604c8386805f00f40178b1b15f62b4402794da805f02f40178abd01562b94045803d15f627ec02f86ff01ae06dc0718add22762bb41a980b32505038e05e802f157a27ec02f83f1048e18dc55b80d710d2156458740ab807a2bec045802f157a017c1f882470c6e2adc1db8f070f92213c58583111631022e123808909a22c64071803d15f627ec0178abd00be0fc41238637156e02f406b808901da03bc081875d015a02dc56e82570cca0f5c07d9213236a0a3202fcb19005e2af4045803d15f62bd41ee82470afa022402f8ab7222224e41948add16362bb44b080ab0d7a2c3a02fc9fb017a00bc55e808b007a2bec07780ed051e2bd41ee80d7118a06bc1db80e516361bec11d855f11820ffc56e8e67015a02d405787c30f8a1f24320876f0eb654ac083811901f2017c57682bb023e07b202fc3f3036e017c0ec40e5807a2bec1db8af507ba03941a383f881cb00f457d83b713f602f40178abd011603bc07683f315ea035c0db80890f8a1f243d6875b020a02b405b8add01ca095c332915d07ae0ae414686a703ee017c1a3824081172bd401e8afb15ca09bc58c808b156e0edc16d87c9109e2c2c188c29321fd0b6e01e884d15f5022e01e808b011109be58c824701121344071c5d7137502f658c802f157a091c7518ae513f62c2c2eb868901c63f02027c7c522364964587402f807a2bec4fd802f156e02f4778402f805e2c6c01e804f15ba17f4044402f807a2bec5858579005e27ea081c03d13c62bea027cb0b007a2bec0ae89fa807b27ec585804f157a00f40818adc807b0ab401e424185b62bb201ecb0b007a2af42bc8ae5048e022458c868913f603dc5688b9909a20c42081c247011a2adc1e080e1016e2304a80904516360e0c3ab935d2721013e123808d156e058458d8b1913f650bc01e804f06c6501c439879f0eb6035c1568add016e040c137824115a1013e123816116362c64326804e807b091c0448b1913f6023455b816116360f142af83ed0afa3c64a1781b70ac22b9401e94ab1616175ca6280f50e7e447c0538add0c7e0f248fd84c300c213c4025403d807a091c1f6857d1e32080c937942e807b091c2be81b701120fb458c94ab0ac2144c0b08b1b11d215240468ab7078a157c78c942f0bae531407a9441014e00f488f8add0c7e0f244c194dc8487026c121438b86ee542a1c3c62f0695001e00380ca86af02941ab436fa0d60c4c82b434b86de0d2a1c2cfbb061a3efa1a5cf411e8e0c247a14337866e0d2a1bec6d51b4d0dbe1b790590616) (ReplayFast.packedGroup 6 0x16ac2d391e508a223a41828189096e035409e948902fe0bac0d1819d06060ce4172c2e51ea10ce605881a50671062621c92710a0606dc1d28397280205fc0c48bed00e6068c7a8838c860b10e428180ff0a0e0e941cb93fb28020624182807306e622e41c6c0b11d490e2e802930104350e1e0658bb086fb028c7a74371a1ca436c1868f7c86df272402880a886c73f9c0c79046822310b40d3402d8126043c39980490966129401683110b560d8c08880ff09c10db6270831086c70124088886f2be10d6e2de8790868b46ac1a2844a86a703fc11691ab068b169c1a24351a356112c00a95b4868f11ec454404f809e436219cd0df009e43ba197c35f069a3622196c37706720dd2130c05125c1081e1308206865737740b28df8828701e40a1432981460c2a192d07f063b0c747a7430b8616437486783131eed0c2e1858309061a3dca18ec31320bd0c46183854886173e0418590d4861f395400142fd8c5e017a0f1c1b7039a078c03889a507e649ac27f42f58aae1c1a0b1c78d154501ae01f806b08d103360b18722814b033406980a505ad06ee02881bb22bd0bbe1ee88f881430f84a49401b8142006a146c28d00350bb68c5801a85d74a5c00d40bd817a006a02dc05b00350b9e196801a85c70d4400d42dd893a006a16dc8ed0035097e12f801a811b023400d42118422006a0bec17d00350b668c6801a85af4a4c00d42d1a6ae006a0e7c1cf003505860b0801a858b230c00d417b82f6006a08ac11500350b06324801a8023004400d429d9272006a14bc4c900350a56472801a851f18cc00d42838c6e006a13ecea3003508ae115801a84ef173c00d4245a642006a101c203003508e61d6801a845f50bc00d422da812006a10bd391003507ce982801a83cf44fc00d41e58fc6006a0efd331003507368b8801a839744f400d41b183ca006a0d3d213003505be90a801a82bf465400d41458af6006a09ec5930035043e2c8801a81ff145400d40e78a26006a06fc519003503562be801a81a31c7c00d40c589a2006a054c59f0035028e2ce801a813f166400d40938b2e006a048c565003501e62b1801a80a3158400d404f861a3dea020d667097d007600d856507aa072c00d8041009e0f5412b801d07de1e2c629401d8082013c1ea801d036a49042d992f5053d010604882ad07aa06d41d383a10081013e048891b00a101061bb825703ce0ebc391802f05ae3b8a014d34f0035007600d83d50aca024c0e680912222022403c804f00820ab40088263051e19541b8801d013e3cfc041847f04fe00a204fc01b02fe01541b886550b3a285c80c401d8036024402082ad06e219541ea85650126073406291110112072c2ce804f0a2618c448d801d0f0e4322049c04f055a0244028891b0126006c1ea82570aca25a489381cd0f161d2a049c04101220ab432a836d217900a63188f510162426c7b590c1215200a441484c480f3006c04883d50aca25340e5405180360f549a7404f809e024409a94a2809f027c028804f012610ec05180790fcd028e00d83d50aca06d410d813d0b224d5c9bc82f50399024e048851e809f006c028809100820ab41b88655013e02241ea857b0a26196c21d81df0c5e167402785cd150e1134288405180a201e69f08fb280c7166c50b901680a3006c02880910a26467400a94a280a3024402082ad06e2195404f843b00c608bc0284063887602441b886550c0a01462698246809f006c2b2804f0b3a072c21b8246809f006c9f09356808301049f5804101220f5437f81b5009e4ecc0204047914e38e47224041a2220ab404880890e460a5a00dc01b00c5007604180928037006c0b7801d00a2039a00dc01d003607440af828f01be1a24168882e807b01e414e851f00f202a414e80d5001e03fc04c862f008e026404680d51e5e054c01e911109a63d1201ec09901aa38c499093050082159400281b5007a19b40688f49014a028c0f9403d813200f47a28e311f5613fa01ec099007a12cc7a240ff80f202a49908199260a0a7406a83cb1c6215940da850b0a0e00f425688fc808f011c7a340798152144c07f80a9260a01e413f829d011a4c8402080d5000a003c0da8683045a069c3188145129a03740878f351c960a0c1f489d4834f06c4054829d00f24c1413f822d000a1a0c13b808d264201042b280d5001e1a844ea86e1042e0914202823924fa121424081a72051091699081b505de4e1210bc541242a38b20d8c0a9053a01e4982827f045a03fc13b9111011a4c840208565000a0f2c00781b5080e10342ce8593042e06c40ad42178d0627543708216836313bc0d88d27048a49f413e422da2224c849828041001e238c086817d02fe480446e81e1036204f435040ff81520a74982807904fe0ab4056932101aa00141e5800f045a144c34180ff126a13bc1618365046b07fcaec422d81520a74046930526420354002851300821a0c0aa894d052901e6054829d011a4c1499080d5000a0b043418079045a055411a894d00820a569008f2e846b0f2c00784ef05860d9414a422d836a003c1e5800501aa02a498293210aca0a741608079045a0d942068631129a03747c1422d87d256a42c9815b09de0b0c14a40ff81be03fca2f407985820a74007817f000a1a0c054808d26424c1402080d5036a0ac41f586e100f2)) (q (ReplayFast.packedGroup 6 0x21e140827f034d00860459091010e00840038343005d021e010808b081a4244003806b805e021c7a74021811618bc03592252122008400a818326020cd40dc824701461dca010c085002a4c041ba922503060082045c62f244a021400a81832602022c45c83750043008415a408b8c5e021400a8145244a014404588b900e64894051819a811703fc04c402180420fbc1964085802a147a035c62d00d501ce20680a880d7140c912806b1e7500fe0038089191a358c1aa803d01022e74092813f000e022419d8b9d191a358c04083bd1db2379200ac0df0c5e005406f8073014600fc19280df06a500fe03980a3002a037c01f8f4e80e7037c00a80ff01f20d1407740158342005201fd07f061a41a2016c0b9220a551200ac0df01fe459c00480a3031203fc06f8009014606ac8ee9223200e459c152800700aa00540ff8002802b13dc47d400981be00b407f803f00a200240d5810f00e64774a44847700d2593c00a407381fe18bc8b3826c801303fc8b38008807f134c016c0ff01be00b41a381c30c5e037c02f402d800e03fc02a81c3005a47740ff80e2805b01440bd84bd0976037c02d8287212500260ba800781fe037c016800700de18bc0f64007805a01cc06f803f178609b40048073007e068400380df01fe442423689a5066e05c449a403f821e024c01680730012037c07f8267069644244d280f32602060c1168351066a16c418881ef06ae03aa016c0df0c5e037c04291b1042e0024039826101f618c401f802d04060fb49808277061e04ca016c0df010a46c410b800900e6098407d8631007e0be4281800701fa0e5c01681ad260203dc04540fd81be02148d88217001201cc13080fb0c6200fc17c8503000e03fc20792ff073e00b40d6925b2602022a07dc3c703d5022e7a781332bf20d9c1c280fd0f0d00fe06f80730012001c07f81a123ba00fc15c8fd501f6421a042c009010a0a9491195be810b022c06f835300120212045c0df06a6047a039c0df01fe028c03983450116047e0d0862f01f1022e07f80df014601cc1a282cb011647740ff8150811703fc06f8009014601cc1a28085857603e2039c0a301be03fc03781c301be028c17e406f8c5e03ba006d0e9014643e2004c00701be03fc1b481ab0c5e0024158800d042e0a0408f400d86d6001c06f83690346080c07f81e30c6218bc34480fb02b201ca004c62f258a08a411385a7001210e41a5400781fe001c13383eb01be00340688239042e0f349d193e1081e06ac11680f909620d2a006c26707d6037c07f800d01464e8c318808b06d2098411d82a9010a471c037408b801a028c1f593a30c620ab413380df02c606ac849806fa1161e1c10380b1011601bc05b8f9682c7037c07f8085045a46642d3820b023d021631880a3010a04ce83d9065061a3d3a042c787016202147a7400d82c6099c06f80ff001a04cc45186308267058c06f88e904ce05cc1e381331c55099e06f862e82e741c4045906a82c703fc370868301be18bc0068151038605ca0acc0f71f8241e40b1861f02b109861c9954683c703fc46a40a7814e0a6c17140fb8dc2031e001887f0daa03ec0638d1a839325d4703408f93e6381c6fe83b91bf2023c17780591b320b145d341b187c230ca039c25300e5011604881b5005a0114014897d039222140d841cfa602078a0ccc1cf00760664b2681cc8397405c80f86ef204617a495941bb898e3f320d4d14f152d067602884c08313507c02f417580aa038e071800282e7037c07f8353259e03ba050c0a11bf105a626c81270d2e1564448414f878a3b6207cd06101f241aa00ac015001210e421a85ab094a0db2080d3fb005903ce74c8e8906120c4c74781c31c5d039606a8f7881c726848074049851e0a5c1464045808a01240e540bd87da05fa04fc0e3059e04a4072407383b61e1c87b404f830e05fc50b825303b6408200bc62f08f218bc06280170c5e0314143836e802f05ec0af400d801a0e2c938930111d2147c0ef8169009e04f404f82cb00e6005c9704073817a01cc7e78434817b425c5518267151d005e02284ad087250042d5801680e73f3c8fa80f326c60a32027c38b260249c41b8404186c63d12006c38b24e200342858371001a140407f814511d206241c59271009e10d491081bb02ea01cc02080bd22ae425a05ec38b0a060b040f980bd05aa0c0a027c00d01fe0e2c938921d009e01ce20686a2809f0514281804f00820b0403940bd8c621e1c0b990e080e718c490d80b120e1013e0db80490a065774181866708620404020c1b9208d00360c4838b24e2140c05e80730a7e151c0bd804125ae19c491085e70956147c00681a3009e199ca828101055e09f4150811e82030b041f683c7058d013e31881610e26053a020c51f03120e2c938850303460674181804f086a4d8c21c80410b4e0b94080404f8716140c0ce81a3060649c4004800d009e0d4c0808f5127160696150827c820304043708338820308e4080404f8a06236421985a7291249047a881a5009e438a05ec38b24e201e402888d9086a10cc338800911a600342d585a7034602f4371924112fe0ce2039c189071601cc46988f680e70e2c47481a3035249c42818e331ea201cc92085b30b4e479421c854901aa00320c4c38b24e2140c1308045107e4b8449184ad0872) (ReplayFast.packedGroup 6 0x5540938559026e0de401596550dd60302026c3e1199501160c38098801301140048099008b011400a804d063a18bc83f404d820200bc09d900e808b011430b8371009a3df418990d3030643b43748ed721d50136022861706e223a43078f7d0626434c77f90ed0db6169c2d9801527c21b0c28f843300f20bb425584fe808b18bc8724043800e00ba01cc015008600e40174043801e00540cc80a30e461f74037403991d2061c0cc814501220a54022862f039e0c2a015c8ef030900960e6841100e209bc07a402180be028c136401b802a00ba00bc119022900060008021002e006c10d80c50651006e00d8015018a0004051806a8037005c000802b0072006c0218047256a012c13a8365028d006e00d80e710b600ac01c83e9002a006c017842d0002005c01089a7009a0a8414c8221043e0a8c24c812b091e18f4a0c84f1097207cc2f7809b004a0b240fc8409008101360158039002a006c017842d0002005c01089a700a20ac434482dd115a1b0c24c82252456013492e80f705c6035493b80731c86486a026c2b10d120fa400b8001045e24341648123009a076c0eb8fdd081a2caa026c22f010241ac00186e903ae3c8a01cc02b002a006c073802f00021b8401c8063055a0b7434493a10d0608bc026804e80c700e4015801b01ce1b8400a802f05620a84117817f00c62a6450b859b2039018e00a802f000201360408f44807300ac00d80e70dc2000400b802100720ab495a80439ea210340cd403985621a244568615093100ae01c801b802e000401080f8802f18bc01c862f01ce21f431780c5025e014403286810472006c20680731392005cabb401b8c5e039c03280c5025e022c00a802f0002014403483e900360cd422a94250a4227240ad862f018a3c3200dc06500d2006c3408239002a18bc0738063000216b4021882b00560cfa021c065002a01a400d862f01ce16b4900824500c60004290833d00570ab4015401b8c5e0314097808b002a018c000805101aa01d4101822f01364794925801b027221140268549095e010c7ab406980ca1a0411c862f018a04bc04580e700020054028806901aa01d4101822f07da51ec08982e301520ab4205823d2476224c2904069847200bc0bf8087010201a2043c68304a61e1c50b902280cb005431780e7005e0314031805103c2021c54c8253012e01cc0328092812f2a6406280d5012705fc50b901c810f18bc062812f00c600040288087081a01cc4e494251239021e00a862f01ce00bc04083c703c2018c000806500d2085c33280d12b5101a60bf868306c2024a032c3c7040608bc036950e80c7000400a85df025e18bc31480e72576021c01c8521041a529419f802f047203440b085ad27e20bca021c0c50c7e2724062800100a226f40398039802a00e41ba83770586031400082b5056e0fbc021806524f6018c2a282d9050e0b5a032c00100a2151c71f863f1c5e130413f8e4e80c70ad41f782c324f604bc0234039800200e415a82b70086018c0978e371ea2011c89d804a80c700e415a82b70086000406280871365010e1f780c505460a84110821f115a025c32e8291022210b4064808b05ae00942a288a0807300540dc82b5056e00e400082a30086476c7a8404380020a8c0628087025e06ca01cc0150372031401090b7002a06e40008043007200ba021c0c51ec900e600a81b9018a42ec04082b7056a00540dc8001018a00e40dd82a1036626cc0978086807329cc54587532222281a000c0150072026409a800124d2039c0be81cc807300e400a809908f600040148051015205ec4e481dd02bd00e600a809908f6507c0008029027a010c01c82cb002a04d424f802900420542021c0512a3a0ad41588073017900e600a802781ce0262000c0150132039c000827d002a0264242801500ca03c415080430401000600a945d002a04d424f8043013200a424a848508f600bc01c806924fa03c4428924f004e40a40f4849b031608fc7f98fa1202a42d404e80010fa2335a01cc01500720ab40148099090a010c03189d31361018e0178135093e55a401e80cb048a253469386e104a6285c0319013039608c48084039802a026423d84850086029401c927d056e02f60438200814b005404c847b00520b640bd80150052026423d82d90a8a12fca10808b090a010c09a8211056e39bcaa1865d050a08041818221059a0a7a021c015026a0264014805108f6039c02182ad00e6103429f80d502be127c428956900d200f4122894d1a4e1b8412990ec80870054014809908f6022c1ba837700860ada045c5470c020b5a021c25705860fbc43680cd045500a6062809880430084237802108e200a401080e70085011e0238881113e08cc7654043a3323cea014c02908ca0082014c02101be022c01485a7088e112402180c5014a021c9f882b7047255ea021ce47018a069c16b81790086247c248820f041a005401282e104f6045c18f80bd06e900a601080c501be022c05282910bca069c073919d0512021c35b82f10052580a052c0510149037e06280510c0a119c2ef8291014b123c2c78eb305b1022e045802108ca021c15b4093854e3db2045c02108ca039c062808705ce123c29f86b7000e00bc8cc817b05820b2cabd81a72566010c2d381ff014a467400c800f007a05341298a170395))) (q (q (ReplayFast.packedGroup 6 0x19607f80151bba36e410b82ad0c7e019207fc0151c0e381405c8ddc80cb019469c404d809a00541f080ff1bb9036e06d8ddc809b001c6dc4015802a00bc09b804d01ce0b2c09c804f05a636ca026c015009a006a09cc2dd0392010a09bd1d50143381c0508db9000e273a099c14b010d04c6062806a825f020c093819081570f0404580ab0682041a016c76f01510036016800c82573bec00640ab83fa003200fc01f0019018e031800c807f00fc006408781560032012c087004904960b3800c807b00f40064005800a0032041c0830019047e043816c823b518c00640c38186003208bc4e300190456251800c82274d0c006403180620032088cbf30019043e4a0800c821706fc0064107a08a003207fd44b001903a6a9d800c81c3271400640db9dca0032060d4eb001902fe941800c8177093c00640b990ce003205bd501001902d60438f18815f506c00640a9a3520032052d44300190276043816e812f02bc0064095816a0032048c1070019022e05b800c81030384006407d8176003203bc0b9001901c603e800c80df0204006406b810e02a2032c8c9001900760da801c80a708bc1e380a711d25152026c00d0106026401ccf4f006b028c7a2403386fa01ba006c00d006603445528007007200d4074825d141d00d6006803301a22a9401c8a891546192c54b86b305ea21c43a08a65126e28d2019c00d007200d4552821704720f342f0804d07d21a8451a80db03ca1b2413c8032809b021c0068035154a00e40f7821715120b0425880e7152e059455182930c5e416201ac03915122a8c3258a970d660bd443987f3001a001c0448a8f05d202b40f98a0f078a0252006c00d14f9004e0a58008801b00e45448aa3001a022401a8013014a3bba00ed13b003900d638280348027004c54a4035952e004e026800d87ee004c0068055112e0ad2006c01303be13cc2cd86e1001a004c0ef8a8f00d628d2009c3f70026283c01c8a891546030420b8a4900e2014c03b8a65006a019451a407787ee004c5078a271de2262c3e2407180722a24507855d154620ec552405380a60edc1fb80c107fe07043e1406b810e2a8c208889702962a642ba8a7102622a5a029c3f700a5019655194db0f8e1d0430f835d0dee03fc129404d946a013455188610d4e0fdc15b8fb31549013602680390139013603580390112019452481b706be01c45078aa519961bfc1c089dd05f60132038c0390112283c3fe8a7080d70194524801105b601cc12986e1001b076c344800c80cb0194552803915122a8c327808906be45cc14e80ad071e2952032caa300722a2420b8a0e809b44ec5324039809a01dc03280e70072005454b802f141e01c451a406580ca013403b81ef07e20394141814b002a00bc0358a0e80cb2a9403b8015154601944fa86b310c2279a032c065149244441268a0e80cb01dc00a802f15460d7c552826b152d013603b83f7011601540608015005e024454b804d199644440328a488117022c27980848117289c03b801501ce2a640458a49005e0134483871a81170ed404b802e80ef01dc53e810b01ce001c01780bf0d42022c08840bf810e2a5c5518293000e00bc532812906b202fc552825f013618bc7f4410b810e042c55282c1018a0212085ca99000e00bc54b8059141e091488881190216292203bca7d000e00bc03b8161001e2a94507810f1532016454b410f80ee05845528007005e29c41a6810e80ef021c003802f14e20d340f780e7144e054c54b80bf154a0b7412f8076817f2a8c14980be82230344552810f81ce2a8c1498a97017f1acc2ab86d9017e283c32691111491041628680088207039c00441018146086a07ec6ff0c5501ae1af806a81f7061c12140f980f2076202cc3c500b103d600384ee805300a41bd40f3865e23aa019c079006503be0d5927881d7444421d40e381a238a206fc0cb1741036e068853a811b001c04640d5860e08aa066c3f30491030651383e114f902f692c80a5a89a21da04ec089009b289c507804d152d025ea598a26812300bc53e8a2706be0f840484093a22236c2048c1a91549015e24a83b91dde513c43b861f0f9a4ba404481df00ae1c2459c402d805a0b3c048809f0c62001c04d86b91fd900b61678091013e378c5d58c9f010200b2048c149175a1af409482cf0c62001c3c4408b86c228d2043c13d021e41d203fc135093d01de5248a0f06322a5a038c3b7020501ae7748a9680d3339467f875316b90196034806b00ca2eec073801e80cb05741fb826300e20194624407381ce00e2038c3f704c601940ae835f080220e43e4406b941e2a8c1af84010f921f1c427874101ce0a4c3d086f880d301a4547401f86be10043e487c70fd61dac3a080830526007c0cb406987ee098c5d3806300cb0a74159401f803e1be2031c3d906be10043e3876b00c602b40e381192a76325a031c6ff036a0f640318e0500ca18fc03b86a710c2325a032c1b118660d7c20087c70ed61f143d6879b0f861ecc4d583b526fa09c469c824b07120bdc6b68b591b32054c0bb8317062a2fcc0ca819301b61b4c10c807f023a0d6a031cc3306be10043e4875b0f8a1fbc3d6879b1c0a0ed46ee8063020a193c2aa89410942263c12583890a5a0bdc3d18d6d16b23662031cddd01762a3a02fcc3b152e05746fc404f8aee) (ReplayFast.packedGroup 6 0xe61e78061040a047a01ac33b079e009400381870232194c92782f1032650f43b589ad10561f1c79d8401167500ce1619541085d00ae0088025000e081c391908a802b0054008c02500220b6c03987230dc21a240639086804b009403a8005182a00140128c49000a0d7c20087c9109e00cc31f802b11ad00ce002934517a900ae353886117a900960038b91000e2eb40038bbb06be10043e3876b003e00940738007002a03940a581111691009600285a8802b001c26e875880272e44003c005002622641af803300aa001c03d84010f8e1dac61d828b02ae052c6ce928b01ae02fa009c007037a061c01280132ad20122009c0130066015400a802522ba36fc35388470d2d009604580ad19ca00540198055002645746df86a700be00aa00ac1bd002a034c01a8048802b001c03d8015113204946f2401580260f5c003807b006601540de81871b7e049c00a8db100ee04ac3b8876b1006065c0c286a70dde0124168865301463fe200ac007090a00ba003c02500720d7c44c84010f8a1dbc0548de5002a00e41af84010f8a1e6c3e1880b113200cc02a8043002606f402d80690116001c0708d750a46149427e8d9d01fa092cac1863f009a09ca02dc89922ba01363538861194101267cf80a31f2900e60128dbf024e3a143b8876b01d231fa012c3b700860134017803300aa004c03c8039018a016c332805f015a0324031821b004a012422981f480c700cc02a842302d236fa02fc01322ba1a9c332802f018a0edc1bf803300aa06bc0ce8dbf0912156409383231b71016e1e083b719c900e61db8db1076e00cc02a8a4b0aba0edc1bf8043006601540d783f103ce035c01c812b0eda1b446dc404f800a3052026c02f08fe185c0098015030e01341af84010f921f1c42787410d2a1be4823863f0d4e09cc1bb404d9e8a01bc63f4043800a30ec44c8c14807337940858dbe804f061c013403580ee022c676403381ce00be04180450071004e017835f08021f1c3b587230066004c0434033800a1c8c00a802f06be10043e2911b0ede1d4c1db81bd0066039c0628055187626fc70b855f244e54ac386950d015a025c04a811b0c7e191c32086a9011e069c21f846521b500ce017835f08021f143b780c10ea63792018c723003900be0178dca805b020c391802c805f4d9c6df402d81323d3a00acdc911323852003c08b019d00160038005002a3722003c0630035001600280150036001c07193671c2900760288130800b001c0de81d1003a00140628043063600546f880771f3d001600280811f7a00b40e88015000e06f46f8831b00ee3e52016c05100d5007600d8083000a061c04081d11e9e09447e24015805a00740188007000a00d410b863f015600548ea8032802b00c400e8005002a02040e8802f055a03dc0cf86891fb900d600e801b00c6005483a80c51b61007601880070036018c068801d01ce0132018c0050036061c04081d1006200d4027801d800a006c0c3808103a2020c00e8064809f03140738fbd0596088c7734035800e00543b0801a8063001c00d8063002a00c46e59367006a36b2021c00501023f12018c007000a00540e88031014a00d467682ad01ee34b434481f0806b001400d8187010215e40e8803503aa403c3bf875b0122020c06280e704463f5a018c005003602042bc803503aa1dfc3ad8031196500d600d814b02aa040c341402f802a001c0028217005e33b2019c01b000e039c682804f19fd00be31f80aa805b18bc0194015800e001403b8107016e1d5c1bc802c800f010c01a8015005e001c5c84043802a0014061835d169100d600a8bbb006a001404081d1008603dc0324043802a00140318b91006a03445de8081055a2d743268b4900621d7c9a24035806a017c00a8005010215e40ea877f0eb600c45a44035870e061c0aa8035000a0554040818703a2403c1118fc4806b001404081d1006a088c03240358146401a00ec2510069005602d8005010215e401780db008600f46e4801d19ca01f46d8801507f901f60028081023a01f43ab80b70f360e0c1bc810e802b001404080650086016c017803d000a02042bc81d122e602b4abe811502aa032c0738083002901960518fbc803b00f402186ff012600f46e4805b005e001404084191a4a007408b877f0eb600c463f404380b600bc01e80050102010c0188c7f00c70014040857901b5010e391805b005e001404085790eaa445408981d500be032a019c29320fe028c03240159e9e1c8c3ee8032800b018c02d8005002a023457b83e129262c1200ac03d1b72001438283f706be0904445872300aa1f1c3b580e70266040a002ce070086005400280150142022400a80df048236e2050c0a100c602bc67b81870dfe00740798db91b3210040a995550f8d036e1af8f32815f018c0508cf703a204246dc81d706be10043e1911503a6017c07380a3222203ac195905680bf052c08140438086017c70340a1802a02265d3805b005d017e6dc806303a2017a031c015174d017e02d805f00c600ba021c0151c0e00160028ba6802b0284044800701a2010c004814b002a1dc43b5802f025e37e200ac015015d010e0738df90112010c0278dfc815f37e40578cf68113005415b40218c5e0082032c29320d501366df804f00a9005600a804d011201941f0835f01b5)) (q (ReplayFast.packedGroup 5 0x1c1b281872ace46e41018014802f0024042801d030e001c1e382130012559c9018017055a08dc00a40178012061c3298007078e084cab39203002e08e407c8015247203d200bc0050002082412d866d1f163c5c0c68fa28013005c07392d70002002428581f6802f039c00b862f020a258a00bc0070472039c0418001067618bc7c0808305260c045a28caf029e3272005c0e70029000600280011876001c00b8239003e0914005941f00460374012802706c2187c07790c0804f00140008bd4804b00147ff90f10c3e04b2011c01f004e000400b80071c56005200fc187026a001c01d803d0281005e0138007003e1b8434e80170046216c6934023800e007c00b86e10002061c03392fb01e207ea00bd3e1002d007e0008187004e01fc0038001004e005402280230c6201e4068809c802f18c496c83cd01a2050a00ac759000a0852005c00500022cb49b38c4680030114003800b02c2003c0068187000e08bc934883500160d641678161001e0144014809d055a0d2400080ef01f5002e0038203045e05840c3800b013220d4073802924da49a402982ad069200046364013800e0584007866d0029002e003822f001e47dc0b08187106a002c3368013002b227412c8f988027001c11781870132080c10e883507da02d407881fb01ce234a005c00b000e08bc15682e28023001c0b0800f1b0e361401f80b90c962dbc1038b37268a447417a4007800a001c01280111876004c00a800506be10043e2911b24b22cbc00b800506be10043e3876b01d22f4a00ac011009d004e00280111876009400380dd182a00141af80130aaa005405e8c03080204a401787c5100239c407380ca802b00145908749165d004e0028013188e1d246c24013800a0d7c2008861005e1f143e3879b0f5a200488d876b0e82496437c890f1806186430d812908c20bdc1d982df032e0af415f8cd7006e01c43e887db0e5a1cbc39e91d30c8a02ea008c011002600943368121004a0362009c013002a01cc04240158026009406287230529004e008800716ba0054009835f003e09ac5d6401f800e00945de4015804a001c5c68ba917720d7cad5954e802300940088187006200b2008c025000e0044015835f00662ee45d5801501ce007a019c033172a2ea4ad58eee806756ac92c402b804a001c0088b8d170e2e0c5c786b30c960bd4439884f0ec62cea00ac011036e0094003801507e203940f3802b0c62569c89683cf058600e401992ab06424704a1e91f7006a011c93d403596762d1459e8057168d00ce00881870ca650f2015c0e502960fc405a8011030e00ac1e782c300660c8401c803524ad) (q (ReplayFast.packedGroup 4 0xa6c158400d800e05840048245010a004c13f82810096069c00680108027001c0048085045e05841229495002a102c00e800d0025005600080070012084c0518040801f001c00293e5040608bc0b081b70012061c1e3836503f60b0c15584f1019a00e413294c0800b001461d800700120914000800f002a005c5968b21163a187c35c806f1e561a047944017800a005400480011e4a020c03780e7178219ac5e64015800a001c004824501d9003e00b800707d2002400083c71c560d9416182ab002a569caac83330032003ca61806f1c760a7a00ac015000d005e0038361002e00141ac83611781005e007801581a21a82007c005000e002461d8245163a4d9c5e94009805e039c003800901a2003c00f8021000e0024007801f002a03d40ff82c306ca005c1e380d1030e559c8c7920305fe349c9fe8327255100861e383a700c2039c00a8365046a03d200fc007030e00f404d400f800e061c007809b000e080c117800f030e007ca2091cc803f001c1018187021a08bc036801f03020b0c1b283c70012034415680cd034a05ac38086dd0031007e073800704060434117806d001e00240008187003e226c010862f0a160402010c007030e06040598020803f001c0078187013500260c380090136005e01e80068013001c01e8009002e) (ReplayFast.packedGroup 3 0xd8007000a058401780e70d06000400482450dc2000c26e83310daa01646ce40058002002c0174001801e001c00283e9016a4f94101822f02c206dc0c3800d00220f241568001081a095406a80a7075d0006000834f00250046003800502c2003c31880090002004400a83591b0a361c00b8f4b031e3fb200bc0070012091410380a500b900563188007001209148278207038a3f9413480a5013d004e3188007001209142dd80b11fd9004600383e9016a4f94101822f036e061c206840904aa035492682b0801b003c003800507d202d410193e5045e06dc0c38061001a102412a83af0246)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31174 : (runProg 6 (evenMask 217) (s31174,get4 s31174 0) p31174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31174 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R (R Z7294 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z907,(R Z4753 u72 72),Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5243 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2602 113),(R Z5830 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z158,(R (R Z3988 u72 72) u84 84),(R (R Z7481 u16 16) u80 80),Z158⟩,⟨(R u88 Z1134 88),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1862 108),(R Z5377 u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2813 u63 63),(R (R Z6299 u16 16) u80 80),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4210,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1356,(R Z5022 u106 106),Z1356,Z1356⟩,⟨(R u108 Z2219 108),Z5494,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6628 u40 40) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z562,Z4518,Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R Z5137 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5646 u63 63) u127 127),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3465,(R Z6873 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7393,(R u65 Z31 65)⟩,⟨Z980,(R (R Z4777 u72 72) u106 106),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5279,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z5862 u63 63) u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z4051,(R Z7565 u64 64),(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),(R (R Z4899 u72 72) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1948 u40 40),(R (R (R (R Z5402 u63 63) u84 84) u106 106) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2928 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,(R Z4262 u84 84),Z466,Z466⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),Z5537,(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6742,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4619 u63 63) u127 127),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1492 93),(R Z5166 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R Z5698 u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3533,(R Z6984 u40 40),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z4806 u72 72) u106 106),Z1005,Z1005⟩,⟨Z1783,(R Z5303 u120 120),Z1783,Z1783⟩,⟨Z2736,(R Z6000 u40 40),Z2736,Z2736⟩⟩,⟨⟨Z282,(R Z4107 u120 120),Z7720,Z282⟩,⟨(R u29 Z1273 29),(R Z4939 u84 84),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1974,Z5434,Z1974,Z1974⟩,⟨Z2990,(R Z6400 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u106 106),(R Z4342 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1417 60),(R (R Z5081 u84 84) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),(R (R Z5580 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R (R Z6783 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4670 u63 63) u106 106) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5195 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z5738,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R (R Z7078 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u1 Z103 1)⟩,⟨Z1091,(R Z4833 u72 72),Z1091,Z1091⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5342 u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2778,Z6136,Z2778,Z2778⟩⟩,⟨⟨Z309,Z4155,(R Z7805 u40 40),Z309⟩,⟨Z1335,Z4973,Z1335,Z1335⟩,⟨(R Z2133 u106 106),Z5458,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6524,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z541,(R Z4442 u106 106),Z541,Z541⟩,⟨(R u60 Z1433 60),Z5104,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z5623,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,Z6813,Z3417,Z3417⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4732 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z5216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R Z5797 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,(R Z7180 u40 40),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R (R Z7301 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z930 u84 84),(R (R Z4761 u72 72) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u88 Z1643 88),Z5253,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2612 113),(R (R Z5839 u106 106) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,(R Z4001 u72 72),(R (R Z7486 u16 16) u80 80),Z164⟩,⟨Z1138,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1138,Z1138⟩,⟨Z1871,(R Z5385 u84 84),Z1871,Z1871⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6310 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4224 u103 103),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1360,(R Z5034 u103 103),Z1360,Z1360⟩,⟨(R u108 Z2223 108),Z5501,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3180 u64 64),(R Z6672 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z567,(R (R Z4551 u63 63) u127 127),Z567,Z567⟩,⟨(R u29 Z1477 29),Z5142,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5655 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3495,Z6911,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),(R (R Z4787 u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,(R (R Z5285 u103 103) u106 106),Z1736,Z1736⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z5871 u63 63) u120 120) u127 127),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4064,Z7585,(R u65 Z233 65)⟩,⟨Z1186,Z4906,Z1186,Z1186⟩,⟨Z1954,(R (R Z5408 u84 84) u120 120),Z1954,Z1954⟩,⟨(R u60 Z2947 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z475,(R Z4305 u84 84),Z475,Z475⟩,⟨Z1403,(R Z5066 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z5550 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6758,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4643 u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1496 93),(R (R Z5174 u106 106) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R (R Z5707 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3543,(R Z7030 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R (R Z7438 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z1015 u24 24),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1801,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1801,Z1801⟩,⟨Z2746,Z6016,Z2746,Z2746⟩⟩,⟨⟨Z292,(R (R Z4119 u63 63) u127 127),(R Z7731 u64 64),Z292⟩,⟨(R u93 Z1292 93),(R Z4943 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1998 u40 40),(R Z5439 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6426,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4366 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1421,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1421,Z1421⟩,⟨(R u109 Z2328 109),Z5587,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R (R Z6788 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4690 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7089,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4841 u72 72) u103 103),Z1114,Z1114⟩,⟨Z1848,(R Z5347 u84 84),Z1848,Z1848⟩,⟨(R Z2782 u120 120),Z6184,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z320,(R Z4164 u106 106),(R Z7813 u40 40),Z320⟩,⟨Z1342,Z4980,Z1342,Z1342⟩,⟨(R Z2158 u44 44),Z5475,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3054 60),Z6560,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z546,Z4464,Z546,Z546⟩,⟨Z1445,Z5117,Z1445,Z1445⟩,⟨(R u109 Z2364 109),(R Z5627 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3433,Z6834,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4736 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R (R Z5806 u63 63) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3654,(R (R Z7196 u16 16) u80 80),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,Z7318,(R u65 Z23 65)⟩,⟨Z934,(R (R Z4768 u72 72) u84 84),Z934,Z934⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨(R u113 Z2616 113),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4032 u72 72),Z7495,(R (R Z188 u72 72) u84 84)⟩,⟨Z1167,(R (R Z4884 u72 72) u106 106),Z1167,Z1167⟩,⟨(R u109 Z1906 109),(R (R Z5391 u84 84) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z6315 u16 16) u80 80),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5046 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2241,Z5516,Z2241,Z2241⟩,⟨Z3195,(R Z6712 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4563 u106 106),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2466 108),(R (R Z5662 u63 63) u127 127),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3505,(R (R Z6935 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z991,(R (R (R Z4795 u72 72) u84 84) u120 120),Z991,Z991⟩,⟨Z1757,(R Z5290 u103 103),Z1757,Z1757⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5972 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z250,Z4083,Z7618,Z250⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z4916,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1962,(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),Z1962,Z1962⟩,⟨(R u60 Z2957 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z486,(R (R (R Z4312 u63 63) u84 84) u127 127),Z486,Z486⟩,⟨Z1408,(R (R Z5072 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z5560 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z6768,Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R (R Z5182 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R Z5724 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,Z7062,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R Z7442 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u29 Z1051 29),(R Z4821 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,(R (R Z5320 u84 84) u106 106),Z1815,Z1815⟩,⟨Z2754,(R Z6028 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),(R Z4128 u84 84),(R Z7742 u40 40),(R Z296 u72 72)⟩,⟨Z1321,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1321,Z1321⟩,⟨Z2067,Z5445,Z2067,Z2067⟩,⟨(R u60 Z3003 60),(R Z6448 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z517,Z4386,Z517,Z517⟩,⟨Z1425,(R Z5094 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z5603,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3363,Z6793,Z3363,Z3363⟩⟩,⟨⟨Z724,(R (R Z4707 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,Z7125,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z127 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1853 108),(R (R Z5355 u84 84) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2786 u120 120),Z6244,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4183,(R Z7841 u64 64),(R Z347 u72 72)⟩,⟨Z1347,(R Z4994 u103 103),Z1347,Z1347⟩,⟨(R Z2162 u44 44),(R Z5482 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6580,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z554,Z4470,Z554,Z554⟩,⟨(R Z1462 u124 124),Z5122,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2384 45),(R (R Z5634 u106 106) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3454,(R Z6840 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4742 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3674,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7352 u64 64),(R u65 Z27 65)⟩,⟨Z959,(R Z4773 u72 72),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5273 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2633 60),(R Z5853 u120 120),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7517,(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1175 88),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,(R (R Z5397 u84 84) u106 106),Z1943,Z1943⟩,⟨(R u49 Z2908 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z459,(R (R Z4252 u63 63) u127 127),Z459,Z459⟩,⟨Z1388,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1388,Z1388⟩,⟨(R u108 Z2286 108),Z5527,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3207,Z6732,Z3207,Z3207⟩⟩,⟨⟨Z593,(R Z4595 u106 106),Z593,Z593⟩,⟨(R u93 Z1488 93),Z5160,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2473 108),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3525,(R (R Z6941 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R (R Z7417 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z998,(R Z4800 u72 72),Z998,Z998⟩,⟨(R Z1762 u106 106),(R Z5296 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2714 113),Z5980,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z262,(R Z4092 u103 103),(R Z7706 u40 40),Z262⟩,⟨Z1254,Z4924,Z1254,Z1254⟩,⟨Z1969,(R Z5424 u106 106),Z1969,Z1969⟩,⟨(R u60 Z2962 60),Z6378,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z497,Z4331,Z497,Z497⟩,⟨Z1412,(R Z5076 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,(R Z6778 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4666 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5188 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3581,(R (R Z7072 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,(R (R Z7447 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R Z4828 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1822,Z1822⟩,⟨Z2768,Z6080,Z2768,Z2768⟩⟩,⟨⟨Z302,Z4142,(R Z7774 u40 40),Z302⟩,⟨Z1328,Z4961,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z5452,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3025 u63 63),(R Z6504 u40 40),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z531,(R (R Z4419 u63 63) u127 127),Z531,Z531⟩,⟨(R u60 Z1429 60),(R Z5098 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2336 45),Z5615,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3394,(R Z6805 u64 64),Z3394,Z3394⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),Z5212,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,Z7164,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R (R Z7475 u16 16) u80 80),Z139⟩,⟨(R u88 Z1125 88),(R (R Z4855 u72 72) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1858 108),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2793,Z6287,Z2793,Z2793⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4194,(R Z7851 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1351,Z5007,Z1351,Z1351⟩,⟨(R Z2210 u44 44),(R Z5488 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6612 u40 40),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z558,Z4506,Z558,Z558⟩,⟨(R u29 Z1468 29),Z5127,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),(R Z5639 u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3460,(R Z6857 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z894,(R Z4749 u72 72),Z894,Z894⟩,⟨(R (R Z1627 u16 16) u24 24),Z5237,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,(R Z7266 u40 40),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R (R Z7296 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z908,(R Z4755 u72 72),Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5245,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2603 113),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z159,(R Z3989 u72 72),(R (R (R Z7482 u16 16) u64 64) u80 80),Z159⟩,⟨(R u88 Z1135 88),(R (R Z4869 u72 72) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,(R (R Z5378 u84 84) u120 120),Z1863,Z1863⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6300 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4215,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1357,(R (R Z5028 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u108 Z2220 108),(R Z5495 u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6656,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z563,(R Z4522 u103 103),Z563,Z563⟩,⟨(R u29 Z1474 29),Z5139,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z5648 u120 120),Z2435,Z2435⟩,⟨Z3467,(R Z6882 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7395,(R u65 Z32 65)⟩,⟨Z981,(R Z4779 u72 72),Z981,Z981⟩,⟨Z1712,(R Z5281 u120 120),Z1712,Z1712⟩,⟨(R u60 Z2648 60),(R Z5864 u120 120),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4052,(R Z7580 u40 40),(R u65 Z226 65)⟩,⟨(R u88 Z1181 88),(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1950 u40 40),(R Z5403 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2933 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z469,(R Z4270 u84 84),Z469,Z469⟩,⟨Z1395,Z5062,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6745,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4620 u63 63) u127 127),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1493 93),(R (R Z5168 u103 103) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2502 49),Z5700,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3534,Z6987,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R (R Z7434 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1009,(R Z4808 u72 72),Z1009,Z1009⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨Z2737,Z6006,Z2737,Z2737⟩⟩,⟨⟨Z283,Z4115,(R Z7722 u64 64),Z283⟩,⟨(R u93 Z1281 93),(R Z4940 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z5435 u103 103),Z1975,Z1975⟩,⟨(R (R Z2993 u106 106) u124 124),Z6406,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4356 u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1418,(R Z5083 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2322 109),(R Z5582 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R (R Z6784 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4671 u63 63) u106 106) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5196 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R (R Z5742 u63 63) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R Z7080 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R Z7455 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1095,(R Z4836 u72 72),Z1095,Z1095⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5344 u84 84) u103 103),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2779,Z6148,Z2779,Z2779⟩⟩,⟨⟨Z310,(R Z4158 u103 103),(R Z7806 u40 40),Z310⟩,⟨Z1336,Z4974,Z1336,Z1336⟩,⟨Z2145,Z5462,Z2145,Z2145⟩,⟨(R Z3049 u124 124),(R Z6532 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z543,(R Z4444 u106 106),Z543,Z543⟩,⟨Z1434,(R Z5108 u106 106),Z1434,Z1434⟩,⟨(R u109 Z2358 109),(R (R Z5624 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,(R Z6817 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z773 u80 80),(R Z4733 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z5217,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),(R Z5800 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,(R Z7187 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7304 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z931 u84 84),(R (R Z4764 u72 72) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u88 Z1647 88),(R (R Z5257 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2613 113),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,(R Z4014 u72 72),(R (R (R Z7487 u16 16) u64 64) u80 80),Z165⟩,⟨Z1140,(R (R (R Z4876 u72 72) u103 103) u106 106),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z5388 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6311 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4226 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1365,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1365,Z1365⟩,⟨(R u108 Z2224 108),(R (R Z5502 u63 63) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3181 u64 64),(R Z6688 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z568,(R (R Z4552 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 Z1480 29),Z5143,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5656 u106 106),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3496,Z6927,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7405 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),(R (R Z4790 u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,(R Z5286 u103 103),Z1737,Z1737⟩,⟨(R (R Z2677 u84 84) u120 120),Z5960,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z244,Z4070,Z7586,Z244⟩,⟨Z1200,Z4907,Z1200,Z1200⟩,⟨Z1956,(R Z5410 u84 84),Z1956,Z1956⟩,⟨(R u60 Z2950 60),(R (R Z6343 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z477,(R Z4306 u84 84),Z477,Z477⟩,⟨Z1404,Z5068,Z1404,Z1404⟩,⟨(R u45 Z2302 45),(R Z5552 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6761,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4645 u63 63) u103 103) u127 127),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1497 93),(R Z5176 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z5716 u63 63) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3563,(R (R Z7053 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R (R Z7439 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1042,(R Z4814 u72 72),Z1042,Z1042⟩,⟨(R Z1812 u103 103),(R (R Z5312 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2748,Z6020,Z2748,Z2748⟩⟩,⟨⟨Z293,(R (R Z4120 u63 63) u127 127),(R Z7732 u64 64),Z293⟩,⟨(R u93 Z1293 93),(R (R Z4945 u84 84) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1999 u40 40),Z5441,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6428,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4367 u63 63) u127 127),Z512,Z512⟩,⟨(R u60 Z1422 60),Z5089,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2329,Z5593,Z2329,Z2329⟩,⟨Z3351,(R (R Z6790 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4691 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5201 u84 84) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R (R Z5752 u63 63) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R Z7106 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),(R (R Z4842 u72 72) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1849 108),(R Z5350 u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2783 u120 120),Z6212,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z323,(R Z4174 u120 120),(R (R Z7816 u40 40) u64 64),Z323⟩,⟨Z1343,Z4986,Z1343,Z1343⟩,⟨(R Z2159 u44 44),Z5476,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3056 60),Z6564,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,(R (R Z4466 u63 63) u127 127),Z548,Z548⟩,⟨Z1451,Z5118,Z1451,Z1451⟩,⟨(R u109 Z2365 109),(R Z5630 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3434,Z6836,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4737 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5224,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R Z5807 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3656,(R (R Z7197 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7330,(R u65 Z24 65)⟩,⟨Z936,(R Z4769 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5266,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z5848 u106 106) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4036 u72 72) u120 120),Z7496,(R Z189 u72 72)⟩,⟨(R Z1171 u24 24),(R (R (R Z4885 u72 72) u106 106) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5392 u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6316 u16 16) u80 80),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4249 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z5047 u120 120),Z1380,Z1380⟩,⟨(R u108 Z2273 108),(R (R Z5520 u63 63) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3197,Z6714,Z3197,Z3197⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4583,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2467 108),(R (R Z5671 u63 63) u127 127),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3506,(R (R Z6937 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R (R Z7412 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z992,(R (R Z4797 u72 72) u84 84),Z992,Z992⟩,⟨(R Z1759 u106 106),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2682 49),Z5974,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z251,Z4086,(R Z7622 u64 64),Z251⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4917 u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1963,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1963,Z1963⟩,⟨(R u60 Z2958 60),Z6350,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z488,Z4318,Z488,Z488⟩,⟨Z1409,(R Z5073 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z5561 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R Z6771 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4656 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5183 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R (R Z7068 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),(R Z4824 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),(R Z5321 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2755,(R (R Z6042 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨(R Z297 u72 72),Z4130,(R (R Z7747 u40 40) u64 64),(R Z297 u72 72)⟩,⟨Z1322,Z4956,Z1322,Z1322⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5446 u103 103),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3008 60),Z6496,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z518,(R Z4408 u120 120),Z518,Z518⟩,⟨(R u60 Z1426 60),(R Z5095 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z5606,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,Z6795,Z3385,Z3385⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4708 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5206 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R (R Z5778 u63 63) u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R Z7146 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),(R (R Z4851 u72 72) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1855 108),(R Z5358 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2787,Z6256,Z2787,Z2787⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4186 u63 63) u127 127),(R Z7842 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z4997,Z1348,Z1348⟩,⟨Z2189,(R Z5483 u103 103),Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6600 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z555,(R Z4482 u103 103),Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5123 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2386 45),(R Z5636 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,(R Z6847 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4743 u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5231 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),(R (R Z5816 u63 63) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3675,(R Z7240 u40 40),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7371 u40 40),(R u65 Z28 65)⟩,⟨Z960,(R Z4774 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5275,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2639 60),Z5855,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z4047 u63 63) u72 72) u127 127),Z7519,(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1177 88),(R (R Z4894 u72 72) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1945 u40 40),(R (R Z5398 u84 84) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2916,(R (R Z6328 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z460,(R Z4254 u84 84),Z460,Z460⟩,⟨Z1389,(R (R Z5056 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R Z5531 u63 63) u127 127),(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨Z3208,(R (R Z6733 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z594,(R Z4608 u120 120),Z594,Z594⟩,⟨(R u93 Z1489 93),Z5163,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,(R Z5688 u106 106),Z2475,Z2475⟩,⟨Z3528,(R (R Z6942 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R (R Z7419 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z999,(R Z4801 u72 72),Z999,Z999⟩,⟨(R Z1763 u106 106),(R (R (R Z5297 u63 63) u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2726 113),Z5986,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z263,(R Z4094 u106 106),(R Z7708 u40 40),Z263⟩,⟨(R u29 Z1255 29),Z4931,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5427 u120 120),Z1971,Z1971⟩,⟨Z2963,Z6380,Z2963,Z2963⟩⟩,⟨⟨Z499,Z4334,Z499,Z499⟩,⟨Z1413,(R Z5077 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,(R (R Z6779 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4667 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z5732 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R (R Z7073 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R (R Z7450 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R Z4829 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R (R Z5332 u84 84) u103 103),Z1828,Z1828⟩,⟨Z2769,(R (R Z6110 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z305,Z4146,(R (R Z7775 u40 40) u64 64),Z305⟩,⟨Z1329,Z4964,Z1329,Z1329⟩,⟨(R u45 Z2089 45),(R (R Z5453 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3045,Z6510,Z3045,Z3045⟩⟩,⟨⟨Z532,(R (R Z4420 u63 63) u127 127),Z532,Z532⟩,⟨Z1430,Z5100,Z1430,Z1430⟩,⟨(R u45 Z2337 45),(R (R Z5616 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3395,Z6807,Z3395,Z3395⟩⟩,⟨⟨Z750,(R (R (R Z4720 u63 63) u120 120) u127 127),Z750,Z750⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z5788 u63 63) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,Z7167,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z3946 u106 106),(R (R Z7476 u16 16) u80 80),Z141⟩,⟨Z1127,(R Z4857 u72 72),Z1127,Z1127⟩,⟨(R u108 Z1859 108),(R Z5368 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2794,(R (R Z6294 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R Z352 u103 103),Z4200,(R Z7852 u64 64),(R Z352 u103 103)⟩,⟨Z1353,(R (R Z5011 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2211 u44 44),(R Z5489 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6620 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z559,(R (R Z4510 u63 63) u127 127),Z559,Z559⟩,⟨(R u29 Z1470 29),(R Z5130 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),(R (R Z5642 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,(R Z6861 u40 40),Z3462,Z3462⟩⟩,⟨⟨Z900,(R (R (R Z4750 u63 63) u72 72) u127 127),Z900,Z900⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5239 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z5824 u103 103) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3684,Z7280,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R (R Z7298 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z926,(R Z4757 u72 72),Z926,Z926⟩,⟨(R u88 Z1637 88),(R (R Z5246 u63 63) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z160,(R Z3992 u72 72),(R (R Z7484 u16 16) u80 80),Z160⟩,⟨(R u88 Z1136 88),(R (R Z4872 u72 72) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z1864 108),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6306 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4218,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1358,(R (R Z5029 u103 103) u106 106),Z1358,Z1358⟩,⟨(R u108 Z2221 108),(R (R Z5498 u63 63) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3158,Z6660,Z3158,Z3158⟩⟩,⟨⟨Z564,(R Z4538 u120 120),Z564,Z564⟩,⟨(R u29 Z1475 29),(R Z5140 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z5649 u63 63) u120 120) u127 127),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3488,(R (R Z6886 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R (R Z7398 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z982,(R Z4782 u72 72),Z982,Z982⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨Z2651,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z227 65),Z4055,Z7582,(R u65 Z227 65)⟩,⟨(R u88 Z1182 88),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1951,(R (R Z5404 u84 84) u120 120),Z1951,Z1951⟩,⟨(R u113 Z2934 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,(R Z4296 u84 84),Z471,Z471⟩,⟨Z1400,Z5064,Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R (R Z5541 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6749 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R (R Z4624 u103 103) u106 106),Z605,Z605⟩,⟨(R u93 Z1494 93),(R Z5170 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R (R Z5701 u63 63) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,(R Z7011 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R (R Z7435 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z1010 u24 24),(R (R Z4809 u72 72) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1789,(R (R Z5306 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2738,Z6008,Z2738,Z2738⟩⟩,⟨⟨Z290,(R (R Z4117 u63 63) u127 127),Z7724,Z290⟩,⟨(R u93 Z1286 93),(R Z4941 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z5436 u106 106),Z1976,Z1976⟩,⟨(R Z2994 u124 124),Z6412,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4362,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1419,(R (R Z5084 u84 84) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R (R (R Z6785 u16 16) u40 40) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4672 u63 63) u106 106) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5197 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,Z5745,Z2522,Z2522⟩,⟨Z3615,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R (R Z7458 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1102,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1102,Z1102⟩,⟨(R u108 Z1846 108),(R (R Z5345 u84 84) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2780,Z6155,Z2780,Z2780⟩⟩,⟨⟨Z315,(R Z4162 u106 106),(R (R Z7807 u40 40) u64 64),Z315⟩,⟨Z1337,(R (R Z4978 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2156,(R (R Z5463 u63 63) u127 127),Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6540 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z544,Z4452,Z544,Z544⟩,⟨Z1440,Z5109,Z1440,Z1440⟩,⟨(R u109 Z2359 109),(R (R Z5625 u103 103) u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3428,(R Z6831 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R Z774 u80 80),(R Z4734 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5218 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3652,(R (R Z7191 u16 16) u80 80),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R (R Z7305 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z932 u84 84),(R Z4766 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u88 Z1650 88),Z5259,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2614 113),(R (R Z5843 u106 106) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z176,(R (R Z4022 u72 72) u106 106),(R (R (R Z7488 u16 16) u64 64) u80 80),Z176⟩,⟨Z1146,(R (R Z4881 u72 72) u103 103),Z1146,Z1146⟩,⟨(R u45 Z1885 45),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6312 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4240 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z5038 u106 106) u120 120),Z1368,Z1368⟩,⟨(R u108 Z2225 108),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3182 u64 64),(R Z6700 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z573,Z4555,Z573,Z573⟩,⟨(R u29 Z1481 29),(R Z5144 u120 120),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5658,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3498,(R (R Z6932 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7408 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4792 u72 72) u84 84) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R Z5287 u103 103),Z1750,Z1750⟩,⟨(R (R Z2678 u84 84) u124 124),Z5968,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z4074,(R Z7587 u64 64),Z247⟩,⟨(R u88 Z1229 88),Z4912,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1957,Z1957⟩,⟨Z2952,(R (R Z6344 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z478,(R (R (R Z4309 u63 63) u84 84) u127 127),Z478,Z478⟩,⟨Z1406,(R Z5069 u120 120),Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R (R Z5558 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3317,(R Z6763 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R Z5718 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,Z7057,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3828,(R (R Z7440 u16 16) u80 80),Z87⟩,⟨(R u29 Z1044 29),(R Z4816 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),(R Z5315 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2749,Z6024,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),Z4122,(R Z7733 u40 40),(R Z294 u72 72)⟩,⟨Z1304,(R Z4947 u84 84),Z1304,Z1304⟩,⟨(R Z2001 u40 40),(R (R Z5442 u63 63) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2999,Z6432,Z2999,Z2999⟩⟩,⟨⟨Z513,(R (R Z4368 u63 63) u127 127),Z513,Z513⟩,⟨(R u60 Z1423 60),Z5090,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2330 45),(R (R Z5597 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R (R Z6791 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4692 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5202 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R (R Z5760 u63 63) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z7120 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),(R Z4844 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1851,Z1851⟩,⟨(R Z2784 u120 120),(R Z6232 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z340,(R Z4175 u120 120),(R (R Z7817 u40 40) u64 64),Z340⟩,⟨Z1344,(R (R Z4990 u63 63) u127 127),Z1344,Z1344⟩,⟨(R Z2160 u44 44),(R (R Z5480 u63 63) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3061 60),(R Z6568 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z550,(R (R Z4467 u63 63) u127 127),Z550,Z550⟩,⟨(R Z1460 u84 84),(R Z5119 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2382,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2382,Z2382⟩,⟨Z3451,Z6837,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4738 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5225,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z5809,Z2575,Z2575⟩,⟨Z3658,(R (R Z7199 u16 16) u80 80),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R Z7345 u40 40),(R u65 Z25 65)⟩,⟨Z941,(R Z4771 u72 72),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5267 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),Z2626,Z2626⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4042 u72 72),(R Z7500 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1172 u24 24),(R (R Z4887 u72 72) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R (R Z5395 u84 84) u103 103),Z1924,Z1924⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z6318 u16 16) u40 40) u80 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨(R u108 Z2275 108),Z5523,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3205,(R (R Z6716 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4587 u63 63) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5158 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2469,Z5678,Z2469,Z2469⟩,⟨Z3512,(R (R (R Z6938 u16 16) u40 40) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R (R Z7414 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z993,(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),Z993,Z993⟩,⟨(R Z1760 u106 106),(R Z5293 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2708 113),Z5976,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z258,Z4087,(R Z7689 u40 40),Z258⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z4919,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1966,Z5420,Z1966,Z1966⟩,⟨(R u60 Z2959 60),Z6352,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z491,Z4322,Z491,Z491⟩,⟨Z1410,(R Z5074 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z5562 u103 103) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z6776,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4659 u106 106) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5185,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z5726 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,(R (R Z7069 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R (R Z7444 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1065,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1065,Z1065⟩,⟨Z1818,(R Z5322 u84 84),Z1818,Z1818⟩,⟨Z2757,(R (R Z6044 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z299 u72 72),Z4134,(R Z7758 u64 64),(R Z299 u72 72)⟩,⟨Z1323,Z4957,Z1323,Z1323⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5447 u106 106),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3009 60),Z6500,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z519,(R (R Z4417 u63 63) u127 127),Z519,Z519⟩,⟨Z1427,Z5096,Z1427,Z1427⟩,⟨(R u45 Z2334 45),(R (R Z5607 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,Z6800,Z3392,Z3392⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4717 u63 63) u120 120) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R Z5779 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R Z7148 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1122 88),(R (R Z4852 u72 72) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1856,(R (R Z5359 u84 84) u120 120),Z1856,Z1856⟩,⟨Z2790,Z6260,Z2790,Z2790⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4187 u63 63) u127 127),(R Z7847 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R (R Z5001 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2204,(R Z5486 u103 103),Z2204,Z2204⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6606 u40 40),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4486 u106 106),Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),Z5125,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2393 45),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3456,(R Z6848 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4744 u72 72) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u127 127),Z5233,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2586 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3677,Z7245,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R Z7375 u40 40),(R u65 Z29 65)⟩,⟨Z962,(R Z4775 u72 72),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5276 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),(R (R Z5856 u63 63) u127 127),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7556 u64 64),(R u1 Z195 1)⟩,⟨(R u88 Z1178 88),(R Z4896 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1946 u40 40),(R (R (R Z5399 u84 84) u106 106) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2921 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z463,(R Z4256 u84 84),Z463,Z463⟩,⟨Z1391,(R Z5057 u84 84),Z1391,Z1391⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z5533,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,⟨Z3209,Z6734,Z3209,Z3209⟩⟩,⟨⟨(R u108 Z595 108),Z4615,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1490 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2478 108),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3530,(R (R Z6944 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R (R Z7420 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1003,(R Z4802 u72 72),Z1003,Z1003⟩,⟨Z1770,(R Z5299 u120 120),Z1770,Z1770⟩,⟨Z2731,Z5988,Z2731,Z2731⟩⟩,⟨⟨Z267,(R Z4095 u106 106),(R (R Z7711 u40 40) u64 64),Z267⟩,⟨(R u29 Z1260 29),(R (R Z4936 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z5429,Z1972,Z1972⟩,⟨Z2965,Z6384,Z2965,Z2965⟩⟩,⟨⟨Z502,Z4336,Z502,Z502⟩,⟨Z1414,(R Z5079 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R Z5576 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,(R (R Z6780 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4668 u106 106),Z671,Z671⟩,⟨(R u29 Z1506 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R Z5736 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3856,(R (R Z7451 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z4830 u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1834,Z1834⟩,⟨Z2770,(R (R Z6112 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z306,Z4151,(R Z7786 u64 64),Z306⟩,⟨Z1330,(R (R Z4965 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u45 Z2090 45),(R Z5456 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6512,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z536,Z4422,Z536,Z536⟩,⟨(R u60 Z1431 60),(R (R Z5101 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2338 45),Z5620,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3397,(R Z6810 u40 40),Z3397,Z3397⟩⟩,⟨⟨Z767,(R (R Z4730 u63 63) u127 127),Z767,Z767⟩,⟨(R u29 Z1554 29),(R Z5214 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3642,(R Z7169 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z146,(R Z3976 u72 72),(R (R Z7477 u16 16) u80 80),Z146⟩,⟨(R u88 Z1132 88),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,(R Z5371 u84 84),Z1860,Z1860⟩,⟨Z2797,(R (R Z6296 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z354,Z4202,Z354,Z354⟩,⟨Z1354,(R Z5014 u106 106),Z1354,Z1354⟩,⟨(R Z2212 u44 44),(R Z5492 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6624 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z560,(R (R Z4511 u63 63) u127 127),Z560,Z560⟩,⟨(R u29 Z1471 29),(R Z5131 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R Z5643 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,(R (R Z6862 u40 40) u64 64),Z3463,Z3463⟩⟩,⟨⟨Z901,(R Z4751 u72 72),Z901,Z901⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5240 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3688,(R Z7286 u64 64),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u1 Z18 1)⟩,⟨Z927,(R (R Z4760 u72 72) u103 103),Z927,Z927⟩,⟨(R u88 Z1641 88),Z5247,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2605 113),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z161,(R Z3996 u72 72),(R (R (R Z7485 u16 16) u64 64) u80 80),Z161⟩,⟨(R u88 Z1137 88),(R Z4874 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1867,(R Z5384 u84 84),Z1867,Z1867⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6308 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4222 u103 103),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1359,(R Z5030 u103 103),Z1359,Z1359⟩,⟨(R u108 Z2222 108),(R Z5499 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3179 u64 64),Z6668,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4550 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1476 29),(R Z5141 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z5652 u63 63) u127 127),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3489,Z6906,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R (R Z7400 u16 16) u80 80),Z35⟩,⟨(R Z983 u84 84),(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,(R (R Z5284 u63 63) u127 127),Z1735,Z1735⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z5868 u63 63) u127 127),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,Z7583,(R u65 Z232 65)⟩,⟨(R u88 Z1184 88),(R Z4905 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1953,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1953,Z1953⟩,⟨Z2946,(R (R Z6340 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z472,(R (R Z4300 u84 84) u120 120),Z472,Z472⟩,⟨Z1401,(R Z5065 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R Z5543 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6756 u40 40),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4627 u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1495 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3542,(R Z7026 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z69 65)⟩,⟨(R Z1014 u24 24),(R Z4811 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1799,(R Z5308 u120 120),Z1799,Z1799⟩,⟨Z2745,Z6012,Z2745,Z2745⟩⟩,⟨⟨Z291,(R (R Z4118 u63 63) u127 127),(R Z7726 u64 64),Z291⟩,⟨(R u93 Z1287 93),(R Z4942 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z5438,Z1996,Z1996⟩,⟨(R (R Z2995 u106 106) u124 124),Z6416,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4363,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1420 60),(R Z5086 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),(R (R Z5586 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R (R Z6787 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4689 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5198 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z5746 u63 63) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,Z7084,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R (R Z7459 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1105,(R Z4838 u72 72),Z1105,Z1105⟩,⟨Z1847,(R Z5346 u84 84),Z1847,Z1847⟩,⟨(R Z2781 u120 120),(R Z6168 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z318,(R Z4163 u106 106),(R Z7809 u40 40),Z318⟩,⟨Z1341,Z4979,Z1341,Z1341⟩,⟨(R Z2157 u44 44),(R (R Z5472 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3051 u127 127),Z6548,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z545,Z4462,Z545,Z545⟩,⟨Z1442,(R (R Z5114 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2363 109),(R Z5626 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3432,Z6833,Z3432,Z3432⟩⟩,⟨⟨Z776,(R (R Z4735 u72 72) u84 84),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z5803 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3653,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4767 u63 63) u72 72) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5261 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),(R Z5845 u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z182,(R (R Z4024 u72 72) u106 106),Z7490,Z182⟩,⟨Z1148,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R (R Z5390 u84 84) u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2841,(R (R Z6314 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4245,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1369,Z1369⟩,⟨Z2235,(R (R Z5508 u63 63) u127 127),Z2235,Z2235⟩,⟨Z3183,(R Z6708 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z579,(R Z4559 u103 103),Z579,Z579⟩,⟨(R u29 Z1483 29),Z5146,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5661,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3500,(R (R Z6933 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R (R Z7409 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z988,(R (R Z4794 u72 72) u84 84),Z988,Z988⟩,⟨Z1751,(R (R Z5288 u103 103) u120 120),Z1751,Z1751⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5970 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z249,Z4078,(R Z7606 u40 40),Z249⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4913 u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1960,(R (R Z5413 u84 84) u120 120),Z1960,Z1960⟩,⟨Z2956,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z483,(R (R (R Z4310 u63 63) u84 84) u127 127),Z483,Z483⟩,⟨Z1407,Z5071,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R (R Z5559 u103 103) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3318,(R (R Z6764 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5179 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z5719,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,(R Z7060 u40 40),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7441 u16 16) u80 80),Z88⟩,⟨(R u29 Z1050 29),(R (R Z4819 u72 72) u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1814 u103 103),(R Z5316 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2750,(R Z6026 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u72 72),(R Z4126 u84 84),(R Z7740 u64 64),(R Z295 u72 72)⟩,⟨Z1307,(R Z4950 u84 84),Z1307,Z1307⟩,⟨(R Z2002 u40 40),Z5443,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z3002 60),(R Z6446 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z516,Z4374,Z516,Z516⟩,⟨Z1424,Z5091,Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R Z5601 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z722,(R (R Z4706 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1531 93),(R Z5203 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,Z7122,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z126 65)⟩,⟨(R Z1118 u24 24),(R Z4847 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1852 108),(R Z5352 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2785,(R (R Z6234 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z343,Z4182,Z7840,Z343⟩,⟨Z1345,Z4991,Z1345,Z1345⟩,⟨Z2161,(R (R Z5481 u103 103) u106 106),Z2161,Z2161⟩,⟨(R u60 Z3067 60),(R Z6572 u40 40),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z551,(R (R Z4468 u63 63) u127 127),Z551,Z551⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5120 u106 106),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),(R Z5633 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R Z6838 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4741 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),(R (R Z5810 u63 63) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3672,(R (R Z7200 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,Z7351,(R u65 Z26 65)⟩,⟨Z958,(R Z4772 u72 72),Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5270 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R (R Z5852 u63 63) u106 106) u127 127),Z2628,Z2628⟩⟩,⟨⟨(R Z191 u84 84),(R Z4044 u72 72),Z7516,(R Z191 u84 84)⟩,⟨(R Z1173 u24 24),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1930,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1930,Z1930⟩,⟨(R u49 Z2895 49),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,(R (R Z4251 u63 63) u127 127),Z455,Z455⟩,⟨Z1383,(R (R Z5050 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u108 Z2277 108),(R Z5525 u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3206,Z6726,Z3206,Z3206⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4588 u63 63) u127 127),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5159,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2472 108),(R (R Z5679 u63 63) u127 127),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3524,(R (R Z6940 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u1 Z45 1)⟩,⟨Z997,(R Z4799 u72 72),Z997,Z997⟩,⟨Z1761,(R (R Z5294 u106 106) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2713 113),Z5978,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,(R Z4091 u103 103),(R Z7697 u40 40),Z261⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R Z4920 u63 63) u127 127),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1968,(R Z5423 u103 103),Z1968,Z1968⟩,⟨(R u60 Z2961 60),Z6358,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z496,Z4326,Z496,Z496⟩,⟨Z1411,(R Z5075 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z5564 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,Z6777,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4660 u106 106) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R Z5730 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3579,(R (R Z7071 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R Z4827 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5325 u84 84),Z1821,Z1821⟩,⟨Z2759,(R Z6072 u40 40),Z2759,Z2759⟩⟩,⟨⟨Z300,Z4138,(R Z7770 u40 40),Z300⟩,⟨Z1327,(R Z4959 u106 106),Z1327,Z1327⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5449,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3019,(R Z6502 u40 40),Z3019,Z3019⟩⟩,⟨⟨Z522,(R (R Z4418 u63 63) u127 127),Z522,Z522⟩,⟨(R u60 Z1428 60),Z5097,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2335 45),(R Z5613 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3393,Z6801,Z3393,Z3393⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z5211,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),(R (R Z5782 u63 63) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3637,(R (R Z7151 u40 40) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R (R Z7474 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u88 Z1124 88),(R Z4854 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1857,(R Z5361 u84 84),Z1857,Z1857⟩,⟨Z2791,Z6272,Z2791,Z2791⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4188 u63 63) u127 127),Z7849,(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,(R Z5004 u103 103),Z1350,Z1350⟩,⟨Z2209,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2209,Z2209⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6608 u40 40),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z557,(R Z4500 u120 120),Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5126 u63 63) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2395 45),Z5638,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3458,(R Z6855 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z883,(R Z4746 u72 72),Z883,Z883⟩,⟨Z1606,(R (R Z5234 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2587 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3679,(R Z7247 u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,Z7386,(R u65 Z30 65)⟩,⟨Z979,(R (R Z4776 u72 72) u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5278 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2646 60),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z218,Z4050,Z7558,Z218⟩,⟨(R u88 Z1179 88),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1947 u40 40),(R (R Z5401 u84 84) u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,(R Z4260 u84 84),Z465,Z465⟩,⟨Z1392,Z5058,Z1392,Z1392⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R Z5535 u106 106),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,⟨Z3306,Z6737,Z3306,Z3306⟩⟩,⟨⟨Z599,(R (R Z4618 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1491 93),(R (R Z5165 u103 103) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2485 u80 80),(R (R Z5697 u63 63) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3531,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R (R Z7421 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1004,(R Z4804 u72 72),Z1004,Z1004⟩,⟨Z1782,(R (R Z5302 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2734,(R Z5998 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z281,Z4104,Z7718,Z281⟩,⟨(R u29 Z1261 29),(R Z4937 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,(R (R Z5430 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2979,(R Z6398 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z506,(R Z4338 u103 103),Z506,Z506⟩,⟨Z1416,(R (R Z5080 u84 84) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z5577 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,(R (R Z6782 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4669 u63 63) u106 106) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5194 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R (R Z7076 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z4831 u72 72) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5341 u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2777,Z6132,Z2777,Z2777⟩⟩,⟨⟨Z308,Z4154,Z7794,Z308⟩,⟨Z1333,(R Z4971 u103 103),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z5457 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6516,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z539,Z4426,Z539,Z539⟩,⟨(R u60 Z1432 60),Z5103,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2339 45),(R Z5621 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3399,Z6812,Z3399,Z3399⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4731 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5215 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z5796 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3644,(R Z7171 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z152,(R Z3984 u72 72),(R (R (R Z7478 u16 16) u64 64) u80 80),Z152⟩,⟨(R u88 Z1133 88),(R (R Z4860 u72 72) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1861 108),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2809 u63 63),(R (R Z6298 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4206,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,(R (R Z5020 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u108 Z2217 108),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6626 u40 40) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z561,(R (R Z4512 u63 63) u127 127),Z561,Z561⟩,⟨(R u29 Z1472 29),Z5133,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),Z5645,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z6869,Z3464,Z3464⟩⟩,⟨⟨Z906,(R (R Z4752 u72 72) u84 84),Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5242,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z5828 u103 103) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3707,(R Z7291 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31174 ok31174)
