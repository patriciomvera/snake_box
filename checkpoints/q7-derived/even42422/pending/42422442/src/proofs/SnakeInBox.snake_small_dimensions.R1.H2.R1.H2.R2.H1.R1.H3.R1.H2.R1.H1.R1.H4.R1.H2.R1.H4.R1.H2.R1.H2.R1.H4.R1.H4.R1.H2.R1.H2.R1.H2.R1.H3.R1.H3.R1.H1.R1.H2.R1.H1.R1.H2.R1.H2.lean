import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s16146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995041832) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 107762072190996) (lf 61026049777679) (lf 61026049777679)) (lf 6376054815) (lf 3457393)) (node (node (lf 79791760533807327459983364) (lf 139653010145376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362592303) (lf 135256305746036) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 954852741669879836)) (node (node (lf 936828446616682632) (lf 16845946950) (lf 936828446616682632) (lf 936828446616682632)) (lf 57729259970569) (lf 1684415537855905878) (lf 963880284506996808)) (node (node (lf 999903581552459918) (lf 138004547862616) (lf 999903581552459918) (lf 999903581552459918)) (lf 1098999269653364932) (lf 3359007) (lf 11543085080))) (node (node (node (lf 1597587) (lf 139649520484396) (lf 1597587) (lf 1597587)) (node (lf 11879678096) (lf 10067050518) (lf 11879678096) (lf 11879678096)) (lf 1585320401457315920) (lf 3539325)) (node (node (lf 15944059559947) (lf 140747891343368) (lf 15944059559947) (lf 15944059559947)) (node (lf 21475369022) (lf 127555160834136) (lf 21475369022) (lf 21475369022)) (lf 15638257865) (lf 963857187447791646)) (node (node (lf 83418980840614172431630340) (lf 2097307) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 936859236700815496) (lf 140753999134952) (lf 1008922877850550356)) (node (node (lf 94569074278532) (lf 78074452492296) (lf 94569074278532) (lf 94569074278532)) (lf 1108007568553951382) (lf 3391789) (lf 14362001432))) (node (node (node (lf 13221568645) (lf 139646432968756) (lf 13221568645) (lf 13221568645)) (node (lf 12013854871) (lf 15973351534) (lf 12013854871) (lf 12013854871)) (lf 1925349) (lf 963877532305375248)) (node (node (lf 1171471) (lf 10403086356) (lf 1171471) (lf 1171471)) (node (lf 1026937276696404162) (lf 1153051262549065832) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8523735143) (lf 900827139535339566)) (node (node (lf 118208171532435) (lf 1130531060959739942) (lf 118208171532435) (lf 118208171532435)) (lf 1071978771065159822) (lf 9445881521099197104318) (lf 963849490866044944)) (node (node (lf 1333088032240467976) (lf 17180983304) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 12765570287955020955674) (lf 3162439) (lf 10469408796))) (node (node (node (lf 4765048839) (lf 963886874261880896) (lf 4765048839) (lf 4765048839)) (node (lf 2056371) (lf 13959364688) (lf 2056371) (lf 2056371)) (lf 7852564549) (lf 1597464)) (node (node (lf 6420178585566483398790) (lf 1130511268676403222) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1646665) (lf 2007157) (lf 1335360)) (node (node (lf 1286173) (lf 1044942876092203076) (lf 1286173) (lf 1286173)) (lf 14295916691) (lf 3178761) (lf 116557896908816)) (node (node (lf 130303739125901) (lf 1044909887320686600) (lf 130303739125901) (lf 130303739125901)) (lf 1810525) (lf 3318163) (lf 8264925058224903012382)))) (node (node (node (node (lf 1106053) (lf 13422362664) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 127553281785876) (lf 131403519221927) (lf 131403519221927)) (lf 17114603743) (lf 3162487)) (node (node (lf 110510650499205) (lf 747682759421771784) (lf 110510650499205) (lf 110510650499205)) (node (lf 8523341871) (lf 1153012775078117412) (lf 8523341871) (lf 8523341871)) (lf 7986798663) (lf 1144021518205829148)) (node (node (lf 1543675923) (lf 1269848) (lf 1543675923) (lf 1543675923)) (lf 57730333745161) (lf 17114783959) (lf 14228676692)) (node (node (lf 352291) (lf 1130537662458789992) (lf 352291) (lf 352291)) (lf 9003002017000365523092) (lf 3178789) (lf 4295393304))) (node (node (node (lf 1409359877) (lf 963865983540789294) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412517) (lf 91270471270436) (lf 64324987412517) (lf 64324987412517)) (lf 1153045214564942032) (lf 3506559)) (node (node (lf 86321394720907) (lf 96767426265100) (lf 86321394720907) (lf 86321394720907)) (node (lf 581699) (lf 1044942872669519940) (lf 581699) (lf 581699)) (lf 1941613) (lf 1144021518340046878)) (node (node (lf 954848892909928580) (lf 891802896575283236) (lf 954848892909928580) (lf 954848892909928580)) (lf 1486246156182241290) (lf 208914994790460) (lf 1144031964036055126)) (node (node (lf 1368103) (lf 8707538817509052563464) (lf 1368103) (lf 1368103)) (lf 48934106603545) (lf 3359035) (lf 1144030862041055256))) (node (node (node (lf 11074183301) (lf 14227767348) (lf 11074183301) (lf 11074183301)) (node (lf 516157) (lf 114362363281476) (lf 516157) (lf 516157)) (lf 1892547) (lf 89620666875928)) (node (node (lf 25840603750411) (lf 96767426330644) (lf 25840603750411) (lf 25840603750411)) (lf 1026937276495052932) (lf 17114718383) (lf 963865983540813870)) (node (node (lf 963857191810515078) (lf 108863463579718) (lf 963857191810515078) (lf 963857191810515078)) (lf 6510223433) (lf 3162371) (lf 7822122127965194256400)) (node (node (lf 3154485291) (lf 1153012773199069192) (lf 3154485291) (lf 3154485291)) (lf 2056413) (lf 3342663) (lf 109961632350236))) (node (node (node (lf 13355786375) (lf 1144031961552699456) (lf 13355786375) (lf 13355786375)) (node (lf 4362575917) (lf 15570108504) (lf 4362575917) (lf 4362575917)) (lf 15638241477) (lf 139646432993304)) (node (node (lf 44531361898505) (lf 1130537656955863062) (lf 44531361898505) (lf 44531361898505)) (lf 40136939708425) (lf 7852433461) (lf 116553870237760)) (node (node (lf 846763051944411276) (lf 1130537660042870852) (lf 846763051944411276) (lf 846763051944411276)) (lf 1744981) (lf 3162383) (lf 9371900831738748370960)) (node (node (lf 103915728511117) (lf 9003074032256896827400) (lf 103915728511117) (lf 103915728511117)) (lf 761941) (lf 3514795) (lf 10603724830)))) (node (node (node (node (lf 1597573) (lf 15033172008) (lf 1597573) (lf 1597573)) (node (lf 7010555477762724118670) (lf 135249863294996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14967038111) (lf 3449251)) (node (node (lf 109960357789828) (lf 1130512367248523272) (lf 109960357789828) (lf 109960357789828)) (node (lf 2089151) (lf 8707908129171172032550) (lf 2089151) (lf 2089151)) (lf 15638257831) (lf 107212987334686)) (node (node (lf 7748434236364146507923) (lf 15838961772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128107132035271) (lf 17114783959) (lf 15033720928)) (node (node (lf 1400995) (lf 1130534364192292972) (lf 1400995) (lf 1400995)) (lf 48934106488855) (lf 3162407) (lf 109955995140120))) (node (node (node (lf 2483134469) (lf 117659421818926) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950764670996) (lf 17181212708) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 140752589652176) (lf 734172510832263184)) (node (node (lf 95118293082253) (lf 1071941932861472780) (lf 95118293082253) (lf 95118293082253)) (node (lf 1630403) (lf 1044943972181147718) (lf 1630403) (lf 1630403)) (lf 15906717924) (lf 1335336)) (node (node (lf 116558702747780) (lf 138000521805862) (lf 116558702747780) (lf 116558702747780)) (lf 14966988999) (lf 2089087) (lf 711647907975200784)) (node (node (lf 10847144904496058220550) (lf 107761266884616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 53332287332377) (lf 3408193) (lf 8264852999531353325596))) (node (node (node (lf 1006706695) (lf 1008923970718318644) (lf 1006706695) (lf 1006706695)) (node (lf 1564861) (lf 134153572876356) (lf 1564861) (lf 1564861)) (lf 1925283) (lf 10939170840)) (node (node (lf 87420906365063) (lf 1130534358286712852) (lf 87420906365063) (lf 87420906365063)) (lf 12027736542807803314182) (lf 7449944145) (lf 548916)) (node (node (lf 48929945329673) (lf 138004548419692) (lf 48929945329673) (lf 48929945329673)) (lf 15101206729) (lf 3227907) (lf 94567664025616)) (node (node (lf 11611234443) (lf 8707745983091911983112) (lf 11611234443) (lf 11611234443)) (lf 2056415) (lf 3539285) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 139651399532616) (lf 11208417415) (lf 11208417415)) (node (lf 4094074909) (lf 2097240) (lf 4094074909) (lf 4094074909)) (lf 15906676901) (lf 89620667072540)) (node (node (lf 97316511015053) (lf 11141341222) (lf 97316511015053) (lf 97316511015053)) (lf 57730333745223) (lf 134706416615636) (lf 139648916504640)) (node (node (lf 8117414155484147122316) (lf 1044943975603830854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 64327135043605) (lf 3162391) (lf 10469212184)) (node (node (lf 130304812884109) (lf 135249326424076) (lf 130304812884109) (lf 130304812884109)) (lf 15101304989) (lf 3228003) (lf 8265042151815214858270)))) (node (node (node (node (lf 1597575) (lf 109962706092076) (lf 1597575) (lf 1597575)) (node (lf 97318524526737) (lf 9003056024455457079316) (lf 97318524526737) (lf 97318524526737)) (lf 1843297) (lf 3391869)) (node (node (lf 9597722763) (lf 1130533257969762312) (lf 9597722763) (lf 9597722763)) (node (lf 175926223028284) (lf 107763951403076) (lf 175926223028284) (lf 175926223028284)) (lf 15503777959) (lf 13087522846)) (node (node (lf 46731190542357) (lf 16846323828) (lf 46731190542357) (lf 46731190542357)) (lf 114912455598217) (lf 17248985321) (lf 17047249022)) (node (node (lf 88255274378863047984037892) (lf 1130538762373087342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 118211661586583) (lf 3326247) (lf 123151745286168))) (node (node (node (lf 4630814725) (lf 524340) (lf 4630814725) (lf 4630814725)) (node (lf 1564823) (lf 17181229094) (lf 1564823) (lf 1564823)) (lf 843843) (lf 10939924496)) (node (node (lf 774698310208405636) (lf 1044920335231418382) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11953940559313576148996) (lf 1044949469739286608) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130307833233580) (lf 13087637548)) (node (node (lf 47830836371475) (lf 1130512369261789222) (lf 47830836371475) (lf 47830836371475)) (lf 16040648847) (lf 141304358953199) (lf 79169132363792)) (node (node (lf 22542605918217) (lf 127552476479496) (lf 22542605918217) (lf 22542605918217)) (lf 12691760790363645214744) (lf 3547567) (lf 94568469331996))) (node (node (node (lf 1543626759) (lf 14227767360) (lf 1543626759) (lf 1543626759)) (node (lf 1564827) (lf 13288276038) (lf 1564827) (lf 1564827)) (lf 7047258181) (lf 109964249595928)) (node (node (lf 11745239183) (lf 10403102742) (lf 11745239183) (lf 11745239183)) (lf 118210990497927) (lf 7986896947) (lf 123158389325876)) (node (node (lf 1286299) (lf 1130512371275055172) (lf 1286299) (lf 1286299)) (lf 123159329702032) (lf 3326211) (lf 9664200720)) (node (node (lf 11068532865973856059428) (lf 8707754990291166740488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1728667) (lf 3359067) (lf 774706000816341022))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (node (lf 499741) (lf 135255768875116) (lf 499741) (lf 499741)) (lf 9003074085041038983332) (lf 900827138327379996)) (node (node (lf 97316510998665) (lf 13154607172) (lf 97316510998665) (lf 97316510998665)) (lf 57729796874309) (lf 13798732086116386390102) (lf 13423370312)) (node (node (lf 105014031999119) (lf 1130534361642156102) (lf 105014031999119) (lf 105014031999119)) (lf 117112149942421) (lf 3391773) (lf 1008893184392282136)) (node (node (lf 8707709974640019669132) (lf 114358739402766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510338135) (lf 3211625) (lf 139648580960286))))) (node (node (node (node (node (lf 548871) (lf 116553870114856) (lf 548871) (lf 548871)) (node (lf 97318524510375) (lf 108861583835156) (lf 97318524510375) (lf 97318524510375)) (lf 8523603999) (lf 3482023)) (node (node (lf 79791760605864921497911300) (lf 10402988040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362592287) (lf 17181868148) (lf 4362592287) (lf 4362592287)) (lf 7986864231) (lf 954848888547205148)) (node (node (lf 936845489248256140) (lf 13959913552) (lf 936845489248256140) (lf 936845489248256140)) (lf 57730333810761) (lf 17114783987) (lf 1144024264971190339)) (node (node (lf 8191210140077751713934) (lf 130852286480472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 990909030104334484) (lf 3408159) (lf 954857684640038936))) (node (node (node (lf 7158066364012550996100) (lf 7896161321232462676012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920812058490978322) (lf 135249997512726) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1585320401323098192) (lf 3359103)) (node (node (lf 15944059559941) (lf 140754333794312) (lf 15944059559941) (lf 15944059559941)) (node (lf 21475369020) (lf 129754184122456) (lf 21475369020) (lf 21475369020)) (lf 15638241481) (lf 963877533244899358)) (node (node (lf 117108525670547) (lf 2097403) (lf 117108525670547) (lf 117108525670547)) (lf 1044945627757707400) (lf 2089211) (lf 1144030864524427348)) (node (node (lf 125355869642914) (lf 81372987424776) (lf 125355869642914) (lf 125355869642914)) (lf 1108003719927611542) (lf 3277107) (lf 15033171992))) (node (node (node (lf 10000375941) (lf 13422362676) (lf 10000375941) (lf 10000375941)) (node (lf 12819161239) (lf 16510222454) (lf 12819161239) (lf 12819161239)) (lf 1876163) (lf 1008895936393117712)) (node (node (lf 17043571204107) (lf 738675560972320788) (lf 17043571204107) (lf 17043571204107)) (lf 954873085387358340) (lf 8523735087) (lf 11677491246)) (node (node (lf 10671546503) (lf 1130533259983028262) (lf 10671546503) (lf 10671546503)) (lf 1071978771065127054) (lf 9408965512754617893054) (lf 1143993478645219344)) (node (node (lf 1333122667058085924) (lf 8707601867903835865096) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 1827037) (lf 3211591) (lf 10469507100))) (node (node (node (lf 9597689991) (lf 1008922871206674496) (lf 9597689991) (lf 9597689991)) (node (lf 2056363) (lf 127557308317776) (lf 2056363) (lf 2056363)) (lf 7852564517) (lf 116559171977240)) (node (node (lf 1187857) (lf 85222218203158) (lf 1187857) (lf 1187857)) (lf 44535120453701) (lf 7852679221) (lf 548928)) (node (node (lf 10478164998020038606868) (lf 1130531062973005892) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16309215443) (lf 3293449) (lf 117657408552976)) (node (node (lf 103915728511141) (lf 1062924286098604040) (lf 103915728511141) (lf 103915728511141)) (lf 6510321749) (lf 3375457) (lf 86865713987614)))) (node (node (node (node (lf 1138821) (lf 954873077803057192) (lf 1138821) (lf 1138821)) (node (lf 131404458762415) (lf 129752305074196) (lf 131404458762415) (lf 131404458762415)) (lf 15101321375) (lf 3252619)) (node (node (lf 79174032212100) (lf 1130494775062216712) (lf 79174032212100) (lf 79174032212100)) (node (lf 8523341855) (lf 8707908128071660404772) (lf 8523341855) (lf 8523341855)) (lf 6912794663) (lf 783715955963707422)) (node (node (lf 5570224147) (lf 2056280) (lf 5570224147) (lf 5570224147)) (lf 114912455614661) (lf 2089207) (lf 14362001443)) (node (node (lf 417827) (lf 1108013062084804712) (lf 417827) (lf 417827)) (lf 1098999269653250196) (lf 3195173) (lf 109955995041816))) (node (node (node (lf 2483101701) (lf 1008901980485582894) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412501) (lf 11812503588) (lf 64324987412501) (lf 64324987412501)) (lf 123709958095056) (lf 3539327)) (node (node (lf 95117487743115) (lf 138000521592844) (lf 95117487743115) (lf 95117487743115)) (node (lf 614467) (lf 1153051260133146692) (lf 614467) (lf 614467)) (lf 893035) (lf 95668450738216)) (node (node (lf 116558702747794) (lf 90170356072484) (lf 116558702747794) (lf 116558702747794)) (lf 1925323) (lf 208914994659388) (lf 1144031961552699459)) (node (node (lf 56628003282983) (lf 90169080578056) (lf 56628003282983) (lf 56628003282983)) (lf 53332287348761) (lf 3391803) (lf 1008923970718318616))) (node (node (node (lf 13221666949) (lf 14362001460) (lf 13221666949) (lf 13221666949)) (node (lf 516147) (lf 13154058308) (lf 516147) (lf 516147)) (lf 1892515) (lf 86865915133976)) (node (node (lf 9961448974183116652550) (lf 138000521658388) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1630279) (lf 1144045712696983726) (lf 10939269172)) (node (node (lf 13745439023113) (lf 138001998282822) (lf 13745439023113) (lf 13745439023113)) (lf 53331750363153) (lf 3187075) (lf 7379409277394614468624)) (node (node (lf 3154468875) (lf 7674728314962298044424) (lf 3154468875) (lf 3154468875)) (lf 1810587) (lf 3244363) (lf 7822320292945868685340))) (node (node (node (lf 10134610055) (lf 116561655005256) (lf 10134610055) (lf 10134610055)) (node (lf 4362575901) (lf 15838576728) (lf 4362575901) (lf 4362575901)) (lf 15638241445) (lf 139651063988248)) (node (node (lf 44531361882121) (lf 1130538756467507222) (lf 44531361882121) (lf 44531361882121)) (lf 48933703852103) (lf 13724904574675183108148) (lf 116561319460928)) (node (node (lf 990878240020267148) (lf 1130538759554515012) (lf 990878240020267148) (lf 990878240020267148)) (lf 64327403610181) (lf 3457297) (lf 85764591550488)) (node (node (lf 130304812916909) (lf 1153051256106614792) (lf 130304812916909) (lf 130304812916909)) (lf 6241820701) (lf 3539297) (lf 963857187447767070)))) (node (node (node (node (lf 1138823) (lf 11543150636) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 17181081620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2089183) (lf 3187075)) (node (node (lf 109960827576454) (lf 137997836812296) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226783) (lf 1153049059096592422) (lf 12819226783) (lf 12819226783)) (lf 16577847527) (lf 107212987432990)) (node (node (lf 1220629) (lf 16846258284) (lf 1220629) (lf 1220629)) (lf 114912455614601) (lf 17249001705) (lf 15033172035)) (node (node (lf 1466531) (lf 1130537662727225452) (lf 1466531) (lf 1466531)) (lf 65426915254295) (lf 3211559) (lf 524312))) (node (node (node (lf 4630618117) (lf 123156980039726) (lf 4630618117) (lf 4630618117)) (node (lf 1466535) (lf 11812519974) (lf 1466535) (lf 1466535)) (lf 942181) (lf 878287698908119056)) (node (node (lf 95118293049477) (lf 738675560569667598) (lf 95118293049477) (lf 95118293049477)) (node (lf 1663171) (lf 1062958370959065158) (lf 1663171) (lf 1663171)) (lf 130307833233580) (lf 1597480)) (node (node (lf 1237015) (lf 882796796832153638) (lf 1237015) (lf 1237015)) (lf 16040730823) (lf 1720444884563640414) (lf 774698303697911824)) (node (node (lf 10847144907794593103878) (lf 108860778528776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 48933972287513) (lf 3473729) (lf 85765396955164))) (node (node (node (lf 1543577607) (lf 13422362688) (lf 1543577607) (lf 1543577607)) (node (lf 1548467) (lf 135253084520516) (lf 1548467) (lf 1548467)) (lf 1990819) (lf 10939269144)) (node (node (lf 9731956871) (lf 1130537656821645332) (lf 9731956871) (lf 9731956871)) (lf 98531217821732469624815622) (lf 7315726417) (lf 116559171977268)) (node (node (lf 1261021641035644936) (lf 138005085290612) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 14027399313) (lf 3260675) (lf 95667175669776)) (node (node (lf 11745452171) (lf 7674737322161552801800) (lf 11745452171) (lf 11745452171)) (lf 1826971) (lf 3178841) (lf 139648446742556))) (node (node (node (lf 13355901063) (lf 7896161336625625464904) (lf 13355901063) (lf 13355901063)) (node (lf 499765) (lf 130857453863016) (lf 499765) (lf 499765)) (lf 16443547845) (lf 89620667170844)) (node (node (lf 97316511015049) (lf 16845684774) (lf 97316511015049) (lf 97316511015049)) (lf 48933166964745) (lf 2023543) (lf 139646432993344)) (node (node (lf 10551816850382935736334) (lf 1130531063107223622) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 102762089264516544363790356) (lf 3293463) (lf 954848888546885656)) (node (node (lf 6936768500368374268044) (lf 17181016076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832803997) (lf 3309923) (lf 116558836432926)))) (node (node (node (node (lf 1335435) (lf 116559775957036) (lf 1335435) (lf 1335435)) (node (lf 11879694508) (lf 1153051256911921172) (lf 11879694508) (lf 11879694508)) (lf 53332690018385) (lf 3416479)) (node (node (lf 13624254603) (lf 1130534357481406472) (lf 13624254603) (lf 13624254603)) (node (lf 175926223028284) (lf 1044942877501489220) (lf 175926223028284) (lf 175926223028284)) (lf 1908841) (lf 954852741804097566)) (node (node (lf 46732801155093) (lf 16510050422) (lf 46732801155093) (lf 46732801155093)) (lf 128106595131529) (lf 2105589) (lf 963886879429279828)) (node (node (lf 88255274414891845003001860) (lf 140754334629998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 135804116066455) (lf 3457321) (lf 13422362648))) (node (node (node (lf 9463472261) (lf 116553870213172) (lf 9463472261) (lf 9463472261)) (node (lf 1368215) (lf 13960085584) (lf 1368215) (lf 1368215)) (lf 942147) (lf 9664225296)) (node (node (lf 774704907479523466) (lf 1071941932995690510) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97926681115941660810297348) (lf 1062963868517204048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906668716) (lf 963864884029186092)) (node (node (lf 47830836371463) (lf 91269867700262) (lf 47830836371463) (lf 47830836371463)) (lf 1071978771065159878) (lf 141304358887615) (lf 900799095143333904)) (node (node (lf 57727112241189) (lf 129751499767816) (lf 57727112241189) (lf 57727112241189)) (lf 778333) (lf 3178821) (lf 95667980976156))) (node (node (node (lf 4764852231) (lf 14362001472) (lf 4764852231) (lf 4764852231)) (node (lf 2056383) (lf 127556637229126) (lf 2056383) (lf 2056383)) (lf 7047258149) (lf 286744)) (node (node (lf 96217938911371) (lf 738675561106538518) (lf 96217938911371) (lf 96217938911371)) (lf 15503909063) (lf 7718199347) (lf 139648916504628)) (node (node (lf 1302683) (lf 1130517868833275972) (lf 1302683) (lf 1302683)) (lf 5839167571) (lf 3482023) (lf 954842291477413904)) (node (node (lf 97318390292645) (lf 936823495189987336) (lf 97318390292645) (lf 97318390292645)) (lf 2056395) (lf 3391835) (lf 774706001621647390))) (node (node (node (lf 22541666230281) (lf 139652204838996) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992669) (lf 17181802604) (lf 12684992669) (lf 12684992669)) (lf 7449944167) (lf 10940022812)) (node (node (lf 114908697043081) (lf 16845930564) (lf 114908697043081) (lf 114908697043081)) (lf 44535120437257) (lf 1684415537856004198) (lf 954873077803057187)) (node (node (lf 855771350710796430) (lf 140754334302278) (lf 855771350710796430) (lf 855771350710796430)) (lf 134705007206597) (lf 3440925) (lf 3489988632)) (node (node (lf 8707709976289488437388) (lf 135249460641806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8523620447) (lf 3309929) (lf 9371909846634584522782))))) (node (node (node (node (node (lf 155659) (lf 117653516058664) (lf 155659) (lf 155659)) (node (lf 105015240155303) (lf 114359142055956) (lf 105015240155303) (lf 105015240155303)) (lf 15101321431) (lf 3178869)) (node (node (lf 79791760605869319544422404) (lf 16845438984) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8523358271) (lf 17181884534) (lf 8523358271) (lf 8523358271)) (lf 7449927751) (lf 1144003926019784732)) (node (node (lf 936845489248256136) (lf 16846028880) (lf 936845489248256136) (lf 936845489248256136)) (lf 48933703852041) (lf 16577880279) (lf 1144024269602144328)) (node (node (lf 303139) (lf 138004682096728) (lf 303139) (lf 303139)) (lf 1098999269653364884) (lf 3490079) (lf 11677319192))) (node (node (node (lf 1089541) (lf 11677368366) (lf 1089541) (lf 1089541)) (node (lf 1466515) (lf 17181098006) (lf 1466515) (lf 1466515)) (lf 141302345490641) (lf 3383707)) (node (node (lf 24740957921293) (lf 10403020812) (lf 24740957921293) (lf 24740957921293)) (node (lf 1597507) (lf 936856480538820676) (lf 1597507) (lf 1597507)) (lf 128108541542600) (lf 1144003926154002462)) (node (node (lf 117108525670533) (lf 747687708499165220) (lf 117108525670533) (lf 117108525670533)) (lf 1044949476249747592) (lf 2056435) (lf 1144030862041055299)) (node (node (lf 1026915284114751620) (lf 8707529810309797806088) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1108007568553853078) (lf 3424565) (lf 17046683672))) (node (node (node (lf 11074117765) (lf 954873077803057204) (lf 11074117765) (lf 11074117765)) (node (lf 16577257623) (lf 2097328) (lf 16577257623) (lf 16577257623)) (lf 1876131) (lf 1144003925214478352)) (node (node (lf 17043571204103) (lf 747682760227078164) (lf 17043571204103) (lf 17043571204103)) (lf 1026930679425286276) (lf 17114718443) (lf 13087653934)) (node (node (lf 118208171532423) (lf 1130537658029604902) (lf 118208171532423) (lf 118208171532423)) (lf 1071978770662473870) (lf 17249067233) (lf 702640710196887568)) (node (node (lf 1333122667058085896) (lf 1153011673687425032) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 1810643) (lf 3260743) (lf 954848888547180572))) (node (node (node (lf 10134560903) (lf 1144030862041055296) (lf 10134560903) (lf 10134560903)) (node (lf 9224227824150015983770) (lf 135253889826896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6778560549) (lf 116553870237720)) (node (node (lf 9346855575561) (lf 1044920335768289302) (lf 9346855575561) (lf 9346855575561)) (lf 48933166964805) (lf 7852564565) (lf 1597504)) (node (node (lf 10478164998020038606860) (lf 1130533261996294212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 14430134419) (lf 3326217) (lf 123154966773776)) (node (node (lf 97318390243469) (lf 8707908112678497615880) (lf 97318390243469) (lf 97318390243469)) (lf 794717) (lf 3408225) (lf 10603626526)))) (node (node (node (node (lf 1204357) (lf 1144024264971190312) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 130851816718356) (lf 131403519221903) (lf 131403519221903)) (lf 1827031) (lf 3277175)) (node (node (lf 900799099506311300) (lf 138000521560072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564847) (lf 1153049058962374692) (lf 1564847) (lf 1564847)) (lf 16040927463) (lf 878297595452440606)) (node (node (lf 10134659219) (lf 15570526312) (lf 10134659219) (lf 10134659219)) (lf 128106595147973) (lf 16577781975) (lf 14362001475)) (node (node (lf 1351843) (lf 1130538761970434152) (lf 1351843) (lf 1351843)) (lf 1761367) (lf 3260709) (lf 426008))) (node (node (node (lf 4630585349) (lf 109962840309806) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 127554355527716) (lf 64324987297813) (lf 64324987297813)) (lf 140752589668572) (lf 1597475)) (node (node (lf 95118293049483) (lf 1044920335097200652) (lf 95118293049483) (lf 95118293049483)) (node (lf 680003) (lf 936857580050448454) (lf 680003) (lf 680003)) (lf 893029) (lf 10939269160)) (node (node (lf 116558232961156) (lf 1044925283906158628) (lf 116558232961156) (lf 116558232961156)) (lf 1663115) (lf 208914457788476) (lf 1144031966183538774)) (node (node (lf 10847144907794660253730) (lf 91268592222216) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 48934106505241) (lf 3350935) (lf 711654506521411612))) (node (node (node (lf 13221798021) (lf 15033172020) (lf 13221798021) (lf 13221798021)) (node (lf 516123) (lf 127556503011396) (lf 516123) (lf 516123)) (lf 1990891) (lf 107212987154456)) (node (node (lf 87420906365067) (lf 1130511268542185492) (lf 87420906365067) (lf 87420906365067)) (lf 12027736550504451858498) (lf 7449976937) (lf 13086752820)) (node (node (lf 48929945346069) (lf 11812429912) (lf 48929945346069) (lf 48929945346069)) (lf 5436416017) (lf 3195139) (lf 86871082516496)) (node (node (lf 90068884478223274941366282) (lf 882780299661443080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1827027) (lf 3293515) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (node (lf 532541) (lf 15972810840) (lf 532541) (lf 532541)) (lf 16443613413) (lf 878288799225069596)) (node (node (lf 1225023080250851336) (lf 11007123492) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 57729796874311) (lf 16443662549) (lf 117653516083264)) (node (node (lf 990895282651873428) (lf 140754334285892) (lf 990895282651873428) (lf 990895282651873428)) (lf 48933972254741) (lf 3490065) (lf 85766202163224)) (node (node (lf 130304007577741) (lf 78074720927756) (lf 130304007577741) (lf 130304007577741)) (lf 761885) (lf 3162467) (lf 1008893184392560670)))) (node (node (node (node (lf 1204359) (lf 11543248940) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 9002749779680795328532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1826975) (lf 3219847)) (node (node (lf 109960827576452) (lf 1044920334828765192) (lf 109960827576452) (lf 109960827576452)) (node (lf 17114325167) (lf 1153051258119880742) (lf 17114325167) (lf 17114325167)) (lf 16040911015) (lf 10940039198)) (node (node (lf 29139004465171) (lf 16846274670) (lf 29139004465171) (lf 29139004465171)) (lf 128106595147913) (lf 2105591) (lf 15033983072)) (node (node (lf 29140078370853) (lf 1130537662861443182) (lf 29140078370853) (lf 29140078370853)) (lf 65426781003799) (lf 3260711) (lf 116553870213144))) (node (node (node (lf 2483200005) (lf 139649654702126) (lf 2483200005) (lf 2483200005)) (node (lf 1466519) (lf 127554489745446) (lf 1466519) (lf 1466519)) (lf 827459) (lf 89619861766160)) (node (node (lf 6346382602072256233604) (lf 96767426281486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1728707) (lf 8707908146763358076998) (lf 1728707) (lf 1728707)) (lf 130307833233580) (lf 123156241842216)) (node (node (lf 17044108140563) (lf 1130511269750145062) (lf 17044108140563) (lf 17044108140563)) (lf 14027382927) (lf 1720444884563509310) (lf 783705503086870544)) (node (node (lf 11745419399) (lf 114358336749576) (lf 11745419399) (lf 11745419399)) (lf 53332287234073) (lf 3506497) (lf 85766202261532))) (node (node (node (lf 2617319431) (lf 954873077803057216) (lf 2617319431) (lf 2617319431)) (node (lf 1548459) (lf 17181474884) (lf 1548459) (lf 1548459)) (lf 8929278100447367282850) (lf 4496818200)) (node (node (lf 96217938927759) (lf 1130538756333289492) (lf 96217938927759) (lf 96217938927759)) (lf 14430052551) (lf 202317522337872) (lf 117658683621428)) (node (node (lf 237595) (lf 138005219508342) (lf 237595) (lf 237595)) (lf 15101206673) (lf 3285391) (lf 9664102416)) (node (node (lf 1417261) (lf 891787498916200456) (lf 1417261) (lf 1417261)) (lf 1728715) (lf 3211609) (lf 7896161312436369653788))) (node (node (node (lf 13356032135) (lf 8265105225299742343240) (lf 13356032135) (lf 13356032135)) (node (lf 4094009373) (lf 135255500439656) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 85766403784732)) (node (node (lf 114908697059465) (lf 1441947) (lf 114908697059465) (lf 114908697059465)) (lf 57729259986953) (lf 69826975260759) (lf 139651063988288)) (node (node (lf 10551960982613777399830) (lf 1130533262130511942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 102762974726248130400632852) (lf 3408153) (lf 10603446296)) (node (node (lf 8707655931444491223180) (lf 1153012773467504652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123160135106716) (lf 3342691) (lf 117658348077086)))) (node (node (node (node (lf 1597579) (lf 117659287601196) (lf 1597579) (lf 1597579)) (node (lf 97318457409680) (lf 1153055654958497812) (lf 97318457409680) (lf 97318457409680)) (lf 1585320401457348696) (lf 3441021)) (node (node (lf 13624270987) (lf 1130537656016338952) (lf 13624270987) (lf 13624270987)) (node (lf 175926223028284) (lf 114361021169744) (lf 175926223028284) (lf 175926223028284)) (lf 7047028777) (lf 954849988058832926)) (node (node (lf 29139004465157) (lf 16846340214) (lf 29139004465157) (lf 29139004465157)) (lf 128107132035209) (lf 2007273) (lf 963886881576763476)) (node (node (lf 88255274414894044026257412) (lf 140754334679156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1108007568553951430) (lf 3244331) (lf 954873077803057176))) (node (node (node (lf 10000343173) (lf 117653516058676) (lf 10000343173) (lf 10000343173)) (node (lf 2023591) (lf 15570698344) (lf 2023591) (lf 2023591)) (lf 106994141370981130044981282) (lf 13087408144)) (node (node (lf 774704907278172292) (lf 1130534357884059662) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 125908377215173) (lf 1153051260938453072) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 95668450885678)) (node (node (lf 10256777027746147745798) (lf 137999850078246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 999913480043151502) (lf 9445881521099734106334) (lf 9663873040)) (node (node (lf 57727112241161) (lf 130851011411976) (lf 57727112241161) (lf 57727112241161)) (lf 761883) (lf 3195205) (lf 85766202359836))) (node (node (node (lf 2617434119) (lf 15033172032) (lf 2617434119) (lf 2617434119)) (node (lf 1466539) (lf 135253218738246) (lf 1466539) (lf 1466539)) (lf 7315693637) (lf 1335320)) (node (node (lf 11745222795) (lf 1130494776001740822) (lf 11745222795) (lf 11745222795)) (lf 14430036103) (lf 16443662547) (lf 139646432993332)) (node (node (lf 1269907) (lf 107762542116932) (lf 1269907) (lf 1269907)) (lf 14430150867) (lf 3514795) (lf 109960827043856)) (node (node (lf 97318390292621) (lf 8560226073697495678984) (lf 97318390292621) (lf 97318390292621)) (lf 1663131) (lf 3490139) (lf 94568603549726))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684984476) (lf 135255903092846) (lf 12684984476) (lf 12684984476)) (lf 7986815079) (lf 10469531676)) (node (node (lf 114910844559501) (lf 13288128539) (lf 114910844559501) (lf 114910844559501)) (lf 57730333745221) (lf 1684415537856004182) (lf 954873077803057219)) (node (node (lf 999886538786652302) (lf 127553751547992) (lf 999886538786652302) (lf 999886538786652302)) (lf 121510330671253) (lf 3490077) (lf 109955994943512)) (node (node (lf 1433647) (lf 17181032462) (lf 1433647) (lf 1433647)) (lf 6510338079) (lf 3342697) (lf 11543085096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123151745286184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 9932832788) (lf 97318524477583) (lf 97318524477583)) (lf 1843423) (lf 3277173)) (node (node (lf 110510650499207) (lf 738675560167014408) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228243487) (lf 8707610890496253411364) (lf 4228243487) (lf 4228243487)) (lf 7449927719) (lf 1144000075715338268)) (node (node (lf 936845489248239752) (lf 720923) (lf 936845489248239752) (lf 936845489248239752)) (lf 57729796874249) (lf 17114783975) (lf 14227767363)) (node (node (lf 319523) (lf 1130533264412213352) (lf 319523) (lf 319523)) (lf 1098995421161226388) (lf 3522847) (lf 954858784151683096))) (node (node (node (lf 872488965) (lf 11677466670) (lf 872488965) (lf 872488965)) (node (lf 1990835) (lf 1153051257046138902) (lf 1990835) (lf 1990835)) (lf 141302345474257) (lf 3408255)) (node (node (lf 9887652990688889487364) (lf 738675560435449868) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 565315) (lf 8560226106682844512324) (lf 565315) (lf 565315)) (lf 16040960235) (lf 1144001175226966046)) (node (node (lf 85771907383428) (lf 882795697320525860) (lf 85771907383428) (lf 85771907383428)) (lf 1044949476249731208) (lf 2056427) (lf 1144030866671910996)) (node (node (lf 125355399856260) (lf 82472499068936) (lf 125355399856260) (lf 125355399856260)) (lf 53332287348821) (lf 3522869) (lf 963886874261880856))) (node (node (node (lf 13221601413) (lf 1008916274136809524) (lf 13221601413) (lf 13221601413)) (node (lf 1107989973884518550) (lf 108864805060676) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1925351) (lf 1144021517400522768)) (node (node (lf 25840603766799) (lf 1130494775867523092) (lf 25840603766799) (lf 25840603766799)) (lf 8412670170696942895236) (lf 17114718439) (lf 963865988708352046)) (node (node (lf 14429708439) (lf 138001864065092) (lf 14429708439) (lf 14429708439)) (lf 1712209) (lf 17249059040) (lf 85771570872336)) (node (node (lf 1333122667058069512) (lf 8707610875103090622472) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 1810635) (lf 3293511) (lf 963856087936139292))) (node (node (node (lf 11208302727) (lf 1008923970718318656) (lf 11208302727) (lf 11208302727)) (node (lf 4362575925) (lf 17181573200) (lf 4362575925) (lf 4362575925)) (lf 15906709733) (lf 117653516083224)) (node (node (lf 44531361898509) (lf 1071941933532561430) (lf 44531361898509) (lf 44531361898509)) (lf 57729259987013) (lf 7852564533) (lf 116559171977280)) (node (node (lf 103914386137229) (lf 1130534361507938372) (lf 103914386137229) (lf 103914386137229)) (lf 8929188018558074372242) (lf 3178765) (lf 139647641436176)) (node (node (lf 130304007577765) (lf 1153049057083326472) (lf 130304007577765) (lf 130304007577765)) (lf 6510321693) (lf 3490145) (lf 1008893184392462366)))) (node (node (node (node (lf 1335429) (lf 14362001448) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 134150351650836) (lf 131403384938639) (lf 131403384938639)) (lf 17114587351) (lf 3309943)) (node (node (lf 900799099506311300) (lf 1130511267736879112) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564831) (lf 1153051257985663012) (lf 1564831) (lf 1564831)) (lf 15638257863) (lf 89620801290270)) (node (node (lf 14161191059) (lf 16846225512) (lf 14161191059) (lf 14161191059)) (lf 110514274869385) (lf 2023639) (lf 14362894422)) (node (node (lf 1368227) (lf 140754334580840) (lf 1368227) (lf 1368227)) (lf 65426915254343) (lf 3309861) (lf 116553870114840))) (node (node (node (lf 1409392645) (lf 116559910174766) (lf 1409392645) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 135250937036836) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 140752589668560) (lf 89619861536784)) (node (node (lf 86321394720901) (lf 1130531059214909452) (lf 86321394720901) (lf 86321394720901)) (node (lf 1614019) (lf 8560226107782356140102) (lf 1614019) (lf 1614019)) (lf 892973) (lf 109955995164712)) (node (node (lf 954848892909928580) (lf 1130537657895387172) (lf 954848892909928580) (lf 954848892909928580)) (lf 14027415751) (lf 1711431637323710524) (lf 702640708586242064)) (node (node (lf 88859811084653856798556166) (lf 11812274184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332287332425) (lf 3375425) (lf 86871887822876))) (node (node (node (lf 1105927) (lf 17046683700) (lf 1105927) (lf 1105927)) (node (lf 11584834534455200006170) (lf 129755526299716) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925315) (lf 94562496643096)) (node (node (lf 9731956875) (lf 1044920335634071572) (lf 9731956875) (lf 9731956875)) (lf 12027664485213765386246) (lf 7449976913) (lf 1335348)) (node (node (lf 48929945346057) (lf 138004279984232) (lf 48929945346057) (lf 48929945346057)) (lf 6510223377) (lf 3219847) (lf 900799095143464976)) (node (node (lf 11745468587) (lf 8560172030501967134728) (lf 11745468587) (lf 11745468587)) (lf 1827019) (lf 3424597) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 123158724870216) (lf 13355835527) (lf 13355835527)) (node (lf 4094074925) (lf 16509747288) (lf 4094074925) (lf 4094074925)) (lf 15906676933) (lf 878297595318222876)) (node (node (lf 79724190736521) (lf 16845668388) (lf 79724190736521) (lf 79724190736521)) (lf 44535120453641) (lf 16443547861) (lf 117660831105088)) (node (node (lf 990895282651873420) (lf 138001997561926) (lf 990895282651873420) (lf 990895282651873420)) (lf 64327403610133) (lf 3277077) (lf 900805692213133336)) (node (node (lf 130303739076749) (lf 114358605185036) (lf 130303739076749) (lf 130303739076749)) (lf 15101305045) (lf 3195235) (lf 109961766567966)))) (node (node (node (node (lf 1335431) (lf 963864884029161516) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 9002758786880050085908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 17114587295) (lf 3375485)) (node (node (lf 1006739467) (lf 1130531058946473992) (lf 1006739467) (lf 1006739467)) (node (lf 17114325151) (lf 936856486444400708) (lf 17114325151) (lf 17114325151)) (lf 16577781959) (lf 10603749406)) (node (node (lf 29139004497941) (lf 16375832692) (lf 29139004497941) (lf 29139004497941)) (lf 128107132035269) (lf 2023657) (lf 17046683715)) (node (node (lf 29139809902597) (lf 1108016360619688046) (lf 29139809902597) (lf 29139809902597)) (lf 65426780905495) (lf 3309863) (lf 117653516058648))) (node (node (node (lf 4630683653) (lf 9371909855430677545006) (lf 4630683653) (lf 4630683653)) (node (lf 1564839) (lf 135251071254566) (lf 1564839) (lf 1564839)) (lf 942183) (lf 89619861864464)) (node (node (lf 702640716170477700) (lf 137998239465486) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1613893) (lf 1153051260267364422) (lf 1613893) (lf 1613893)) (lf 15906717868) (lf 11544059948)) (node (node (lf 47830836387863) (lf 891803996086911014) (lf 47830836387863) (lf 47830836387863)) (lf 16040730767) (lf 1720444884026638398) (lf 79168327057424)) (node (node (lf 1035923583015338118) (lf 9127526408) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12691792317210438565960) (lf 3522881) (lf 954848888546983964))) (node (node (node (lf 4764803079) (lf 1008916274136809536) (lf 4764803079) (lf 4764803079)) (node (lf 2056381) (lf 114362497499206) (lf 2056381) (lf 2056381)) (lf 7852597349) (lf 13086752792)) (node (node (lf 10671497359) (lf 140754333892628) (lf 10671497359) (lf 10671497359)) (lf 13490512007) (lf 7986913395) (lf 123156241842228)) (node (node (lf 253979) (lf 17181925552) (lf 253979) (lf 253979)) (lf 123709085524113) (lf 3293443) (lf 954842291477315600)) (node (node (lf 59926403915789) (lf 8560181037701221892104) (lf 59926403915789) (lf 59926403915789)) (lf 2056403) (lf 3277145) (lf 954849988058611742))) (node (node (node (lf 7305658333200028598407) (lf 117661971955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499757) (lf 17181769832) (lf 499757) (lf 499757)) (lf 15369543845) (lf 107212853215260)) (node (node (lf 114910844559503) (lf 2056368) (lf 114910844559503) (lf 114910844559503)) (lf 48933703852101) (lf 69826975162455) (lf 13422362691)) (node (node (lf 10551960982613777399822) (lf 1071965573368102982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 134704470319301) (lf 3375389) (lf 954849988058529816)) (node (node (lf 8707709976289488486540) (lf 1153049057351761932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1826911) (lf 3178857) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (node (lf 11879694480) (lf 108861718052886) (lf 11879694480) (lf 11879694480)) (lf 1585320401457348688) (lf 3506557)) (node (node (lf 7453250302387237781643) (lf 1130538755527983112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 175926223028284) (lf 1044949474571255888) (lf 175926223028284) (lf 175926223028284)) (lf 13282128667113555558440) (lf 963859941058854942)) (node (node (lf 46732801187861) (lf 2097179) (lf 46732801187861) (lf 46732801187861)) (lf 1044949476249747652) (lf 2105577) (lf 1008922875703066708)) (node (node (lf 125905692565637) (lf 76974940848136) (lf 125905692565637) (lf 125905692565637)) (lf 999917328870719638) (lf 3309867) (lf 14227767320))) (node (node (node (lf 11074084997) (lf 123151745286196) (lf 11074084997) (lf 11074084997)) (node (lf 2023575) (lf 15839133804) (lf 2023575) (lf 2023575)) (lf 1892581) (lf 963859940119330832)) (node (node (lf 774704907479523460) (lf 1130485979774369812) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 117111478853765) (lf 1062977062656868440) (lf 117111478853765) (lf 117111478853765)) (lf 8523735147) (lf 107214061174830)) (node (node (lf 10671546515) (lf 1044926383417786406) (lf 10671546515) (lf 10671546515)) (lf 1071971074081079438) (lf 9445881521099733975230) (lf 954842291477086224)) (node (node (lf 57727112224777) (lf 135249057988616) (lf 57727112224777) (lf 57727112224777)) (lf 778323) (lf 3293509) (lf 900805692213329948))) (node (node (node (lf 4764917767) (lf 17046683712) (lf 4764917767) (lf 4764917767)) (node (lf 1466523) (lf 17181491270) (lf 1466523) (lf 1466523)) (lf 7315693605) (lf 548888)) (node (node (lf 11745353871) (lf 138000521674774) (lf 11745353871) (lf 11745353871)) (lf 8486466154191170060422) (lf 9224480056519836713138) (lf 109964249595968)) (node (node (lf 1269899) (lf 138001863344196) (lf 1269899) (lf 1269899)) (lf 16309199059) (lf 3547567) (lf 7822320286348798918672)) (node (node (lf 130304007577771) (lf 8707800026287440527368) (lf 130304007577771) (lf 130304007577771)) (lf 9224371956932425629850) (lf 3539291) (lf 95668115193886))) (node (node (node (lf 40134926082057) (lf 139652339056726) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564735) (lf 17181818990) (lf 1564735) (lf 1564735)) (lf 7047274567) (lf 13087506460)) (node (node (lf 114910844559497) (lf 13288824902) (lf 114910844559497) (lf 114910844559497)) (lf 48933166948361) (lf 1684411689229664342) (lf 954873085252239432)) (node (node (lf 999903581552459926) (lf 138004279394392) (lf 999903581552459926) (lf 999903581552459926)) (lf 134704470204565) (lf 3522845) (lf 327704)) (node (node (lf 61026049810471) (lf 82473304375316) (lf 61026049810471) (lf 61026049810471)) (lf 8523604055) (lf 3285391) (lf 954858784151683112))))))
set_option maxRecDepth 524288 in
private def p16146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc21e45cb8be210f21e0c5df078116ae2ec83c08b4717741e0459f8bb60f02194c5cb065116762e68328849f16ac12742238b46088a0e6c59f0399154e2ce81cc800f154c00345518aa2001a2a4c549000d155e2ab80068ab315640034b6d82b22dc2242c05b09092cc60308b6c965b0bcc5bb445f831e2cb21afc52506bd00c622f8030960b0184598454f855e153a57dc2af15f522f615788bc96070abc581457d82b215f2088c15d0221137e29284de8a7b148c29e453f8a4614fa0b4c15902d105ae0ac816a82e305640b841a7831a069a0d1c18d034506960c681a485870abc16142df85620b7a1b3c2b506cd06860c681a082fb056c0be418382b6060a0bdc15b02f52b6613c8ad8858b0abc16242c1855e0b0224bc4131609032e24b80ca8baf01b42eb40bb8a4602ea57cc2af15f12e2e1ae839c96570bf45c541fb80ca02420d8c481030e2cac0d841b780ce063c10381b683eb07d412a81fa878f0f1c1a04b9181e6022a5abc03716ad2e3e1e183c7067916662d68598971b08cc132419988fe06625c5c037025218045ab4b2b9656127a2a6c54d0b852e2620683a0840b063c0db823304092d5e153845916ad159602a849f0aca2e025bfc57905310df61548b7e86f30df41bc42bb854e0aea5c3c18703612e160728082970711fc1684b81805205440424b7f87220b4a5b4c09b07bd2c2e22b8b428bfb11b425384b08acb17f42b24b0589922c12065c2b100e60e6c16f4005800a032a1a1c3fb16150cfe19f83cf068515a630985688b5318942d4824e859f02042b285ad0b920aa4167438b80c22da45b64387870e0f141c54b6996d216625bec03d01212dc61f9816a8c2b0f541e7839c8b7b16f430a806116e12dee01b836d02120aec09e85bb0ae3184c2b84b79855e011c1624b6b80ae2dac04245d7840e175a2cbc5970b8d121624282d08a07140c22a4b7780ae2d9a5bac30d094917be30a85ef08792dce30286098c2618225b8c5c3166114065b5808089fb15b42c144378a0210dc27e4b6f805a0e925b6c187091606c25b5c56516d316b42e48b3096cf0aa4244838f05a52d9610485d696c70a5c20b817e96c307a40ee826496bf2bb42e145978bc2165a2a5c54b0b752d760f680b896b7127c59085f6967f07a40b38b3e874b0a9c230836b05750e8e1d183cd07492d661ae83a096af0db415d42c7855e0b1a1cbc489072e0b4a5aacb4300ae17ec04285638bc2158a5a9c00902912d461aa8540969f055c1fd828b0a6a2b240ba4b4d881a0b541ce45a7852a169a5a5c03b0116004c05c4b49950628c41168a12968f063402281a0968b0a0c1fe8b1689770fbc21544b78976110425b4b4388fe127a1bcc37907bd2d0625384ca967f026405a4b3d821a052259dc43f0882132a59cc3d1067917f62d685fc8333152c2fb4031830a00c40eb8198966f10341ef4b35813202e2218c3c3078e0cea164c2af07de0b22217c431078610ba0c0c293030105be0ac816e9667102c215435f86be137a594c19103a2008a29cc5390995170602b8b288a97152c2e082d09663122c168c2a905a12cbe154806105a5181e2c685ff0c0d2cb624a8067036d2cae2c885f696530aa41688083164f170430985608c2318742e7c6110b9d2c9626480e1067914a6136852885730a9c15c4b2388fa0b3615482cc9643184c2e04b1f945628f40dd8a32963b06140cc4b1b84e614a226ec52509b92c66153845905f20ae22a0c4070855137626e83de8253116417e849e817f043409440bb882e0a5c2a0400b8176002c05f4b17962610722aac2810aa92c5620f8b13853e2c462f385e90b6905fe0ad817e8263055420e836f02c504ae095800d026102560c6803f08ea069a049c0950012024a587c0650125153e02582c28a9b001c2a7854c961b026c05c4b0b883e2c2629b8b078c46178a582c2950a852c0e23482c09603116c0cc4af3831e06da1bdc18f093206da1bbc37706f60f7a2ebc18f092206da001c00300022bca2aac26d053d0ee62aa85d707712bfe0ea821c8a87148c2a14afd855e0b2257dc46f058122f623782c887330cbc198839907bd22ee45e88bb07bd2be623b804d058916fe2f085be8b1718542c54af786da1e7204fc15f013d0816102820304c92bce22c849f0c020aea2c0caf30b012bd625e82148afb0fc42be4af38c4a178a578c1250246008a577c3370672295a574cae9083d060620a815b01be06022d3c523082613242a0456f8bfe15ba2afc55f0b4d2bb630a85bc95d715b42f245a18c361682574c6190bc918062de86150bf116962d286110c39084e0e7821285430a8430f455b8ab61802570c27515c10976123825d042d2b9e0c8819304c92b960e781f68af316c42b6c61b0af10a6e56e829a8abb15742b64ae385660ad41ef4ae187da12bc2964adf82aa0fb40b14add8c3216c256dc12d02d52b661f6852a858f11cc16345918c26164256bc29b0b6f157c2db45ed8a9617b421e4ad5821a008a569c15b03012b461ae83848c33186c30c4acf82ae0a0c14f8177159b16bc565c6250b012b2631485858bd21612311c6250c452b1e14f8ac58c4618942d7457d84f605ba151c26b02aa0a7c05285b502ca0a862ae857c82db05640b64249854609241504ac382aa0f9c13581628847055c1fe828302e9108621183bb0841) (ReplayFast.packedGroup 6 0x111e47281bf11b51106012888287130e2449f81b912590e260de81bf124908fe44481bb110d07be2488b30833b057c0ad820701c102d60f680b482bb0c7c047402591ea0694012815d02b623640328149047e08ec476819d0f4d069601f8932833b0f4c1ec819d08da0e720cec3d307b20c541ce4025834a0094020803f007600f447a8389089a110422384b703aa229447688f908ca07bc481856f033a163c2df8bc500660b84252890c8adf23041e583d9045a245c1c184f083df03fc0f7809288db119c2b74389834a00f401f8041118223e447683cb07b212c42368389122e08b41b8878f029a24220f7c31307a60f64099839f07960e0c47f81ef121106960d288a9096205740af8c30915305740af844f08a2008a0d2c06911ea179c0d28b9c8f4f23c40dd890c834b069407f88f483df23043d388f8834b30bc09983d307960f64049808b05c20c74189804f00c6019c1cf8c2b070623144618471126606940f788a912c2233c4b887a712f922a60c38481116a22a44a689490a9a2322461c3d907960e0c1e98133073e230c49389290f4e24ac0dd897c925325c40dd8928924f249c0dd89609187233c0dd88c29267079c60748c587b20f2c1c183d302660e7c49d8937126623143d3c39106da05343d3412188c608b409042d185d20b4261bc20700da183461b4c3b8372020a61cc40302ed30de1ee83d306f60cea5a2c26b07ce2d1261acacd05390dee03a837a84bf125412f4c338a120e72593c14f07222c9a618c443088a008a617c46f00820c64162452f823614ba473c23b11cd097e0c7846704be0f6425384550a3a145c26f4b75891e2dd2453c02b004e229a616c47109610b4e02b82d2985705740ac8126985311f424f4c2787fa306a612c2830539308e208850f028e0e8204ec3f3013a02641ef825702dd05161f385a4828305040a2802298430a3c208814702fd307e147814302f530761f380a515d6107a1eac3d5079e0e8260dc1771833160420e4b4f86ba103416a8b4d073e18462798133169d029613a80a502c914be1f484e90a5e184460bc35b07520dd2545c50b0522104c29f4a8793862a2c0de8a86980f142424b4bfb97f614b2562cac50a691876603861c982b130c609c28b080614da608c32d013d303e23881a4981b0fc45a84af581822bd2605c3ef17dd302620485450859301e2e7837497ff0cb45ff4c05850a14d2601c27309d214aa600c4c30a6d2ffe067809e97f7168c30f45d195ba14b2117c273045e14aa2afc27b17f50896112836186c20442118c5d10abe08c25fec57f0ba12fee1f88bea8ab711c40d344d58ab613525fcc35d073d2fde058816897eb0d542174bf387de2d425f6c29317d9169608b8162845f16941174bf186ba0e025f7c40508592fb606a8ada8aeb0fbc21641538aea054a5f5c0b102dd15d62b6857497d3012c59f4be7809206825f2c46b03452f8e1f8816e97c30a345c68216964f0154179848b010a2c9c1694bdf88d600fc0d24ad580d62b525eec5610b22120402a8b8688c30dc42304bdb81c61702107c06d041d2f66240849e96eb11a45ba4bd780922eba5eac477009a069a5e9c04917a311d40d34bcf808e0b0a5c2c02700a22e125e6c10d02590486090819a979708040d74bc988d20c5c5bc4bc7809a2eba163c04b058d2ef62348bbc978b119415c4bc3862e12922b7c48f094904862b7812097832e542b04205977e081421f81a6977f078c0d04bbd861a0b125ddc1db04c92ee601380e50acf01442428549964e0202053c5490ace029a5dbc3c307412ed623581a4966f0d7459b4b8986ba2e225d9c3cd08552ec61b682ba975f11ac0d34bad863a12925d5c1e503490ee60a6837d07220ee42e2454d8212025c017854c97530194045454d855215341be4ba7807e06825d2c06701152e8e206839c8b1b10540bf456f8ade16325d0c0410636023a305c481163106be24081bd035d083e107860a86fb017c1be4b9f883a167c2f2435f844e0d7a5cec3d307ba0cf2309c0670c250dfe1bf8afc9737111c258425584aa05ba5ccc1ed096d2e5e20c8546972b2c845824b5b88fe0b4422c8b5a9633116424f403380662c62230c46105752e4e01982b896e301045b84b9180d202425bdc067011d2dde0c78023044a04425b8c4690589152e23f854a88bf082422f4b57881605f2163c37f058d0976146825c96ab10540be4b3188ce12922cbc59716612cfe23782c4961704342ff4b01879a0f5419e40a98152008a56dc40b15a518962a2842e8c370fc40b543c78a82101c1e34613867e1836104860b892a2bca301c415052e2b4a2ffc149051e105456945f589320b7a2f9c14d16f504c61f381308be30bd45aa45e982b22b6a2f3c063172117861788b0a8bbf123425245dd81e22cfa1cbc2a9072d176e0c28b0082c705540b1417382ae05ca0bbc15702ed06760c2819c833706140cd416582aa05920bac15702e906ce0c381b285a70aa416941af830e06ba0d6c187035916e617e8b568b0f16e42c3457f8b7215fa2d1c5e90b4516b62f485e68ab316b42ac459d8bc216722abc5e10aad171e2f085c68ae717842b9459b8c06166a2b5c6030ad5167e30d859e849f186c12745ab8c4a16aa111c5ff044517662ff860c8653182c19445538c16154a2a4c6130a9110f62fa843c8b9b)) (q (ReplayFast.packedGroup 6 0xf8c42c4c4384da279a620c3b5075e1cfa3adc3b110d5015e02b872e8e731ce41d8875a987f30fc3ca83ab10c130fe1d883a70f2d30f61428c3098730fec142826d162d2ab61368c2493df104c4538297019605fa4d0c287104d267e5568ab905ea276a073c9a101ce27bc07289b481cf039c074899e93f301a44f6c03f011d26864fc89ed01d6268260cc3fd183205d2467c283119d30de01f88f095bb2b741244c3184da0a6c4954581883e16040bb4c1b87fa0a0c60d475f87621d7a2aec55d049123fe3118acb039e086414688fe96df0fcc29f44ed89da2dba601c28f05712ec606b860295ef12bc29748d987e605ba2e4c03f0115166619c8337063d11ce0c9801f002e052412341b388e613c2027c84d1806038c46c827b148a087c0fe8af71382024c4b082e1009e0b5c0338a5f1472122c58285c90b3206ca57bcaf71021111e1f9827b0166111a46cc7d1176215b446c885c985729140c0821e915b0a244564c178456093a607c40d08cd060e0a381828b4309b429645058a0a0d8c1ce42298236305a0ecc5a1049e08a40ec4c03896e230453d48b191621692103c2910826081c2628542840f104c22a8207098e150a600c51116b12bd61428af497d72f1429b4bcb89d20fa408d822e976309c45d887a295bf0b54192411d95be2b64089811c85432dec1508568978b09e45634bc396fe16925d8c11715bd24a614889289757123c22a411d89c22b4208ac115023a1562299c4bd09e614ca0a9c11702a52e760ba83930a692dee13883eb023e058a47fc28b11fd2dc6006801501152dbe277845496bb006c00780b696b70ad415783808027004c00480b89663100c1458174807700ec5bd4b1b851630e257bc07b0f4524ce206893295eb2b1c29b41d383a630424d6c4710965050e0a1813f004526ae4dc89ad037626aa579c269053d2ba6388871500452b2625b8a3e93cf0a1414f49c987ae0f241c149c5882e2b8a4cbc35914cd260e1f5898293170fac13589838232058a24ac495099525f613c8ade92ef132410b49038516100c4818c1292770a2c49d497182fe01ac56949618116253401e8168929b00ec045494985aa103419d492d925a27220a9c27902a62b7a49dc1cf0422084c06084bd127630e249fcac90bb924ee5648c12926f0ffc2ee493396020e7a496c9c50376279a303c60709d524ae136852a925314442a14927881a11ba492c2d50641245e16a833e92072b240ba48ff98262bd461c48b5899222d2456c403115915762ae80ec91e3018c04748ed96fe2b7a473c50b114d2396143817691b70fb413c816305422b6246cc5b10491233e56681768fc30a0414187e0919301c457948c594fe29dc2668a7a91870f8457148c1895e207a45dc3ed0fa122e614d852c916b0a5445381cf01be060c12282168abb15742da48b3808a2ed2458c579049122b606381769153088452248a7882e0a5c2a148a5895e28fa226c3f3089922862578221147d2256285849691132b6408984e1070d221e20081768f4f01145d5478f95c20fb415080a48e8b10341a0473785aa0e8a0f7c2e703dd03f617f80fc813b056404e472f85ce2d6a2fac473058117761448c0085a3015c168452f84e614ba2d2c2710b4916fe2348bc28b3b01545e54037806e2ec22c7c04716b9088e0c58222839b06240e645538312154a194c2ab065115c6155859c87bb100c1ee425f84f2097a2b7c039178915a61f48c028a930bfc5b74461806e118229fc27b17d50e5e02185dc80bf017c1cb450785362c6a0c1c4150305068e23981a28a070c6c5b8446f80ea17d2233c28b1596188c20183dd02ea13cc09983a0889b05b40b7809915e1111e0928170888316dc2aa43dd851614d21ecc3e9023209e40b143d388120a4429f41838526037c0c1437f87f61072188c3f907ce1072169c401026e05d215dc0c102ed0ae620a80d715a5097e1f68164847f151420485090a79081e283850283df00b422c85f108fe11645a1802d0bf217dc5768b2105760ea416941ed8056116c2f841af80aa06ba0d1c04b06fd067618a8b7082bf23e448482e511fd03f60a88af6817b02f439b81190e8902f608f811b0e5d01b623784b080a7116415c402595d214b2002c00511e9002e1708af8800b2444002819d00160e2447681b911e1002e1ee83d300a607bc0d1851701fa02f40d18977004a07bc005898307ba014c1e583d307b222ec170819d00da229c0af814f11cd068e306801904bd057e02888b1132e03942a48b6680db119c03640bd87a612f40f7805307ba02f407ec311068102f602981a2801705640af81ed001603f419080470179068e1ee83d3097a0d12005c15900150676012851f114102d60268932800b24441c4800480db079c0d14005800a1102029cc3700da15ba002c025047e1194002800900da113402980e301ca02d44564053804a08fc11d844708ca25f4002807512e20e44179892d0056053c02982ce800b009411f823b088e1194496802b12fa053c02983d307b208f44c583a1033a00142b0808105c20bcc2fa8970800b0e4c0a78053164215a42b88b2d12e20dec0fe8207089a001409e419d804a08fc232815901c6067422680e5115a002e0f6800a8adf03dc0ce4465837e23b21c4c1e7096d02d60ac815f016908fe1c4823f1129113645c81bf1165) (ReplayFast.packedGroup 6 0x83406f825b0a461c6449d86988007091407d80010006253c230898708ba002c24a894103de2cd413188ae8007091402284950002118400182cb07b60f442698943037a226405f833c808b0004230824501f60b2c00581a7041e011401985bb16422c142698942808b083c4558931008a000c00082cb037a223403180ef02b9098e2de8b9281f7149c07d896308d6098c258896484c703ec4b1800112b60b2c29383db07a2148c2678967128e098624684cb041a0cf2122c2cb00022a920f7c2cb034f0f6c59c40fb8002256c4a381e709a6259205fc03f00c603cc0ae405b80b62e0a04ac0011209000e00086b30016202416585270a4a063418f846b17990006005890b0002228c23f800317a623ec0948b2b0bee2c841be88bf012a23541228b05118d025623f8b808007228c23f800112160c74165800b07920f5c1c08c71000625a424f85f716420df4470809506de233405f8323100102561eb83c90702002c4058323007e2ea407f88f68007228c000890b03de0f5c1e4838108fe002c001836b06da227446980bf025223a42fb8b2106f9000e4518001001611fc001872e8003149407d831d012a258c0008897121626242a485bb16422cb44c68515131d02560008095111e06f449a8947092a079c4b384cd12c90256292809501f711d45e989c909e1025618e890b00020b2c19183c907ae0e0404a84a908e2079c02488d101fa232a04ac90b07ae0f241c0831d00020b2c191847f0552002c04a895312a20dac37d888d08b215244ab84ab0b7614542f684d712a90256485847f000202544c982d11131025648583d707920e0418e800105960c8c04a80fb0a3a227207dc00b06d621aa04ac495012a26b444d4095899a12544cd85150689000604a831d0002243a05fc065007e095c1e485c9017e03ec0b7400192160f5c1e48381007e002c23f8c71000225a40d3837d11d22ea407f8952834f002c2e18aed006e234c02488d708e2098c5f340018002098428a8957001611fc485837d0b862bb41eb83c9070203fc46b81a684c325641eb83c9070200fc485800b04c20edc46e806111be03fc46b88bf0a9616e21dbc03f00ca2ea41a9809084c323845d480ff128d00064ac890b07ae0f241c0826100020dac1b788e10bc22332000c95904c20f44165890b07ae0e741e48381007e0c7400588eb071e21cc290800111c2244c5d44001871e002c1db85d50ba62bb459083a500022d9a1dbc3d105960f5c1ce800b076e2512475c8eb175203fc4aa43b78a460194475838f076e2e5c290426184b60984099824692b3242c23f83d707920e0418e800b00ce08f44ac837d0b8a17644b6836b12d6135c637496d87220f4416583d7073a251601f800b128925661e882cb12160f5c1e48381047a0e74033803f063a002c11d88eb11c20e3c1b5894590e6148404589138a460d5c2a34801901613a440048d7807e2dc409644958a4e148c104849491a322640f3888c88c3149c61641a7933a25b423088d6809301240d348a3863a243a44fc1e712251c7607f80928a3b06f44a242d18a9216ec59082d0868b002c4b3898513222664016845d165a170c57683a5006e26545e988d0863b0c7423585270a4a0634250845500222eba18ec31d00160d14404875d00f61e6a1a2c71d01ee23da18ec46b12b2147423582cb07b60f4418e8bdf0bbe098c61b83448e3b0f44165846b0bbe2f02131c26304ae31ca28ec51d0e3a227c28988a28e3b2274447846b0596002c293852507a20f241eb818d09e60e04449839d06d60e3c439871d179b128422a49598a4e12c2005c9590016240444282f312152566005803f175e2f545e6895912e531ce07d80ff03ed2f360058bd5007e2ebc5e682e7121d2f364ac896297830f6c1a2400b9782002c47d4bc197820bf418082e1179a01a44494bcd979a00fc4494bcd812222125e0c90f175706342358baa97030e3c16645e180922f320ccc1990bc111861738460965f2f045c045978b2e2cba5d5c5270a4a0ac45d54b35808a07940788b34804f009c075808283cf149c0f349ad8a4e133444c81e783ce26b24bfc97f05ea224a286c50d073925664ac82e705e2257a4acc96f05fa2562638c45908ae25a24f6c06713d92d0e22c82e7168531be1c7848909fd28a64d581bf037a28a2636c46f065e2cda635c4c3068531a61a780c70b01319e14183fd1629319613b84af004916061fe83e50b0104c60988ad898bf04644be8aeb18bd318e0328b7c987700ac61d48b383ca22ca597c48b165d23b613688ec98c32dfc5614c5f874e0c4262ec28507fe2b165628c4298b703fc0474c5987de0e02583c3fd083e2c1c1ee4c5786920d3c3ae450784ce12bc2834c5587de2b4227ec97d09fa05d2629c5a509fa0b4a5fdc3510a81174613684af0ba22bca30ec56909d218720f6c1bf03d900ee07c803a91770f9445d414584e205120e9c0dd03a52f760de8bdc90ab09b45fd454d80b615322f9c2a70be500961f280248f23314c42a83b10f21314e1da83af0f293146287839c96130fec584841c939b273417c89e0989f0fec1fe83f90ff531361f2841c98830a0c16948e5818e23921cfc40d073d0b7e03982de8e77310439d4c4b87f62c52624c43f05bd311e2108b1196220922552c3d107b60cea3afc30115491cee3af873a988b))) (q (q (ReplayFast.packedGroup 6 0x14ca18ec01d074a0d3c32342638566009432b86770762007437586f5068a0fec36684e104e60f9429586170c3e2b2c2d68263083d0ad61a78c4685670c743724263856a0ac415983470676103420a8262863b0f94588831c86d70f9461c431d856a0ac4159841d08420fdc1a3833a859719ac1d88726842b0d3c21040d581aa0a4c0e7821904290a96133829c84c7195c37a86930af21bba122c41104c5057e0af836b003a0a942a3824482bf057c152c20f05961b7c152801d0dea1a4c1458657056a0ac4159835312920cfc37783e501820eac61342cb87b61be415a82b105960d4c21842cb803a1064165853f06390b2e15882b506a60cfc06c80c1059611721edc41507b50c7622784430972151c18e43db82b6007415a8263054a1c14360828507b60f94261891516122b8c1f983f489ef09ac4f3445d89ee117428e893f163517261448c6a8b7b02c40f9427584ea260a1fac26107e915e614582d28a9724b40dc81bf152511862308a30891b0fec1fc872c841f083c1b5444987d20d6c08d861c87eb1bfc1d88658870313a450e426381aa098a1b6c28315e50c7618e8a7a85970fec1fe86a8856b12f4165844f0892132c0c0836d07ea18a42c2820f06d60fec15882b50d320a2c0ba8133073e1c3c169866086db0b2c38c434587e62d6a165c20f06d60076372801d06da12341f982cb07c20e04588834485a3022c190401d803a2a2a010cc41159a309200ec2cb112a0074326868d0d221a4c35183e504e60a041fc83ab162d0076165801d004209841688659026e1c02168c51f0a9500861fe88950826008400c82cb0292148c2bc8acb0bc60b442de45338a6619622dec8e3118610722bcc3fd084605d414386be8a970ac41578353063d14ce1d58700803b007429986e4803b0d1c00e45338a661a622a4c3e704d6319a299c3e50a4b09b46334345868a1082122c2af048a295228ec0250cdd007620982b100320acc00e8b25067513de012866c891b056c24644f5850e314a246c52313890dd65bd8bfd06e908be117862104962b5a23ac4e9141d037e06f8a0685d30ba44dc429b84e60a6c2b4446b8af2058a230c9c1037228e222ec0250d1110962f286190ad10e9660284f307490fd66098698866f0cdc21743db804a19e218ec4af0d71098618e83db05e20984170844908860abc2528a4c87b70abc13082b1148d098618e82e505fa0ac41308a5a876f151c538431d88860b8422484a5055e292c18e82b114b10e9615882b517450b2e20782ca87230ac415a8c5087031c241d8866086db009433f426385262b4a107c025041e0fc433f420f8a820d4437c815f85620abc107836d02be098a1b6c2b112020b9c130890e84c7098c1b682b104c202fa1b6c2b3056a109421383de84c7083c122c2b114be0b94538420f841e0ac41578244804b009415882af04c2098c5238a4d05e2292a131c02504c2098c172831d85ce29a2131c0250562098452d82fd14b10986170844908861292122ca4705d6292a098c28718d10096131802504c21c8415086d8804b09840128131063a0db4122870886db29842138a70863b009418e8245121624242038ae2863b1c24130c26104c61c52165c2b1056a30ca152c35306d9098e09883ed04c6107c1fb83b684c7009415785e505960e02012c1310df209e41f68155054a083c1c8835306d618b431e831d07ee104c206841504c6107c01287190e1e1a642f184ad09562c1c14583a706b613d427b8c270b56172c0618328863b04c4107836b07da058415783b70bca15b430c831d12fa2b641fa870906de0e921dbc2b1056a107c1fc83fb0e1e30cc38c43a592be25745714263855e0fdc09883ed0786098c20f85e507030c7438442638262083c15782b50db20a84390826316b5083e1c0820f055e109421388fb11f22b8a1c8c13107030abc524413182621be21b6c2b1056610541b643718af6173c1b9436d81ae0cf21a2c34508390dae010801900220074574413182620dac2d8834705620acc38a86e518861554203833b0e321324362436b855e0db2098c2af06d604c42f2836d8ada0c7438483d90cc10dae1fb82b5056231441a2c3f907fa0fdc1a382b105661a8c19e80d7069e1902098c3ed083a04c4168c70f07561982098c131056a2d34284871882630d1c15781310e120b4418ec56d0c3222244be4131863a09e42b6861902610c761a382d18c4e0acc15a8b4d0a662522165c56d0c3225f41b88ad884c30abc15a83ef04c2098e1c184e10226236a130c2af056a3162122c36b06da236a107c2af14a9083611b8b8c83df046c08b87b683cf200c3d981190ef5069e0338b7c8107014407483070105057613b84af07ca14b2094c45d172502fe05f8a6914c20bb452c40fb81f6287c1c98a5c81f70e441c78a2281bf037c500836b141d037e1b7836d14a102fe05f8a6305e2295a05fc30305d6296a04ac42b0a8d000e1878af880032f5400080031756252c0018001175602541a3852707b60f4429181e712ea133c13089788007000c48784d3012b025400080bf12e6147c4bd40bf9756243c04ac095120a00044808333122902562668003913e000a022c3a50c0204a2005c31301fe27e2001c46112a1000604a80010596149c1ed852507a2148c0c68245000611ac246845500222ed4265833d041e) (ReplayFast.packedGroup 6 0x82e52284510896082c14884ca8a3309ac63044f1801e005c00f801b069e2ba2273c28518950fd616a83f489c71af426186f088fb0d3c635447584a206440c682af03f203e43588453831e063428f85ec855f1144157443d84f20f94630822d1861091e27384e3087904be33d812f08a61b4c06f86511586317c2b686d50bca0a741fe82470d1d114e15083e701be198c561859d0ada0a0c2f2869b0622091c38d412f888a114c278801f001e04bc05b867b031e063436b871f09d2047c50a8a17143a1ad40dd851f14310cde56e8ae0817702ec19b860288e70d541e343df8a1211f21d2c18f031a2c7c28f8a4484970a6c1258bca87030f94495436784d62dfc4c5429d87620e9206fc29d01be198a14ec5c1053a1b4a0fac4af0d6d056e007801f024d052629b84cf083d037e328811f0c9102de05b81490c6e2fcc32986cb088a003c00f845309e204b406f86e68293056c05b814882b71114007801f08a6049c0ad84f10ba607d433886d302320e020fac1f502360a7608b868083eb283c27483d30539056e05b83ef18122fcc31a862f0c621154322414987e22d4431c40df823611d205cc3f117f502de07180b70172114422284b1030201b40ad818d051e15e4573827b16ba087c0fa40b986ce15145fd8445001e0b241f783f101bd02de222800f016e0b245fd80b7088a003c16240b787be038c007801b017202dc1f88bfb0bde1ab205cc3670a8a19741ef80e30292003c00f801b016e02e41f8827b02da04b428d8bf0829305242f043df87be15f42bc43df86ce1514071818f001e005c00f818d024e037c1f7838717f6146404685ed0d61037e00f800f024e111422984f10ba6037c30e436781c611cc20383f117de0564007801f08a615d409685e906ce05b412b827b161a0f7a239c60108e6007c0078127088a114c27885d30c3a2bf406f461d8dce0a743694601881215d42e9844508a613c400f800f024e063457e80df16921b4a06fc5c101bd174e2e986628bdf112c222818f001e005c0c6808f094a17b651489ab146a06e451645d5889611140c7818d146228e40dd81b914ee2eb44e04473880e15d21e9c54507a50a7634084550e45052600f80170292063c13385d5053a16bc565862308e61a7c3948c1316360f7425e80c109e6097431f81ef0d8d11ce2ea8267053a16bc311818f00421a941ff8937180a1a2c279828d08e51786365868f0daa176e13680208bab0a0c14286a4848f063c0c9828f028e143c1234381870215142ea83eb05421b2c23586da8bab19c4339868509ef0fa42748c3c8703174c222845306d213c400f800f024e13dc1c0867089ef1754365898b0ada16c41e984f70db51756274844508a60da42788a1c8ba7194415086488b83046408d86708b3b09c45e14593881e30022c5c8cf049115e635880e30af2038c1104579831e28cc0c68a2b001e005c0dc808b135d14fe25787508a7b30d40ba448d850630d4472445d8a8a1024284845d181210bc1e2848c8a670a0c5e24527826e0eac60c429381ae2d52008c2930021147623385ae89db24cc19f8133097a240a26ec3ab0839105620a84b995a625c419d44b387f20e92188c3ab062110a620383a307420ccc1e28428892b09b445c40dd839e02b406e8c10891b0ccc1ce446b84d611ac27b411d8ada186408e447d86ba2d3222ec40f0a791156142844f84ce0fb45e1401188162b6c008817e889b0d44217437587d6047c1ba4443898e13141594431809e190a1fbc1eb09650fd65808b4c87b70264021801087af2b4c128816e87a7142c1e943d189ba0ddc27840e994ca27ec07489be874b0f8c20e4391880a2e2a1a0c413065613141a0401180222b521a2c01109d9050e0088142840f0044103433b802211320a0c01102810c860088af085a300445bb42cb80222ca2159c01108a9008e008802285632f7404a40f581ea23c2131c041061e0b12130c0e90b8106be1f4861c830b0104161406d80da0b4204ac055187501b647b8923012a098c1598185035e098438e806c84c306ec18482f5005625bc199898504c2167419a88b684c3164c2c58b1d099a075425b898080db149c44982f105fa22444478333113613340368898835f06ec240849f0bf217dc2fd858b0b22158c19081bb00aa00ac0d78c3b0bb607f40718afe830b248c29180950a2a146c13181850566098415888f3123a246424a84d7122a0b2c0df83218e3a2212165c47d18521abc40682cb0bf10ac61e883d7064224f438e897f056225ba190c3d107ae0bc417e830906421c741588890864324e449a888b00d2010462d42b38a360aca04ac09512450c760798b0e85a3098448742cb897e17ba04ac3d10792148c04a42b38002116c22b892e856308ec1d0846e855f11142584263800223ba130c51f1245083e01e8065011907be2aa8acd1159057e1a78b148153004405780a8804b07bc0f3401d987e0072006c00d16a50076431886707521e6200cc353064d0046107815f004a098c0088633003a1a241f2826d069e0062008c261068a004200cc3fb04c60a1458a401184c60acc00e82cb050a0fec1fa815f0562006400882af07ca09b40458321068e2c52130c4e1003a098c1f2892b0c2e187c31185ad04c20fdc1c8848c84c3098c159826102be0ac400c8011055e107c1a3831d05a2)) (q (ReplayFast.packedGroup 6 0x28dc237838d0932249c033818f0006294c0138a7508b200ec0db837b13f6074c5378013142208ec51180590be5004e01e8c630046043c1d0400b805628bc0058a79034a290a005c02b145e00fc0138a750006294c2698a4314ca002c07f8a5d011e0124576812913e20794009404980c2170c5c1402b804e29d40dd802b0bf20122028caed00a50126001860b14a500ae57680030ade294a013c51f1509000e01389bf0006140c53a4003804e26fc03883190056014452180030c2628da001c0710006171c2fd8049145e116c17081bb17b101460248a2f004e26fc038831914ca290c1588431146d000e01389bf00e20c645328a6f05c200ac52e847f00060df402d8a2313f607f40798a42809301c401389bf063229942698a79016a290a015c027137e0674187807114e9009e001804914ea009c5eb8a2e804f00ac001804914ea29bc234804b177a0b1452e831714ca014451b81b9164e122c511808113f601ac0134051809229d4537802b0476288c0a78a430bae03ec0284049812a28dc03a8a5d14de012451781ed029e136204ac0950ac617ec0de807105c2000c0d18a8108ae2f6204ac055037a01c4170807900060124517809501ca0c2c5378a5d0346066454040e594ca0ac407440498092000a03ac07500e20c2c53283f700ef1834521407181ea28dc03b89bf00e229bc07284d881eb01dc4df805500e2000c1638a8108ae29bc18481b081cb0c240a7877c80ef01c400181a716fa28dc0348a5d14861c7453282ed071501c60018049145e06fc0dd89bf034e28da024c477009100a623f804d14b9000e0018bd5145d000e03b8a75148600a452e804d14de000c4df83091422116c0df80710aca28da038c07714ea000c4df81bf148600a452e8a1114de054418480750c1a1df453e830b09a22992026c48108f628dc53e80750c1900a603b8a7508fe28445378003137e054418480291486246c0728a2f009a2f44540845706de17c41dc81bd144628dc03880f681cb05440f6400394de000c51780f514ba01dc53a847f01ca116c52181210b8e17ec24f81bb146e117c53e84d1099a29946178a78824301dc53a847f0082290c1be8a2303f62ea418c80f314ca016c4fd40f580820c3c5c840e58082290c03b8a7505c20bc41818a5d14ca01a462d400394de290c03b8a7500060bc41818a5d00162992001ca6f01ca000c52e40e59486069453c807714ea0394075c4d314c9039603b8a7508fe11dc52187a713e20104508831901fe03d44f6808f13f628dc03281870a9a288a03bc07714850206177826080ef01dc28189be80ef29bc0758a110052054403b805193f611a40288bc9062e177c5ba89f114fa29741798bb880a327ec03c8a6501d20c140288b7514b9014602880810ac22c845828567146e2d9453e4077942229bc0a8802901d627ec028807900ee288c039807114ba28dc17980e501d21402072c46917920c5c2ef89f1177229f203bca1114de054401480eb026601e453780e5145e03ec51b80770372123c186877d0b7e0c1453240fb93f6014403c849100ea16fc52e80fb01d20bcc16740e5801201e453789fb116627c40728bbd00ee0e8c07d84910e8216fc08040eb81d62f1c51740eb942203ac51b85d7148503ae0758a5d061a0ce419a8a7d14ca133c2368a7881d7290c21e89bf006a03ac26581b916d503ae0a88a6e804f122c521843d137e06e401382ef17b502160848120804f290c1588a75087a26fc0dc84e301d60c3452e8027071a165a013ca43056229d421e89bf037200ac075830d14ba29bc5938a2309c613ec5088055123624742968561004e02144f882b9072e2cf41478ae68a5b290c1588a75087a26fc075830d14ba138c5ca44fb94860ac453a843d137e06e45378055165d03ae1588a75148610f44df81b909c611a43a780eb16f227c221ec06301e62e82158ca43056227c404c80f10b1e10f2158c4fb137e0c1c07582b089f7290c02085e689c70c1453744cb85e629ba261ca6f09360b8452984c314ba0c7c07f84cb146e11fc5d2803d142216e42dd8b2106fa136611d8a22899711fc0dd8a2f007e06945d48a7914460df42e18aed025227c40f28ba689870c4c5328431146e06ec51781a5087b134c53c443188be0fde2688a7c857b11fc5a18b2b0bee284459081fd06fa288a15cc151029e28441ed8a22822308ec1198110855f09dc56e852c84ff0a141fd8bea84df0304099893284170af400c420584da30d2100c26b0b5e16c4565856d084605340b141ff84ce00820fec03d175107661f78bf080b70bb402d417984de076207bc001040903862d782a480bb09ec2de401b850207f402e801b05720644491892103260994522818d1462087413d80b70d9e19ec21e8430803724844918451089606440c9805d04ca006c53f8a8b0995006e0c78a3908a2111400b801b040229144fe80e101ee299c26783f714f501762bc81fd0416017414884e280bb063c51c820b0af208044fe84c303fe247c13f826d055e15542d78acb0b520174512817302f20a44352405d8416063c51c848700ba2e1c2ca85d909b2174c54244d989b213ea2e9c20b097a11442228517096223122e0c5af053d15e614686ab055f082c2ea8a67099e0abc53d420b841629fc148853b816e151a105c4510896082c29d828d0995) (ReplayFast.packedGroup 6 0x1a5c20584bb015302a438340b5981a19f42018157055a0aac1f685ab016a15dc4c540958c7603ac32f809501021bdc05c83ad07661c3438380f58a1e01da075c63b0cbe020437b80eb075a0ecc386870706ba308a075c65f010202e437b40b584da0aac15681570b46187c29582850b3e160c2da843b086a0b4c15280b516e613aa008c27b0afa02b40b680b3002102e607182a7055201f44db8a4b01722962072c2c30582002462440b9808201a404640a98766027a04ac697012a19f40ab80b901521c5a05cc0b90506055c13682ad0556155461885af0b6213842d5856d0c3210040b1870d0226315438385690da102e62a280e481030d44040409f854e0ab41f5811906e2262a040c09f01021c1c15086d081030fbc0408b330d2d0206040844c81070b5430a8948810302042a280830806100439580b90d0e0b54379828301d60d9c39240eb8e56143c1c840838102151407580f501721a1c07b83e901061a0a07bc157011d03d607580b90ce903ae0ab82ad05560fb413c85ab0b3e15dc2d786170b0625f44c1852b022613840758137184a1ba462a86ec81d72cc40ba82830de503a61f8842a81cb169c36140b78a122d32040c6e30102113205ac43b0872189c27f83dc810302040ab8bfb07c202dc2a280b517f60f1406fc50f169902de5fd83f107c2101c1a884bb02ae0ab415584010b5615dc30b892b016e1514392868706de25f205bc2ab02ae2fec1f082ad0802167c2c1862705062e7204fcbfb07e219f2040c0810552027c38640b58e5602a6201808e813f0b5452c409587da19f2047c2ad05560f042db8c42810b0b5427640818802055c15682ab07a619a414580810782168c2c38629182612f41a882bb078d020e1f78bfa81030f845fd407988222fe2014c23d0412150a005c02907e6056416a800a80ef00a420683f302b20d741ce8b4d00170b740368b3706560cb4005407585560ab42cf4071876215a40d7861f077e16b414e4067807e095404f4061881600f40bf405f8036049c09680ad11b1016e13d816e80af073c10b402b8b6a16b42d78623050a0fec1f281490055014e02980570ede047c3ce4057822e046c3e540538f7e1e2c08c8844804f08b4303819a8017002c013405180161052026c00b07b5012600584428023002c0084045801612e201fc00b015100f600581428073002c103403380160cea016c00b0281008e0058320803f002c159401b8046002e00583a50d61005e1b780350109003e543800f152206e44f2400f837e06ec4e3400b8d62006c01680f301fe002c222800f002e056c28d801f04c62e3c580838515f9007e1c3812f0dc1005e00d801f0a4600f400b80390435005e00b801a805b114c005401f981a151a00bc4750435002e00d818f031a005c024800a802f006c2258445031e063407f8353094a00fa005c451088a12c40c7818d00160134281801e8017002c01680330036063c0c680f3002e007e0298a30802f112c222800f003e129418a8127171e2c04509838301bd002e00d84510896111400b801f009a03fc07980f900a201142528315063612d428b83f50bfe07d455e8aab156e29e40058a26808b0114028405394ee06ec51c404588a2111425a804480a30634518404d831a063c230404981f21182022c049037627dc0228ac08093063c54a89f5008b075c35b403f8a9624b454481bd151900f60c78191052a25da01dc28908f900e60ac827b15cd00c61a78c648037006c29d86e10062006c31c80b70cf613c438886b10a92114c34a80790c0603042ae4031843e088413d8159003602dc2a38523052a2b9a00dc2210c7202dc027834f14ce17543568a670baa063451889231242063c51c8193003615e45738b6103d627cc53d80310b12164412481ad0b66120424384d48067063c0c6845308c100b60c8818d04f607e2015c3e50929009e1a2802680530d7420682db0a19009e1f9832115a1004e121824104c9002e171856f16be017a001c00314a6009c53a800b05fa29ba005c0270006002c52989bf005a29d400980510bf1004e01380031486004c5298029163229d2005ca43004e29d40198a7901d600a4005802714ea000c0158a5280670694517803314fa117c51b802714ea12040018a53007200a42fe8a81008a29ba019c02714ea000c529802900161344532802b81fe0c4c53782bd14b900a6005802714ea000c0148a79005626fc2618a428057009c53a81bf14860e2451740299486002c001802714ea00a451b81bd098626fa014c02714ea00a451781bf137e117c0194029804e29d4014860d006500a648d891d00122efc0d081db0419002e00589bf0052247448d802714ea290c0de8a37037e28bc1c48a79099a29f403b82090012086c1198237177e2eea014c00314a6009c53a845900762974014849f009a290a014c03b14ba000c529800b137e00b40138a750bf6158c014802b14c900a60138a75007629740148a79066600ce2668a7c805300a44f88b99148500a60138a750006294c00589bf0bf22bb42fd8563007629740198b850052299201dc00314a6002c4df802700ae29d2015c08313f60ce41fb4029866a27ea009c027005229d2005ca6f001628dc0138a75034e2844521845f14fa004c52e847f0006294c2dc85bb16420df42428a23063a27ea009ca430016)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c0a4806f07ca056c00a815f1872002c3a583b50e61005600a815b029201bc0afc73b06d5056e0378758829303d4037814902b61d0c1d8876882b7051c03781490e720a141fd84f31589052620c83b6828f01e45a64135810a016a096c3c5176d03ee1e2805a81932ebc5ea8322803f1284251801e80e3046c038409d86c6137a042c0ad026901be07a809d00de217c14183fd0f4a02142f585b7054a213a042c29d10f5002e1ae800a80df0274064806e80f309ec1e2836500b605b4059812c80df027403783e500f2161431480fb07b901e658d80c100f20d1c1a5808510a501e61fe841f00f2178a037c09d188a01bc2f18acb0c462cc41ee84f3026610641d183b705aa1e42064c3e505160ff4064414590b215a441c409d828a1fe404e87e9028b10642a38c2a828709b4273406f87f6107442c83b10f25005613d83f300b601bc0b64009802a002409640818246020401141358166006a08ac53307b904265988c1309ae120c06281090242049207bc1db03c6099201dc03b0f4100b608a802c807700ec25b88a1103900ee42d8143007603dc04f8763026a04fe14282830ff504d60e7826d053e16bc2d885b31596188c30c859b0e1621fc3fa8c1316362cc425e84c1097e030406180c5026a0a3410b884b101e06a403d81c5038213340cb8529027e00b20a1c18101ed00461f88010805b00b41234115805a04520a0c02d0aa1001e0168006827f00b42ac412f805a172a092c02d0b990486016855681ef216c01d80f7096e0874452881c81ef03dc1f688b1109503de3b180f707a620c443f81ef0fe903de3e7804384f6010a076c11909f903ae0a78a24807700ec43e405184f6014204cc26d05020a642d885d1095e072428383bd02f100ee3d0885b00760f94097403b90b600ec04c80eb01da22d440e40eb81d603b6022887e81d71d8c40e88310aaa16d42d68215076209ec14b80f680771e8404c8181106202643b1803b0c0603043e7885b04f20a042aa8c610b6616d42b585ad069e03b40a88214807706041f287cf007603ac41b834f014d03ae2aa85b50b5a0d3c075403b90d200ec41440f780a221da075c3e5083e0fec43f409990fa026444a83e50ec6313c07b80eb0ec6026407b8c4f07ca21a43cb828b0a8e0d3c0188581083e2c1c1a188170182178c2f284f3097a2b2c2b68619166204cc402825d00f606d441e89c1028a15a404587c7088e218207bcc4f07ca1fac3fd826d050a057a04cc76307ca1fd41fe809901d70a0c064c26d02bd0266098882880870fc45f1816d00860186147806101322b6a05ac285158e1772015c02b0aa9029e13c84e680b30164064808f8ada023a04fc5450b4d026e1f285d0811f00b413c83ed12fa0594084802f014d02061658c10808b00ac621402d811e1c5c04f8707010200b413c809f016a00b432a80451306046404d409f813e239c075809f028e164a075c0eb016a132409083f901ee1bb2090c02d0cbe02d41f38155055a0aac5cf83ab0e1903de2aa86c881d7197c01680b50b6a16b4188870d087210ec05a802d0b6a16b4188808f086a03ac1b485b10ada0f9c2d2861915b213ac302860909f2142400140eb8b6215b4016827901d61ba44c1865481d702d401683e70b6215b404086650b4a1b42040c0810cbd027e04f869681c311a4024409f805a09e4371802d02aa0aac15680b507ce0ff41e085b71849023e371808f0169026e2bd85cf0241020605a802d0762027a03cc35d181d01be0b3812501ee0134019806f00f100b60408713005a19f203ac3d50e89011637483b10ca9002e03b800b0c220e7a016c0eb013600b432f83b10e0d00b61f282ad055601d407086690caa105c14b802d008a199c13d83f90c9e1744257824d10a903861f283b50756038420b8297008a09ec01686ed0d7604be25782ae805b105c016850906ba02a41ce40e18e0600b4395407587ca0ab415580750d4e1bcc36e815707fa0a0c2d580e080eb04bc1f282ad055605040ab83fd0b5601d42d78583027e195433384230726142c00141418c960eac350413f87562ab4376412f8a1201da094c26d07ca08bc1c0409b81d6026c38683ab0cbd023e1fd853107ca023c0408547123d0276136828507f60f940af409b87f60f9407582ad0556197c1da83b101ea1bf4610869d02ae0a2c2d585e307f60f9415682ab083e0d1c04d859f0c4e020e29a853709e612f4041409b85520b5447e402d88220d741f98159013a2b440b6838302d613bc1288257057e0f440bf809b00590276208835d0246049407b809d005a006c16c807881ef10441ae83f302b205f456983d7005a096c5b440eb81ee03ac05a412784f62fda075c3e507f60ab415580ea82430a9c15683e306e503ee279807681ef03dc38b86e30102048438980fb0d2e2ec431d4121816a048407d86a1042a17942f586190b6e05742aa86bb116a1b22090c509092e04842da85ad042904862aa86c281f70ff407d410f84f605a207dc15705560ab41f28b9e80cf034414783f302f62b4c09f83cf007e019c05c40d181a2307a07bc0b507f20ab415583e501d7241c5cf40b980462db2027c547009d02d6389808181021b8a054c603067227ba04ac40516b1020604a8c0d0cbe02d404086f70e2e19f420485450aea02a205ac355181a020437b867d016a) (ReplayFast.packedGroup 6 0xad43a6402b87ca0114005802b007e01cc1d585e50c3205741b58067102900fe0058045005601cc2f283ab0ada0dac01f402b90b600ac0c08830808b0f9402283ab00a60dac3f440458016011442d406780a2051201fc0fb0f8500ce0688067019a00cc05c802304a602bc01f803d06c101d6274822880e70fe426e406f822200fa028c28f00a1017606980d880a70a2c2934031850e149a005c0cf00161e940058015808a1e4a005c00b180e10642a38031002a22a2018c00b180e01bc018800b00ba091403a805301362082029c0730a1e091403a807707ca0fec57a8b17097a014c0984075850a0a0c3fc405d801601bc0e780b104f608640fb808d094e01740008159051a0834109407384d2099c409403180e6005440a8759001600c460383fb10bd01ce0058075001601bc1fe8083102a05746328c070c3201ca041c08b01f901d612287e880df01d40378083002a1ee400580a503021eba052c3fd06da16bc2da850f159616b4211829d02662e243e6408380de01d4005808303020f9c00a874d0fba0a8c142810480eb01bc00a800b0eb220543e183e7014a15b40c087e907fa30746038073868e01d442f406f80160914037800b00e6043c60387d2821f020c082cc070ff1020e13583e707fa0a0c0418b1680e70114037c00b048a1f0c00587e907fa01cc42c806f180e217a07dc5a5107101be1fe83e701f6107c5a7806e81f70d742f185e508ce0f0c08e40f580621e02070c39b0a4103660438104819f301c005408d84f602c410c8ae5096209ec0e780b1011901760e7805c811709ec0e780b10432111c02e855b15c9020e13581691849014e06c80fa806f20942d287ba8017014c01b80e1021e3084041816b07ca022c0a180cf076a0ec43f7800b10d5033e1bf8b090bca186426785a08107308401b810f0116014c070834705aa0f940b580cf07f6020c314862b0b5a16dc14e82a501ea002c3f240f5955a1fca067c7f9019e0ec407a887a821f014c0708347006e048c610804d0a1204d4096807707ca043c098c3b50eb5043e1fe810f083904b61a487ee824703841a3804d0245014e01b80e1025a04c420c812d0a8e00dc0b5826d081a038416a8a7108360ec4029835d18a1014e02980b5105d04b601b8c2102d603840b7834902da04d43f7855502d204b20b7c0e1068e0132098c1350262050a0b6c3490f9105ae0708347006e1e14091802b009a1e92014c295005105a61f3820082bf0e9c259415b875211220a4c0150075047613c811c828f0a0c29e4143869221c209ac349105904c61fd83490f9209ac05a405381161f4c0298518825b0d243f78b450f91048e1a4879a821b0a0414187de819f306c1378c1881170a04142883480eb189c2c183dd18262cc458d84f3097a04cc0608074806f038401b806f8692214a01bc0e1068e1e4c610804d0832151c53883b10fd200dc42c404d881a0b542828509016e1cdc30a83f506ca2524026806b098a007c037801b019e022a07ec83900e22162070cc2101c203f41f285250fbd03f641380e187ca0434070810d01fa308409187f8821b03f4610810d07ce31143f4885f00161f0a086c5c910be03f607e810d07fa0a0c09683e5083e17ac2db82a5104904b608680fd07ca048e1fe841f021f11042f5410d81fa30843ba87df0aaa16d42d68421076a0ec43f783df0fe503f641383e518421fa414383fd083e178c2f28acb0c3205d40998593028903ee1a9891681cf046441d40e187ca050a06fc5150745032628a83a0817f0b545c740bd881a0cfc19e86150656124c29c40a9887e2e6a053c01f064902360fb847103e501e61ae8078810b0c2417e89ca80e70a7457583d880df0c7c020832480bf0d741ce807316b1014e43d81190f4900de5a7885e802b00541ae803701be10640294037802a0d7420c8037016e151a029cc57132d0126024805305ce0ba2029ca5b060226ca024ca47149a0bd44d840378832151c20c835918ae301c10f8a3a802b005420c805305aa0124095840d071a143c282805f00060b845cb8a7114be122416685c30b8a2bb42ec8c6f0866135c01b8a8303662952029c049002a04ac20c805300de017e2a38a1280a7012400a812b08320f942a3834f14e2284c3c88053075e0ed43b980a70f51012600a805f05aa0b842888003081a24a426384c5180e14c4095838d0a0a10dc00f80490c1e171c046808500dd02365048b231405021639b8c21011a067c10f88c9163e0212046c73705aa308411d8ba9019217b4042c12d03ce009408f876a80bf0054095805f0e76281c037c0bd0e921cfc08b875680bf005420c8509180e04ac62b8359140a014c02f8a61075e0ed43bb81310f0d017e30188a701522bbc05f8a6116060b94524404d85aa252449280e10649005600a805f002a04d402684190e760d6462b8a60809b0054026805f8b261424207835d073a01cc1f9844704f601bc091805e80df09ec0b6404d802a1424207841900de04d4026835918ae021403980e701662f3c0468a0514c226d407e8a4881cf00540378135009a043a042c27b073a05a41b28b0100d60212026c40f08320434107804d00e602141ac80e7067224a2026c509081e0e7407d804d06b22c0209ac509028d04b63ff81310fad01be00a8509081e0e8c09683a105ba0d9409a401580de)) (q (ReplayFast.packedGroup 6 0x2400240238012008a055c0091181029e0048778814b002443e40a38012219a050c0090f61027600487e6813700243f6409180121e62045c00910a1021e004883e810b00243d540818012201a03fc009105501be004886e80d31f24438885308aa210a033c9c101d629c202fc0090fa1015600487f6809f0024426403f8012013a014c02900be015401f82fb15510156183875e80a312bc40d403980121d92019c4af1029007e0048878802b002442e400b88021232004c0150012007c019800b007500ce1fc803301ea00cc034801f07ca1ccc2e88281112a1cd2019c0690292007c1f283f9010a2c4420f402d8066039c00ec11702361f1200dc35b00a1002600f87930012225400a4009803e1e3403f801f00ce0024141801507fa038c3c2865b0116174410280910072142c3cf8781084605dc1a383490ee230c401a813301821e6c270801b06820d7c04382d7014d005600f87a5003e0052004c01f0eea060400f8793176201bc016800900fe10642a3801f00ce099c00583f90f0a0a045228b1700aa0072004c02d16de0022016c01f0eea00b400f87930102007c04d83370f01026e00f8770810322d400f877101aa12f404e402d80de007c3c98081003e1dc403f8267003e0fe404d878505020a7c28c85b10b66166c32d877f186200b424a409b803e1e1420f82810135027613f87a48013002c093800901ae2c2c149405596de086a016c4d309560554115822d049e070c0e381cb00aa06ac016409b84e22c4a048c3e504ce319a042c0850045000600080f680eb0fa403a4081803e0202033c3e5004500d60558066804f00d4013408d83021d4a045c42502bd01fe005807e81030f9c3b8405985de2ac200ec419003a01641d383ab050a0202042c34f0e79020604d878280ff007c3d040738a7e2b22038c5ed0a3e1182037c01f0f1901a600f879280b30eac1d387a880730a0c2aa85af0b622b2c0bb805902e900de14183ed0ba10016408884d0072001410c881e800b0014601885d04ce00da01cc00503aa230425b80230a8e00e45478195109900e65f38be5174e286c56089eb029606f4513823b152900a602f8072800b2ec401c800501f2148c0348219096e23045a38911102217b410c80f10a46080c10481b500522f841e6827d02ce01ba034c0f9043607a40ee81e5102217b4106890d08ca220a02fc05f010a00fa02fc2f706060c144e74005800a00e628f8a8a805729ac4dd8151141500160158023007208ec10c837b000a03fc4088a8b01be0d4c038807f136e26e417889b2809b281c4ff814f134500e600280ff1022142c14885ed17aa104c1a98543066601244374005810203cc01580230a1608640028a8b0a3600e45ea884d0fee217412581ff082621e443e805f070e01345be40398a16008c045804d017a01a4048804108f200e4113809c811721343fb885d03fe21f2041c9dd133e0bc44e940818056008c10c8101018221343fb885d021a0a6c2c5887907762dbc45887d080e727344ed407190ea1fc442b81ff108d00ae44a821a800b148c25484b703d6077c40880050522099411a8a8b0826086442e8023005603242c9807900e100ae12485af159600aa038c7d110ba04341b38878806f22043fb8037106500ae3fb802b10f901761a9805c80cf07445ff40538312062c2d4405189d20dd201fcaa715720bfc4ee4037880602d2019c76d0f2a047c3c440238f460f4c01140318a1208fc099842880471e943c9803300621e8c62185af0c46008c3ba8c2103021e8449b878480471cf462185af0c462b2c136865b02ae100c56781ef16620f7460980c1018a030c3c2813309e6120c25e84bf04ba06d4011879f012a1e841c980370f02088425b84af154500de06e801a80470fa461e84e5006d006e2238023044a006a01bcc430b5e30f426b81250ae615c42d58395021604f2019c79300620a143d1855f0f0217441f4840706aa12ec3cf40318f4a00c43c9828504da1e8c32d87710e7a05541f6878f188630f424a85af0b62138425684ab0c4615b40b18165022602840198775006e1e140c187a107fe317429b848309ae04bc3c68553182d00de49b87a118aa1e7c150878c806709b41f68c430b6215b40b280a10146058c2d7862315960a1424a84ab095a30f4201811502122b3a018c793050a09b43d1877107da17443c080310eea2fb461087850f420ffc05a403184da100c05a878511fe16bc556402788c6009a00fc01f006e002c019803107ca01cc2f285eb0c3216dc1248144806300c42f585b7049200c42f2861900a2019a019c03b109600cc038887680630f94039402b98822684169401f87ca002c0158037003e01cc2f285eb0c3216dc0ae80310fca1fa43ee815b0aaa00fc3f9808b0fbd00c603985e3159600ac44a8030803f00ec42d87f510960f94136828304960ff40a382050ba20a940bb8877162e20742da80c107e60ed40a6850b016209ec22385ad10da04a40b8841f09c20d1c1af8341010200e400f80870415011602287c102361f32022c1170232212201bc02b0016014c01b80450f85019e0ae8814806f0f94005802b00a601cc2f2856d0b4a17ac2db88390aaa225401b4031988200c4413405387ca1f3c425885b0b3a0a0444a88308057002c015887f10be01161d583f91622313201fc3ab03fe) (ReplayFast.packedGroup 6 0x961aa8006804302ac00e401f8646012200acbfb000f007c0388023000e0054012809a802b0054016827300e20084011402d80e2008c04385db011500961368021800e015401080a4803f151c00f80390002291200dc0010082006a00fc0e3000e00fc0118071007600542ed8054803b1d540118039003a0f4c3b3401d84e600743a680390eb2092c0178760803b1d643aa801d0ece00e401184550e8e010c3a880990119007601c8545017600e200dc047020d00360068079015e2a7a006ca9701062a6a003c0c9000e003400d80b3015a00f200dc0230036038c0068b4b0039006e601800d003602cc00f401b80720184006c00d003615f4601801f844201ca006c01b0afa300c0068023003b088425b89af147e01ec016401b9806008c01c803f0c060164038803b009e056c00f83f30172016c06d807c801b003403281fd129a186a006c40b16ae05fc031825112c100161cc82de8003001420383550976006c00e800d0002008c06b881710c21f1c13a857f0c42006c000800d15c2205a00ec00507a601fc00d800d01ae000400e88230fe600dc3ea401d801a01fc00d813f0002035c011826d053e16c42b68983018500360028b51000212dc0028c0d003a008c03f83c507de01c4019802514d601a400687f2804b00141aa80bf169a0b540798024806701c41e28005181a101403f8001016202f401980c1050609e428e829e803b0074002842f000212dc011800506ae29c4034805114f5007660580048037035c0008023003603440408021003a1ee43de87b501aa1f1200ec023003a04dc200800509fa25f4145857b012e173c03a83d310c9025e00283d31081006e00d802300fe000400280d70f721eb4257852f17e61fca00dc07f01021fcc01183a900fe000404b898b0afe188400d8ae10fb1025e011807f00021f6c57b87e281030204002408580922cfc0424091921223e4005806a810b02140488097013e278a048c9d9012a2aca042c9e5157e027455a408187de2d44002407f830201ba019c001006501de4db8097136501ae4dc80d9136d003642c887b001a1f3202fcbcf030a041a006c26b00d500260628427019a031a003c89500be001c601803916c604cc0048091010e054c03d8080801309242d8856d12fa008c08b804e800f017c03880070136002403b400787da01fc19b8007001a021408b808a80ff024403f808709ea028a029c0531381036605789b0804b144c01240c7949a031c53440d7981a001206ac277032a046c274823100e9034e20283ef085a146c62a40d184f209dc3dc40cd819a029c0578a60819b292c0418a48818f01e453140c594e229540578a76817f2fec1a880be80170bfc00540b7893a002a05ac301001502be17e800a81570d3400540a785f2002a050c3ad0015027e17a800a813b0bcc005409785e2002a04ac3090015023e183800a81070c0c005406b88060fb4035846a80f30bdc005407188ba00540118071015d01de03b809c80e301c401c8c0700fa01e405b800b06b20d340378a3a80fb02ac25b821d147d01de053844f014101c66038c03002a00242848023015e01dc066406f8436000410f40698766002a029c07d001500460088a3c805300a4193800a809b28fc51e84d314750096192802500150126024800a802328ec2688a408017214c0088871009a002c037404d905a013404f806e809b0044438402f850a0a942d78623080607fc1ee8069028d0046008828500de008c12485af1596188c3f78403009a05d41ee813309e6025443584f710850046017875d101200bc037801100a61f22008c023012601ec4d7821f00220882017c071010600bc047808300e209ac14288ff0b81023e038826b0106100c05a882c8107300c3f7407180de30343e44069826613cc04a803a80a714c40b0806900450136136807080630134011400b8a8a02ec2a28bf50a8a09b414085550b5e1d743f78acb018e002c0b98031007500be01b8818800f0fb4200828302ae09b4062829f11da125461885af0b6212ac56580530ada05d412f813b0272025c0178007011e04840a0800b039a0ca4127859f09b608ac1114071804221b2035c14d028d01665b1806b0c050096012807100b2020c4ea402d895e1ff200ec02d003a1ef2025c1d900963152067c3ef166d0336027829b003d032601f8c03007102be45d805f1162013a041c07105da2782038c02500b20c0c17589d680b30c1c1828058804b020c4cf830905e62aba00cc3c517650006601800516a20064011800101fe157c10c842f078a101c25d87e910b2209c3e18287015e09e44c1885b0aee1514233885e8033000400280ff085e2d441f084070976157c10c8c0304da043414f85af0b62188c2b680190f5e03243dd4019804622c44c5884880030004011400d850623b2000c00d000a157c203835516a210bc25d83cb0256013428f851b046a08e411d800100e200945078a09140a268c1838800801b08641a980050abe101c5fd842f0976008c095851f0c4a300c00c832515be2f541bd804d001a0b2445e8b3b00e200ac0128a0d099e2812026c04d019a052c0a88a20819b26dc0a689a6819330542a287d2818b0a0c61a888681870fa405e8494818312bc41040bd895e1ee2058c4af0fb900f6147803d0b1902be200813701d9002600487e0800b))) (q (q (ReplayFast.packedGroup 4 0x126c488802714f20cc406589a915f2270c197803108de0394007837900762694050801680630cbc065805b0057153c018402789ae278c04189df1132126c4888af9138600ac1b4803918da003c01389a5007a0cbc1bc402b95f2270c4f1854f134a0dbc05b8026803f293c011808f012a24444c08abb003e0cbc02d854f0055007e4c08911007a0cbc0728379005500360498007807a001c01280010082017a003c009000e0024006801f004a292200fc025001a02bc531400d810601e45268009804a0032003c02500022a7401280010012029c54c4003800e024c28f80030052010c57d40038a2a000c28d851f000e02a4036802f003e01845f4800b80d6002c04a80b51495002e534800b1499007e254801f010a2bec025803b00c629a41c78a5a80c701dc04a809f14b10186018800505be02440308afa800f0094003404794e629b404a89bc800f018c023851f000d018e00d8b3e808700e402140378f8630f43e9400d8a3e00da004c00d1541001e004800680c3034c003404b8096001a02dc0cf000d0166312800680ab03a400340198032001a028c473000d013e1e98006809315d4003404796a2001a021c541000d010625d8006807f1014003403d880e001a01cc3ef000d00de2178006806710b4003402f884e001a016c3f1000d) (ReplayFast.packedGroup 3 0x96400b88f480272e2401540118002024c0008021000e298c530809513690026003803f0012004402485f48023038401840098002024c0054007800e003428f80530045001e00e8001804a00f402080430002006c45e4001800e002401280010026040c2cc8010802700f40128043096e00d4003800900520224054801507960f2402a801900b20104000805d01de07c40f08051168204ac146821100260b42021c009004a00040264031800e024c0338022804f018c4dc8a69013a296a00fc04301c9005e110805700dd003e488801f13a222644f1808313be003c4f485f5007a0cbc1bb400f93c6020c4ef80071132)) (q (ReplayFast.packedGroup 2 0xe011803907c200b413589e70b6215b40228162800300540038001001a009a000c001001a001c0054001800e0014004800100760adc01e8333004603940508039001a00cc0238a69000613340074009800e0014006801f0051001600480110a2a001c000802f00da024c16d83350666002c009823b000a) (ReplayFast.packedGroup 1 0x3000200e4016804f10f61f4c150884e8007000c0008039005a21643e182a11071000e00080030a62000401c83e1005a00dc3e684e90f81)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16146 : (runProg 6 (evenMask 217) (s16146,get4 s16146 0) p16146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h91 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s16146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5342 u84 84) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R (R Z7192 u16 16) u80 80),Z1167,Z1167⟩,(R u45 Z2395 45),Z3829⟩,⟨⟨Z163,(R (R Z5810 u38 38) u102 102),Z163,Z163⟩,⟨(R u29 Z1555 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),Z4162⟩,⟨⟨(R Z401 u80 80),(R (R Z6316 u16 16) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1834,(R (R Z3024 u27 27) u60 60),Z4568⟩,⟨⟨(R Z774 u80 80),(R Z6636 u108 108),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z2183 u108 108),Z3460,(R (R (R Z4957 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5480 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,(R (R Z2460 u16 16) u64 64),Z3879⟩,⟨⟨Z249,(R Z6026 u64 64),Z249,Z249⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z7667 u24 24) u108 108),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u124 Z2662 124),Z4231⟩,⟨⟨Z483,(R (R (R Z6346 u16 16) u64 64) u80 80),Z483,Z483⟩,(R Z1866 u108 108),(R u124 (R Z3099 u108 108) 124),Z4656⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z6733 u16 16) u80 80),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,(R Z2238 u108 108),Z3528,(R (R (R Z5023 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5607 u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1400 91),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u113 Z2507 113),Z4028⟩,⟨⟨Z300,(R (R Z6174 u16 16) u80 80),Z300,Z300⟩,⟨(R Z1759 u102 102),(R Z7836 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u56 Z2792 56),Z4384⟩,⟨⟨Z551,Z6428,Z551,Z551⟩,(R u103 Z2027 103),Z3261,(R Z4745 u76 76)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,(R (R u45 Z2312 45) u61 61),Z3642,(R (R (R Z5118 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5732 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1495 93),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2530 49),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨Z347,Z6256,Z347,Z347⟩,Z1818,Z2946,(R (R (R Z4518 u38 38) u96 96) u102 102)⟩,⟨⟨Z671,Z6546,Z671,Z671⟩,(R u109 Z2116 109),Z3351,(R (R Z4869 u38 38) u102 102)⟩,⟨⟨Z1131,(R Z6863 u108 108),Z1131,Z1131⟩,Z2329,Z3756,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5373 u38 38) u84 84) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R (R Z7196 u16 16) u80 80),Z1181,Z1181⟩,(R u109 Z2411 109),Z3850⟩,⟨⟨Z180,Z5978,Z180,Z180⟩,⟨(R u29 Z1568 29),(R Z7500 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2589 49),Z4188⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1838,(R u124 Z3031 124),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6664,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2187,Z3488,(R (R (R Z4980 u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5536 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1316,(R (R Z7398 u16 16) u80 80),Z1316,Z1316⟩,(R Z2482 u108 108),Z3885⟩,⟨⟨Z275,(R Z6054 u24 24),Z275,Z275⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7748 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2734,Z4252⟩,⟨⟨(R Z507 u76 76),Z6366,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1894 u38 38) u39 39),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4690⟩,⟨⟨Z936,Z6774,Z936,Z936⟩,Z2246,Z3589,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5618 u38 38) u90 90) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1468 29),(R (R Z7445 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2513 113),(R Z4050 u76 76)⟩,⟨⟨Z314,(R Z6186 u24 24),Z314,Z314⟩,(R Z1763 u102 102),(R u103 Z2833 103),Z4399⟩,⟨⟨(R Z560 u76 76),(R Z6458 u24 24),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u56 Z2047 56),Z3317,Z4761⟩,⟨⟨(R u29 Z1044 29),(R Z6817 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2316 109),Z3651,(R (R Z5148 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5742 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1502 29),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2551 113),(R Z4119 u76 76)⟩,⟨⟨Z360,Z6284,Z360,Z360⟩,Z1822,(R u62 Z2965 62),(R Z4527 u96 96)⟩,⟨⟨(R Z718 u80 80),Z6560,(R Z718 u80 80),(R Z718 u80 80)⟩,Z2136,Z3382,Z4888⟩,⟨⟨Z1135,Z6875,Z1135,Z1135⟩,(R u62 (R u45 Z2335 45) 62),Z3763,(R (R (R Z5259 u38 38) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5385 u38 38) u84 84) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,(R (R Z7200 u16 16) u80 80),Z1195,Z1195⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z5996,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z7618,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R u113 Z2605 113),(R Z4204 u90 90)⟩,⟨⟨Z455,(R (R Z6330 u16 16) u80 80),Z455,Z455⟩,Z1850,(R u91 Z3044 91),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2198,Z3498,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5553 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1333 u28 28),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R (R Z2487 u80 80) u108 108),Z3978⟩,⟨⟨Z287,Z6086,Z287,Z287⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7776 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z4278 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6404 u24 24),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u103 Z2008 103),Z3211,(R Z4734 u76 76)⟩,⟨⟨(R Z960 u27 27),(R (R Z6783 u16 16) u80 80),(R Z960 u27 27),(R Z960 u27 27)⟩,Z2255,Z3615,Z5068⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5638 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1484 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2517 113),(R (R Z4070 u76 76) u90 90)⟩,⟨⟨Z331,Z6220,Z331,Z331⟩,(R Z1788 u39 39),(R u56 Z2846 56),(R (R (R Z4435 u38 38) u90 90) u102 102)⟩,⟨⟨Z580,(R Z6476 u24 24),Z580,Z580⟩,(R u103 Z2061 103),Z3321,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u93 Z1076 93),Z6843,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2320 109),Z3715,(R (R Z5160 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5760 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1506 29),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2555 113),(R Z4138 u90 90)⟩,⟨⟨Z382,(R (R Z6298 u16 16) u80 80),Z382,Z382⟩,Z1826,(R (R Z2997 u90 90) u126 126),(R Z4550 u96 96)⟩,⟨⟨Z722,Z6578,Z722,Z722⟩,Z2156,Z3422,(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨Z1141,(R (R Z6944 u16 16) u80 80),Z1141,Z1141⟩,(R u109 Z2359 109),Z3769,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5464 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1230,Z7280,Z1230,Z1230⟩,Z2435,Z3874⟩,⟨⟨(R u65 Z221 65),Z6012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z7645 u24 24) u108 108),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2617 113),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨Z472,(R (R Z6340 u16 16) u80 80),Z472,Z472⟩,Z1857,(R u124 Z3089 124),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z906,Z6696,Z906,Z906⟩,Z2230,Z3506,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5599 u38 38) u90 90) u96 96) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u91 Z1392 91) 92),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,(R u49 Z2497 49),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R Z296 u102 102),Z6146,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1735 u38 38),(R Z7797 u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z525,Z6416,Z525,Z525⟩,(R u103 Z2022 103),Z3242,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨Z992,(R (R Z6787 u16 16) u80 80),Z992,Z992⟩,(R Z2266 u60 60),Z3620,(R (R Z5093 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1491 93),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2525 49),(R Z4084 u76 76)⟩,⟨⟨(R u103 Z336 103),(R (R Z6234 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1800,(R u49 Z2908 49),(R Z4452 u90 90)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z2082 u102 102) u120 120),Z3327,(R (R (R Z4850 u38 38) u96 96) u102 102)⟩,⟨⟨(R Z1117 u24 24),Z6851,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2324 109),Z3733,(R Z5209 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5797 u38 38) u102 102),Z141,Z141⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7481 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2574,Z4152⟩,⟨⟨Z391,(R (R Z6310 u16 16) u80 80),Z391,Z391⟩,Z1830,(R Z3020 u60 60),(R (R Z4556 u38 38) u102 102)⟩,⟨⟨Z767,Z6588,Z767,Z767⟩,Z2171,Z3452,(R Z4932 u76 76)⟩,⟨⟨Z1146,(R (R Z7074 u16 16) u80 80),Z1146,Z1146⟩,(R u45 Z2383 45),Z3794,(R (R Z5284 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5345 u84 84) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1175,(R (R Z7193 u16 16) u80 80),Z1175,Z1175⟩,(R u45 Z2398 45),Z3830⟩,⟨⟨Z164,(R (R Z5970 u16 16) u80 80),Z164,Z164⟩,⟨(R u29 Z1556 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2586 49),Z4163⟩,⟨⟨(R Z403 u80 80),(R (R Z6318 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1835,(R u124 Z3026 124),Z4587⟩,⟨⟨Z776,(R Z6638 u108 108),Z776,Z776⟩,(R Z2184 u108 108),Z3462,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1278 u27 27),(R (R Z7305 u16 16) u80 80),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R (R Z2461 u16 16) u64 64),Z3880⟩,⟨⟨Z258,(R Z6028 u64 64),Z258,Z258⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z7668 u24 24) u108 108),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u124 Z2668 124),Z4232⟩,⟨⟨Z492,(R (R (R Z6348 u16 16) u64 64) u80 80),Z492,Z492⟩,(R Z1868 u108 108),(R u109 (R u93 Z3147 93) 109),Z4670⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z6749 u16 16) u80 80),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,(R Z2239 u108 108),Z3559,(R (R (R Z5024 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5608 u38 38) u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1403 91),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u113 Z2509 113),Z4030⟩,⟨⟨Z302,Z6178,Z302,Z302⟩,(R Z1760 u102 102),(R u56 Z2796 56),(R (R Z4387 u38 38) u102 102)⟩,⟨⟨(R u91 Z555 91),Z6432,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u103 Z2028 103),Z3263,(R Z4750 u76 76)⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z6801,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,(R u109 Z2313 109),Z3644,(R (R (R Z5139 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5733 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1497 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2531 49),(R Z4094 u76 76)⟩,⟨⟨Z353,(R Z6266 u108 108),Z353,Z353⟩,Z1819,(R u62 Z2953 62),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩,⟨⟨(R Z694 u16 16),Z6548,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u109 Z2121 109),Z3357,(R (R Z4870 u38 38) u102 102)⟩,⟨⟨Z1132,(R Z6864 u108 108),Z1132,Z1132⟩,(R u45 Z2330 45),Z3758,(R (R Z5236 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5375 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1183,(R (R Z7197 u16 16) u80 80),Z1183,Z1183⟩,(R u109 Z2412 109),Z3854⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z5980,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u29 Z1569 29),Z7552,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2591 49),Z4198⟩,⟨⟨(R u1 Z421 1),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1845,(R u124 (R u91 Z3032 91) 124),(R (R Z4597 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6666,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2188 u108 108),Z3489,(R (R Z4981 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5537 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1317,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1317,Z1317⟩,(R (R Z2483 u80 80) u108 108),Z3886⟩,⟨⟨Z276,(R Z6056 u24 24),Z276,Z276⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7762 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u62 (R u56 Z2736 56) 62),(R Z4258 u84 84)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6374 u108 108),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u109 (R u103 Z1911 103) 109),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4691⟩,⟨⟨Z943,(R (R Z6779 u16 16) u80 80),Z943,Z943⟩,Z2249,Z3591,(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5619 u38 38) u90 90) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1473 29),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2514 113),(R Z4055 u76 76)⟩,⟨⟨(R Z323 u39 39),(R Z6188 u24 24),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1765,(R Z2835 u120 120),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨Z567,(R Z6460 u24 24),Z567,Z567⟩,Z2048,Z3318,Z4774⟩,⟨⟨(R u29 Z1056 29),Z6840,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 Z2317 109),Z3665,Z5150⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5754 u38 38) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1503 29),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2552 113),(R Z4120 u76 76)⟩,⟨⟨Z366,Z6288,Z366,Z366⟩,Z1823,(R Z2970 u60 60),(R Z4528 u96 96)⟩,⟨⟨(R Z719 u80 80),Z6564,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2150,Z3395,(R (R Z4905 u76 76) u84 84)⟩,⟨⟨Z1136,(R Z6877 u64 64),Z1136,Z1136⟩,(R u45 Z2336 45),Z3764,(R Z5262 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5434 u38 38) u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1196,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1196,Z1196⟩,(R u109 (R u103 Z2422 103) 109),Z3866⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z6004 u108 108),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1593 93),(R Z7622 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2612 113),(R Z4212 u96 96)⟩,⟨⟨Z459,(R (R Z6332 u16 16) u80 80),Z459,Z459⟩,Z1851,(R u124 Z3083 124),(R (R Z4603 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6680,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2199,Z3500,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5554 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,(R u49 Z2492 49),Z3980⟩,⟨⟨Z290,Z6114,Z290,Z290⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7777 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2782 u120 120) u126 126),(R (R (R Z4280 u38 38) u84 84) u102 102)⟩,⟨⟨Z512,Z6410,Z512,Z512⟩,(R u103 Z2009 103),(R (R Z3232 u61 61) u64 64),(R Z4736 u76 76)⟩,⟨⟨(R Z962 u27 27),(R (R Z6784 u16 16) u80 80),(R Z962 u27 27),(R Z962 u27 27)⟩,Z2257,Z3617,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1485 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2519 113),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u103 Z333 103),Z6224,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1789,(R u56 Z2852 56),(R Z4442 u90 90)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6484 u24 24),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u103 Z2063 103),Z3323,(R (R Z4817 u38 38) u102 102)⟩,⟨⟨(R u93 Z1082 93),Z6848,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2321 109),Z3725,(R (R Z5164 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5768,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7475 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2556 113),(R Z4146 u96 96)⟩,⟨⟨Z385,(R (R Z6300 u16 16) u80 80),Z385,Z385⟩,Z1827,Z2999,(R Z4551 u96 96)⟩,⟨⟨(R Z745 u16 16),Z6580,(R Z745 u16 16),(R Z745 u16 16)⟩,Z2158,Z3428,(R Z4914 u76 76)⟩,⟨⟨Z1142,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1142,Z1142⟩,(R u109 Z2362 109),Z3773,(R (R Z5278 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5474 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z7286 u64 64),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,Z2440,Z3875⟩,⟨⟨(R u65 Z227 65),Z6016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z7646 u24 24),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,Z2628,Z4226⟩,⟨⟨Z475,(R (R Z6342 u16 16) u80 80),Z475,Z475⟩,Z1860,(R u124 (R u92 Z3091 92) 124),Z4650⟩,⟨⟨Z907,(R Z6700 u64 64),Z907,Z907⟩,Z2235,Z3512,(R (R (R Z5012 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5601 u90 90) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,(R u49 Z2502 49),(R (R Z4015 u38 38) u102 102)⟩,⟨⟨(R Z297 u102 102),Z6154,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1736,(R Z7798 u108 108),Z1736,Z1736⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4347⟩,⟨⟨Z530,(R Z6422 u108 108),Z530,Z530⟩,(R u103 Z2024 103),Z3246,(R Z4741 u76 76)⟩,⟨⟨Z993,(R (R Z6788 u16 16) u80 80),Z993,Z993⟩,(R u45 Z2297 45),Z3632,(R (R Z5106 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1492 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2526 49),(R (R (R Z4085 u38 38) u76 76) u102 102)⟩,⟨⟨Z340,Z6238,Z340,Z340⟩,(R u103 Z1808 103),(R u49 Z2913 49),(R Z4466 u90 90)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6540,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u45 Z2084 45),Z3335,(R Z4852 u96 96)⟩,⟨⟨Z1122,(R Z6856 u108 108),Z1122,Z1122⟩,(R u109 Z2325 109),Z3735,(R Z5211 u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z5801 u38 38) u102 102),Z158,Z158⟩,⟨(R u93 Z1534 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2576 49),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨Z392,(R (R Z6312 u16 16) u80 80),Z392,Z392⟩,Z1831,(R (R Z3021 u27 27) u60 60),Z4561⟩,⟨⟨(R Z771 u80 80),(R Z6600 u64 64),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2179,Z3454,(R (R (R Z4939 u76 76) u84 84) u90 90)⟩,⟨⟨Z1147,(R (R Z7080 u16 16) u80 80),Z1147,Z1147⟩,(R u45 Z2385 45),Z3799,Z5302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5367 u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1179,(R (R Z7194 u16 16) u80 80),Z1179,Z1179⟩,(R u109 Z2409 109),Z3842⟩,⟨⟨Z165,(R (R Z5972 u16 16) u80 80),Z165,Z165⟩,⟨(R u29 Z1557 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2587 49),Z4186⟩,⟨⟨(R Z404 u80 80),(R (R Z6320 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1836,(R u124 Z3028 124),Z4588⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6640 u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2185 u108 108),Z3465,(R (R (R Z4970 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5512 u38 38) u90 90) u102 102),Z35,Z35⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,Z2469,Z3881⟩,⟨⟨Z261,(R (R Z6042 u16 16) u80 80),Z261,Z261⟩,⟨Z1659,(R Z7741 u108 108),Z1659,Z1659⟩,(R (R Z2677 u84 84) u120 120),Z4250⟩,⟨⟨Z503,Z6350,Z503,Z503⟩,(R Z1869 u108 108),(R u109 (R u93 Z3150 93) 109),Z4671⟩,⟨⟨(R Z932 u84 84),Z6759,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z2240 u108 108),Z3566,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5610 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1406 91),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u113 Z2510 113),Z4046⟩,⟨⟨Z305,Z6182,Z305,Z305⟩,(R Z1761 u102 102),(R u103 Z2827 103),(R (R Z4388 u38 38) u102 102)⟩,⟨⟨Z556,Z6440,Z556,Z556⟩,(R u103 Z2029 103),(R u124 Z3296 124),(R Z4755 u90 90)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z6805 u64 64),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,(R u109 Z2314 109),Z3647,(R Z5141 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5737 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1499 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2532 49),(R Z4095 u76 76)⟩,⟨⟨Z354,Z6270,Z354,Z354⟩,Z1820,(R u62 Z2963 62),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨(R Z695 u16 16),Z6552,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u109 Z2122 109),Z3359,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨Z1133,Z6869,Z1133,Z1133⟩,(R u62 (R u45 Z2332 45) 62),Z3759,(R (R (R Z5238 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5381 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,(R (R Z7198 u16 16) u80 80),Z1184,Z1184⟩,(R u109 (R u103 Z2419 103) 109),Z3855⟩,⟨⟨(R Z189 u76 76),(R Z5984 u24 24),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z7556 u64 64),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2602 113),Z4200⟩,⟨⟨(R u65 Z434 65),(R (R Z6326 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1847,(R u124 Z3033 124),(R (R Z4599 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6668,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2189,Z3493,(R (R (R (R Z4982 u38 38) u76 76) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5542 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,(R (R Z7405 u16 16) u80 80),Z1327,Z1327⟩,(R (R Z2484 u80 80) u108 108),(R (R Z3938 u38 38) u102 102)⟩,⟨⟨Z281,Z6078,Z281,Z281⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7769 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u62 (R u56 Z2745 56) 62),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6378,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u109 (R u103 Z1912 103) 109),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4692⟩,⟨⟨(R Z958 u27 27),(R (R Z6780 u16 16) u80 80),(R Z958 u27 27),(R Z958 u27 27)⟩,Z2251,Z3613,(R Z5060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5620 u38 38) u90 90) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1475 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2515 113),(R Z4056 u76 76)⟩,⟨⟨Z328,Z6196,Z328,Z328⟩,(R Z1786 u39 39),(R u56 Z2841 56),(R (R Z4428 u90 90) u96 96)⟩,⟨⟨Z569,(R (R Z6466 u24 24) u108 108),Z569,Z569⟩,(R u56 Z2049 56),Z3319,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z1065,(R Z6841 u108 108),Z1065,Z1065⟩,(R u109 Z2318 109),Z3668,(R (R Z5158 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5755 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2553 113),Z4124⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z6294 u16 16) u80 80),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1824,(R u124 Z2975 124),(R Z4531 u96 96)⟩,⟨⟨(R Z720 u80 80),(R Z6568 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2151,Z3397,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1137,(R (R Z6886 u16 16) u80 80),Z1137,Z1137⟩,(R u62 (R u45 Z2339 45) 62),Z3765,(R Z5263 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1198,Z7212,Z1198,Z1198⟩,(R u109 (R u103 Z2423 103) 109),Z3868⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z6006,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1594 93),(R Z7626 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2614 113),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨Z465,(R (R Z6336 u16 16) u80 80),Z465,Z465⟩,Z1854,(R u124 (R u92 Z3085 92) 124),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z894,Z6692,Z894,Z894⟩,Z2205,Z3503,(R (R Z5005 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5558 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R (R Z7417 u16 16) u80 80),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,(R u49 Z2493 49),(R Z3998 u90 90)⟩,⟨⟨Z294,(R Z6122 u24 24),Z294,Z294⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7782,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2783 u102 102) u120 120),(R Z4294 u84 84)⟩,⟨⟨Z513,Z6412,Z513,Z513⟩,(R u103 Z2010 103),(R (R Z3234 u61 61) u64 64),(R Z4737 u76 76)⟩,⟨⟨(R u91 Z979 91),(R (R Z6785 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2260,Z3618,(R (R Z5077 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5710 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1486 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2521 113),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨Z334,Z6228,Z334,Z334⟩,(R u103 Z1796 103),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4446 u90 90)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6488 u24 24),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u103 Z2065 103),Z3324,(R (R (R Z4829 u38 38) u90 90) u102 102)⟩,⟨⟨Z1095,(R Z6849 u108 108),Z1095,Z1095⟩,(R u109 Z2322 109),Z3726,Z5172⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1508 29),(R (R Z7477 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2557 113),(R Z4147 u96 96)⟩,⟨⟨Z386,(R (R (R Z6302 u16 16) u24 24) u80 80),Z386,Z386⟩,Z1828,Z3011,(R Z4552 u96 96)⟩,⟨⟨(R Z747 u16 16),Z6584,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2159,Z3433,(R (R (R Z4928 u38 38) u76 76) u102 102)⟩,⟨⟨Z1144,(R Z6970 u64 64),Z1144,Z1144⟩,(R (R Z2381 u102 102) u126 126),Z3774,(R (R Z5279 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5475 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z7291 u64 64),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,(R (R Z2458 u16 16) u64 64),Z3876⟩,⟨⟨(R u65 Z233 65),Z6020,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7660 u24 24) u108 108),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u56 Z2647 56),Z4227⟩,⟨⟨Z476,(R (R Z6344 u16 16) u80 80),Z476,Z476⟩,Z1863,(R u124 (R u92 Z3093 92) 124),Z4652⟩,⟨⟨Z908,(R Z6708 u64 64),Z908,Z908⟩,(R Z2236 u108 108),Z3521,(R Z5014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5602 u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u91 Z1395 91) 92),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,(R u49 Z2505 49),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R Z298 u102 102),Z6156,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1752,(R Z7811 u64 64),Z1752,Z1752⟩,Z2787,(R Z4378 u96 96)⟩,⟨⟨(R Z536 u27 27),(R Z6424 u108 108),(R Z536 u27 27),(R Z536 u27 27)⟩,(R u103 Z2025 103),Z3258,(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨Z999,(R (R Z6789 u16 16) u80 80),Z999,Z999⟩,(R u45 Z2301 45),Z3633,(R (R Z5116 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1493 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2528 49),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u103 Z342 103),Z6244,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u103 Z1809 103),(R u113 Z2927 113),(R Z4467 u90 90)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6542 u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u109 Z2110 109),Z3337,(R (R Z4859 u38 38) u102 102)⟩,⟨⟨Z1124,Z6857,Z1124,Z1124⟩,(R u109 Z2326 109),Z3739,(R (R Z5213 u38 38) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z5802 u38 38) u102 102),Z159,Z159⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z7484 u16 16) u80 80),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R u49 Z2577 49),(R (R Z4155 u38 38) u102 102)⟩,⟨⟨Z395,(R (R Z6313 u16 16) u80 80),Z395,Z395⟩,Z1832,(R (R Z3022 u27 27) u60 60),Z4563⟩,⟨⟨(R Z772 u80 80),(R Z6630 u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2180,Z3456,(R (R Z4942 u76 76) u84 84)⟩,⟨⟨Z1148,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1148,Z1148⟩,(R u45 Z2386 45),Z3800,(R (R (R Z5318 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5368 u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1180,Z1180⟩,(R u109 (R u103 Z2410 103) 109),Z3847⟩,⟨⟨Z174,Z5974,Z174,Z174⟩,⟨(R u29 Z1567 29),Z7496,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2588 49),Z4187⟩,⟨⟨(R Z405 u80 80),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1837,(R u124 Z3030 124),(R (R Z4595 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2186 u108 108),Z3467,(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z7391 u64 64),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,Z2475,Z3882⟩,⟨⟨(R Z270 u38 38),Z6046,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7742,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2708 113),Z4251⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6362,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R Z1870 u108 108),(R u109 (R u93 Z3151 93) 109),Z4672⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z6764 u16 16) u80 80),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,Z2243,Z3570,(R Z5036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5612 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1412 91),(R (R Z7444 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2511 113),Z4048⟩,⟨⟨Z308,Z6184,Z308,Z308⟩,Z1762,(R u103 Z2830 103),Z4398⟩,⟨⟨(R u91 Z557 91),(R Z6456 u24 24),(R u91 Z557 91),(R u91 Z557 91)⟩,Z2030,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z6813,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,(R u109 Z2315 109),Z3649,(R Z5142 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5738 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1501 29),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2549 113),(R Z4099 u76 76)⟩,⟨⟨Z357,Z6278,Z357,Z357⟩,Z1821,(R u62 Z2964 62),(R Z4526 u96 96)⟩,⟨⟨Z714,Z6556,Z714,Z714⟩,Z2133,Z3372,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨Z1134,(R Z6873 u64 64),Z1134,Z1134⟩,(R u45 Z2333 45),Z3762,(R Z5242 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5384 u38 38) u84 84) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R (R Z7199 u16 16) u80 80),Z1193,Z1193⟩,(R u109 Z2420 109),Z3856⟩,⟨⟨(R Z190 u84 84),Z5992,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z7560 u64 64),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2604 113),(R Z4202 u90 90)⟩,⟨⟨(R u65 Z441 65),(R (R Z6328 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1848,(R u124 (R u91 Z3035 91) 124),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2197,Z3495,(R (R Z4984 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5552 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),(R (R Z7409 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R (R Z2486 u80 80) u108 108),(R Z3974 u76 76)⟩,⟨⟨Z284,Z6080,Z284,Z284⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7770,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u62 (R u56 Z2749 56) 62),(R Z4275 u84 84)⟩,⟨⟨(R Z510 u90 90),Z6392,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u103 Z2004 103),(R u62 (R Z3183 u61 61) 62),(R Z4733 u76 76)⟩,⟨⟨Z959,(R (R (R Z6781 u16 16) u24 24) u80 80),Z959,Z959⟩,Z2253,Z3614,(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5624 u38 38) u90 90) u102 102),Z88,Z88⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7448 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2516 113),(R Z4063 u76 76)⟩,⟨⟨(R u103 Z330 103),Z6210,(R u103 Z330 103),(R u103 Z330 103)⟩,(R Z1787 u39 39),(R u56 Z2843 56),(R (R (R Z4434 u38 38) u90 90) u102 102)⟩,⟨⟨Z574,(R Z6472 u24 24),Z574,Z574⟩,(R u56 Z2050 56),Z3320,(R Z4789 u84 84)⟩,⟨⟨(R u93 Z1070 93),Z6842,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2319 109),Z3710,(R (R Z5159 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5756 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1505 29),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2554 113),Z4136⟩,⟨⟨Z380,(R (R Z6296 u16 16) u80 80),Z380,Z380⟩,Z1825,(R u124 Z2986 124),(R Z4532 u96 96)⟩,⟨⟨(R Z721 u80 80),(R Z6576 u108 108),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2152,Z3417,(R Z4911 u76 76)⟩,⟨⟨Z1140,(R (R Z6938 u16 16) u80 80),Z1140,Z1140⟩,(R u109 Z2356 109),Z3767,(R (R Z5268 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5458 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,Z7224,Z1200,Z1200⟩,(R u109 Z2424 109),Z3873⟩,⟨⟨(R u1 Z195 1),Z6008,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1595 93),(R Z7644 u24 24),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2615 113),(R (R Z4219 u38 38) u102 102)⟩,⟨⟨Z471,(R (R Z6338 u16 16) u80 80),Z471,Z471⟩,Z1856,(R u124 (R u92 Z3087 92) 124),(R (R Z4619 u38 38) u102 102)⟩,⟨⟨Z897,Z6694,Z897,Z897⟩,Z2209,Z3505,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5576,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R Z7421 u16 16) u80 80),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,(R u49 Z2496 49),(R Z4006 u96 96)⟩,⟨⟨(R Z295 u102 102),(R Z6144 u108 108),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1712,(R Z7790 u64 64),Z1712,Z1712⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z519,Z6414,Z519,Z519⟩,(R u103 Z2013 103),(R (R Z3235 u61 61) u64 64),(R (R Z4738 u76 76) u90 90)⟩,⟨⟨(R Z985 u84 84),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z2263 u60 60),Z3619,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5712 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1488 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2524 49),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u103 Z335 103),(R Z6232 u64 64),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u103 Z1798 103),(R u49 Z2895 49),(R Z4450 u90 90)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6492 u24 24) u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2074,Z3325,(R Z4831 u90 90)⟩,⟨⟨Z1114,Z6850,Z1114,Z1114⟩,(R u109 Z2323 109),Z3729,(R Z5201 u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z5796 u38 38) u102 102),Z139,Z139⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2558 113),(R Z4148 u96 96)⟩,⟨⟨Z389,(R (R (R Z6304 u16 16) u24 24) u80 80),Z389,Z389⟩,Z1829,Z3016,(R (R Z4555 u38 38) u102 102)⟩,⟨⟨(R Z748 u16 16),Z6586,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2170,Z3451,(R Z4930 u76 76)⟩,⟨⟨Z1145,(R Z7026 u64 64),Z1145,Z1145⟩,Z2382,Z3793,(R (R Z5280 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5476 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z7298 u16 16) u80 80),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,(R (R Z2459 u16 16) u64 64),Z3878⟩,⟨⟨Z244,Z6024,Z244,Z244⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7661 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2652 u60 60),Z4230⟩,⟨⟨Z478,(R (R (R Z6345 u16 16) u64 64) u80 80),Z478,Z478⟩,(R Z1865 u108 108),(R u124 (R u92 Z3096 92) 124),Z4654⟩,⟨⟨Z928,(R (R Z6716 u16 16) u80 80),Z928,Z928⟩,(R Z2237 u108 108),Z3524,(R (R (R Z5022 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5603 u90 90) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u91 Z1396 91) 92),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u92 (R u91 Z1396 91) 92),(R u92 (R u91 Z1396 91) 92)⟩,(R u113 Z2506 113),Z4026⟩,⟨⟨(R Z299 u102 102),Z6172,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1753,(R Z7818 u108 108),Z1753,Z1753⟩,(R u56 Z2789 56),(R Z4380 u96 96)⟩,⟨⟨(R u91 Z550 91),Z6426,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u103 Z2026 103),Z3260,(R Z4744 u76 76)⟩,⟨⟨Z1005,(R (R Z6791 u16 16) u80 80),Z1005,Z1005⟩,(R u45 Z2302 45),Z3639,(R Z5117 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1494 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2529 49),(R (R (R Z4087 u38 38) u76 76) u102 102)⟩,⟨⟨(R u103 Z346 103),(R Z6248 u24 24),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1815,Z2942,(R Z4516 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6544 u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u109 Z2115 109),Z3339,Z4861⟩,⟨⟨Z1125,Z6858,Z1125,Z1125⟩,(R u109 Z2328 109),Z3741,(R (R Z5226 u38 38) u102 102)⟩⟩,⟨⟨⟨Z161,(R (R Z5806 u38 38) u102 102),Z161,Z161⟩,⟨Z1553,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1553,Z1553⟩,(R u49 Z2578 49),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z398,(R (R Z6314 u16 16) u80 80),Z398,Z398⟩,Z1833,(R (R Z3023 u27 27) u60 60),Z4564⟩,⟨⟨(R Z773 u80 80),(R Z6632 u108 108),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2182,Z3458,(R (R (R (R Z4943 u38 38) u76 76) u84 84) u102 102)⟩,⟨⟨Z1161,(R (R Z7173 u16 16) u80 80),Z1161,Z1161⟩,(R u45 Z2394 45),Z3823,(R Z5333 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16146 ok16146)
