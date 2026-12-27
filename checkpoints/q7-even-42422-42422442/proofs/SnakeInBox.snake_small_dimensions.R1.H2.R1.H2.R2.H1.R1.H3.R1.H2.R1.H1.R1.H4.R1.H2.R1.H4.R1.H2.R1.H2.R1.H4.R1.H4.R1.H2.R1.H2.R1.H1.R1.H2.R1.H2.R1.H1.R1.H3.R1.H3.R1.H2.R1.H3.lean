import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 1153049059096592422) (lf 57349)) (node (lf 105014031999119) (lf 138546787237955) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 116559775957036) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1062946279485440048) (lf 6510338127) (lf 6510338127))) (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815433) (lf 810727102998806544) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167502018) (lf 954862082686828596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 135249057988616) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 13087408144) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 819740899323330588) (lf 131404458762415) (lf 131404458762415)) (node (lf 990904631520952460) (lf 8265096220299510841420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 129751902421006) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 900815593925050414) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 100066161770526) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 10403086356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999085758) (lf 134151425392676) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1335435) (lf 3375413) (lf 1153055657374416952) (lf 1335435)) (node (lf 10773348927599370608674) (lf 15033720928) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1107993270875504708) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 109960827043856) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 7896125297933001785398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274569) (lf 8707745983091911983112) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187857) (lf 107212853329948) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 918820091125661724) (lf 35737416622097) (lf 35737416622097)) (node (lf 5302198289) (lf 123159664394326) (lf 5302198289) (lf 5302198289)) (node (lf 139104664461493) (lf 107762072190996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 9298077834343338311710) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034138836) (lf 1044920335768289302) (lf 15034138836) (lf 15034138836)) (node (lf 3350935) (lf 130853695766576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 9297861653864642740240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806208975238779568176) (lf 9298077843139431333934) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1071986464089030764) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 6715326497336932417564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 109964048269376) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478765) (lf 1153002877862707212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 792713258540826760) (lf 918821190502998046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 140747891343368) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 9003074038853966594068) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825377289) (lf 1008913531800387648) (lf 3825377289) (lf 3825377289)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 15973179502) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 134153572876356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3457359) (lf 1543626759) (lf 1543626759)) (node (lf 11208532105) (lf 774698305979777040) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 7305577260705321746440) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 878296495001272336) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189349391) (lf 9297933718055750565916) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996941) (lf 123158187999296) (lf 5167996941) (lf 5167996941)) (node (lf 1135037413930598572) (lf 7231952416195958210572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946329107) (lf 864785690951942188) (lf 1946329107) (lf 1946329107)) (node (lf 64324987412501) (lf 9297942726354516951070) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916693) (lf 1107970729880502284) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050138345532) (lf 8560027923010472411158) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164980977407000588) (lf 954875276826345539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532897460) (lf 7822320301741961707564) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 1107975678689460260) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 17181802604) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 9002902917461288992816) (lf 548871)) (node (lf 999903581552459918) (lf 14227767363) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 140749299908635) (lf 6375989279) (lf 6375989279))) (node (node (lf 4899086345) (lf 3375457) (lf 4899086345) (lf 4899086345)) (node (lf 1044931881714614408) (lf 7084369458605781860368) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 116560312827956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 7305658325498614562824) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 878288799225069596) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 9297978754052024352796) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 9298122895628379537484) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679221) (lf 6125057700878335901710) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087049461892) (lf 963865983540813870) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 7822284265248361283614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134423) (lf 882790749048438804) (lf 14430134423) (lf 14430134423)) (node (lf 17249050849) (lf 101166210285606) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1153030369411907652) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 16912449603) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 864786791201767470) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1044943975603830854) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3162479) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 112159850332176) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 954863182198456374) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 8707754990291166740488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854089) (lf 963856087936163868) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369129474381430800) (lf 9298077833243826683932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6510190609) (lf 698136016694919176) (lf 6510190609) (lf 6510190609)) (node (lf 1135041812513980596) (lf 130851816718356) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 954863182198366262) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 10603839518) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 11811553307) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 107764488110136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 6715326490739862650896) (lf 12282355879) (lf 12282355879)) (node (lf 1441187618913452080) (lf 11677581358) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 1108016360619688046) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 7822131141761518780444) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 8265060184905422045248) (lf 13490495625) (lf 13490495625)) (node (lf 13429720636300764741676) (lf 96766418878476) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96766755192968) (lf 954849988058832926) (lf 96766755192968) (lf 96766755192968)) (node (lf 12282405043) (lf 774706002561171486) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 10403020812) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 96767089967126) (lf 7986913337) (lf 7986913337))) (node (node (lf 153935386165256) (lf 918844280247222307) (lf 153935386165256) (lf 153935386165256)) (node (lf 3825655861) (lf 810742496161595436) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 16510050422) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 129755660517446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3293521) (lf 4764917767) (lf 4764917767)) (node (lf 15637815463) (lf 6641611572038928285712) (lf 15637815463) (lf 15637815463)) (node (lf 46734412161093) (lf 105565196386356) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 900827137522073616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 7895990175650529263644) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167947789) (lf 963880277192065096) (lf 5167947789) (lf 5167947789)) (node (lf 1135037413527748780) (lf 8707745985290935238668) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3557007381) (lf 918841537910636588) (lf 3557007381) (lf 3557007381)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832803989) (lf 738675560569667598) (lf 14832803989) (lf 14832803989)) (node (lf 1153060609204256988) (lf 9076626829067826954262) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572181645) (lf 13690830883) (lf 121506572181645) (lf 121506572181645)) (node (lf 499739) (lf 9298059827641410191404) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 891803996086911014) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 17181868148) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 8707746009480191049784) (lf 1204357)) (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 7527082325669036064814) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1062950677531951160) (lf 1827031) (lf 1827031))) (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 138550545711156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 7305703361494888349704) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 878297595318222876) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 8265006121918684200988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731087) (lf 1135023662652096590) (lf 7449731087) (lf 7449731087)) (node (lf 7852564533) (lf 1153029266276384782) (lf 7852564533) (lf 7852564533))) (node (node (lf 3691175955) (lf 13087653934) (lf 3691175955) (lf 3691175955)) (node (lf 31339772698647) (lf 8265042151815214858270) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 140747420688404) (lf 14430036119) (lf 14430036119)) (node (lf 141304157438144) (lf 130853024677926) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 8707908146763358076998) (lf 2483101701)) (node (lf 15369412773) (lf 6420169578360718196752) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 900815588220796974) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1107994370387132486) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3277173) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 1134986279256702992) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 1135007169977630774) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1153049057083326472) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 13087506460) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 10469621788) (lf 12953460911) (lf 12953460911)) (node (lf 1513252360850833424) (lf 747682759421771784) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2023543) (lf 9002803822876323872788) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 1135007172595253302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418967) (lf 9298113863140357341214) (lf 135801968418967) (lf 135801968418967)) (node (lf 761883) (lf 12349038648) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 130854232637496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 711647911196475408) (lf 15503646887) (lf 15503646887)) (node (lf 140750441922744) (lf 9298113871936450363438) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 7305541231908302716936) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 9297870667660967264284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 963875879145553984) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 127552744914956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422724115) (lf 10603749406) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 9297933719155262193694) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 792710508485935116) (lf 1744981) (lf 1744981)) (node (lf 1693418338862825528) (lf 127553416003606) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 221195) (lf 109956397858883) (lf 221195) (lf 221195)) (node (lf 4362543157) (lf 7527091331768779194412) (lf 4362543157) (lf 4362543157)) (node (lf 999920077649821850) (lf 792723704772952100) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3490073) (lf 17181491270) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 12416589989) (lf 7527055287578597376016) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 89619861979152) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169894) (lf 7379508363183486566428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 117661166649416) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503516619794991923246) (lf 6051207674188580175886) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 1008900885470511148) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 8264952079822667284510) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 882790748645785614) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104597410012) (lf 91270471270436) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 120956816408716) (lf 1135019264605519939) (lf 120956816408716) (lf 120956816408716)) (node (lf 516123) (lf 112161729380396) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 1098969578946330662) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 1153030367264423972) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 9076689898154307928120) (lf 1204359)) (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 7527091332868290822190) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818524) (lf 1044942876092203076) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13490069641) (lf 3342691) (lf 13490069641) (lf 13490069641)) (node (lf 11745468587) (lf 105562780467216) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 105565330604086) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 8707691939896383438856) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 900805692213452828) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 7822320292945868685340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231113) (lf 16912449614) (lf 5302231113) (lf 5302231113)) (node (lf 139104664576213) (lf 82473304375316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838659591) (lf 98966985883700) (lf 5838659591) (lf 5838659591)) (node (lf 93694038668630720082395158) (lf 7822338308443889827870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255893) (lf 747682760361295894) (lf 15101255893) (lf 15101255893)) (node (lf 3219847) (lf 107763951239216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1153055660595642472) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 7526974222785304559632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 918829986730311726) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 123154966773776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 117659958689846) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 1153055654153191432) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 774706001822973982) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 9298113862040845713436) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 891797947497889800) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 9002902902068126203924) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 954868679756505152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 138549069316126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 13288562758) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 108864805060676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 127005875298439) (lf 6420241635954756255760) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 138550143057966) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 6051171642093026263048) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 711647910458277904) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 7527046286976412385308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 116561118134336) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 7231862344203410636812) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 7822203200455068467230) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200348022960848916) (lf 1044920335097200652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2072701) (lf 135249997512726) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 13423370312) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 864785691690139692) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1044925283906158628) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 17181769832) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 15637880997) (lf 9297942718657935556624) (lf 15637880997) (lf 15637880997)) (node (lf 117111478853765) (lf 7822338320538517733428) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 108860778528776) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789811215) (lf 963877532305375248) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221931) (lf 98966515908636) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793800333) (lf 954875276826361932) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 101164599672846) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 7527091324072197799966) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 17248936159) (lf 108862657576996) (lf 17248936159) (lf 17248936159))) (node (node (lf 10551960965571011592206) (lf 117660831105102) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 1008900880974069804) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 828759096714264624) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 7305703377987562766374) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 7305739412282139934768) (lf 90117)) (node (lf 855771350710796430) (lf 963886874261880899) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 9298113870836938735660) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1071953478740197424) (lf 6510338079) (lf 6510338079))) (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 15637880969) (lf 7822230214356251344912) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 963869282075787316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 17180983304) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 1134986279256612880) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 7896026204447548293148) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 116561923440716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1108019665060905138) (lf 130851414065166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 810733704834072708) (lf 918829992434565166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 828761849185206420) (lf 9297978755151535980574) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248573974) (lf 738675560972320788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753998954686) (lf 135250937036836) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1597579) (lf 3391797) (lf 1153056756886061112) (lf 1597579)) (node (lf 10773348923200854310916) (lf 15033172035) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 100067235512366) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 140750642249755) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 9298059812248247402512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760200) (lf 9002893888271801679880) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9346855575561) (lf 954852741669879836) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 7896125283639350624284) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510206993) (lf 138552827412566) (lf 6510206993) (lf 6510206993)) (node (lf 139104664330421) (lf 108861583835156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 954849988058923038) (lf 135802102669491) (lf 135802102669491)) (node (lf 14363033800) (lf 1107970730551590934) (lf 14363033800) (lf 14363033800)) (node (lf 3416479) (lf 134152230699056) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 6346391609265000529936) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047702584) (lf 954858784151945262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1108015261108060268) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 7084261378811794538524) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 918839882334961728) (lf 13490512009) (lf 13490512009)) (node (lf 68726792429613) (lf 8707538819708075819020) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79724123619464) (lf 89620801503262) (lf 79724123619464) (lf 79724123619464)) (node (lf 3691421747) (lf 138548935098396) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 1153055654958497812) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683465875464) (lf 12886237248) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 16375832692) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 135253084520516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 15637733541) (lf 7822194185559232315408) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 100067638165556) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8559955857719852957704) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 783715955024183312) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 138551351017536) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 8560117989505461846028) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3556941843) (lf 900814494413422636) (lf 3556941843) (lf 3556941843)) (node (lf 31339638464533) (lf 6715425577628246376478) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 698139315632504846) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224719085) (lf 7305658333195195957270) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 954875284275494988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 7896107278036934131756) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 792724804284579878) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 135255903092846) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 1153030368069730352) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 9298167914032467279916) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 140749300785200) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205138888510980100) (lf 3408225) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 7379517363785671557136) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8707610875103090622472) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 774704902311346204) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 7527136358968959959068) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302214727) (lf 123158993305676) (lf 5302214727) (lf 5302214727)) (node (lf 8389566565) (lf 8781388847497343172622) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957683957892) (lf 1008901984982138926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296204436) (lf 8265006123018195828766) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967038151) (lf 891797948303196180) (lf 14967038151) (lf 14967038151)) (node (lf 17249050817) (lf 107763280150566) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3408183) (lf 8707908145663846449220) (lf 1089541)) (node (lf 11611185285) (lf 16913031292) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 7822284274044454305838) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1062958374113345606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3244399) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 9298077826646756917264) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 963870381587415094) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9002902895471056437256) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973577) (lf 1008913529384468508) (lf 1140973577) (lf 1140973577)) (node (lf 11879702701) (lf 954848888547295260) (lf 11879702701) (lf 11879702701)) (node (lf 6510157841) (lf 698139315229851656) (lf 6510157841) (lf 6510157841)) (node (lf 1135041812513849524) (lf 134150351650836) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782210711) (lf 963870381587324982) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 1134993975838097438) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 11812429872) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 108863999754296) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 11745419399) (lf 7084261372214724771856) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 1135002771931119662) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1108019659154571380) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 7895918118056491204636) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 112163071557696) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845393964) (lf 101164465455116) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 96766755176584) (lf 963857187447791646) (lf 96766755176584) (lf 96766755176584)) (node (lf 12148170899) (lf 7895981169550786134046) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 7986815033) (lf 101165136543766) (lf 7986815033) (lf 7986815033))) (node (node (lf 153935386148872) (lf 918844280247222339) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543159) (lf 8264952087519248678956) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 16509788278) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 130855172161606) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 4765048839) (lf 4765048839)) (node (lf 12416508041) (lf 6715398548333900709904) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115943860034904130) (lf 7527172400960118521908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 8707538817509052563464) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 918813493921341456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 8264925057125391384604) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315496973) (lf 13422411848) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999))) (node (node (lf 5704491029) (lf 94568939372588) (lf 5704491029) (lf 5704491029)) (node (lf 93089501971846011145191444) (lf 810734799580200990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416773) (lf 747682759824424974) (lf 16443416773) (lf 16443416773)) (node (lf 140754468897004) (lf 9002902903167637831702) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 86321998758028) (lf 13691543628) (lf 86321998758028) (lf 86321998758028)) (node (lf 1007677) (lf 918828887218683948) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 1044926383417786406) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 17181884534) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 9002893914660080746552) (lf 1335429)) (node (lf 417827) (lf 14362001443) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 8264952088618760306734) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1071957876786708536) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (node (lf 3154485291) (lf 7527136352371890192400) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 7527136373262611120182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 810737553593761820) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 105563585773596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 14362001486) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852433461) (lf 1153049057485979662) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838659603) (lf 1135002771931029550) (lf 5838659603) (lf 5838659603)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 140747421474836) (lf 16577650839) (lf 16577650839)) (node (lf 3162371) (lf 135251071254566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1153049061244076102) (lf 4630585349)) (node (lf 99517413499013) (lf 6641530507245635469328) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 7822320302841473335342) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 140750777180230) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 116557896908816) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028805) (lf 8265096208204882935862) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 8781713103371979554824) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473613) (lf 1134992876326379548) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 1134992876326469660) (lf 11879702673) (lf 11879702673)) (node (lf 1513262256589733904) (lf 792718755695558664) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 7986896983) (lf 1153018271562596372) (lf 7986896983) (lf 7986896983))) (node (node (lf 963870386419851410) (lf 918839882200645667) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 13154607172) (lf 778323) (lf 778323)) (node (lf 3227913) (lf 134152767569976) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 7822131135164449013776) (lf 15503515783) (lf 15503515783)) (node (lf 140750441922736) (lf 117659421818926) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047258149) (lf 8559919828922833928200) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 792728653582860428) (lf 6641602571436743295004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302231115) (lf 1008911876090347584) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 129751768203276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158341) (lf 828747552983023628) (lf 64327135158341) (lf 64327135158341)) (node (lf 206716105719864) (lf 129752439291926) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1286299) (lf 109964249645128) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 8264961094718503436332) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 129757942218856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (node (lf 11879620745) (lf 783705505234534416) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 109963242962996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 96766150443016) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 107212048023568) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 7527082315773431414812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 9298122893429356281928) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 90169483231246) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371454885892) (lf 1008913530458210348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025331) (lf 98966650126366) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 891797947900542990) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001711) (lf 96768029491236) (lf 17249001711) (lf 17249001711))) (node (node (lf 990878240020267148) (lf 116553870327875) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1007679) (lf 9298077842039919706156) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 1107976778201088038) (lf 16980353237) (lf 16980353237)) (node (lf 3260709) (lf 8707908128071660404772) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1153030368606601272) (lf 1335431)) (node (lf 1466531) (lf 1135024762163740739) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 819750794927980590) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1062957274601717828) (lf 17248821471) (lf 17248821471))) (node (node (lf 900799099506311300) (lf 3178857) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234443) (lf 9298023783451228373008) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 900819986267308086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908618) (lf 900827138327379996) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1450033) (lf 8265042150715703230492) (lf 1450033) (lf 1450033)) (node (lf 6510207053) (lf 117661971955796) (lf 6510207053) (lf 6510207053)) (node (lf 139104664576181) (lf 90169885884436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 954862087988478004) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 7896125284738862252062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150857) (lf 792718756635082774) (lf 14430150857) (lf 14430150857)) (node (lf 3260675) (lf 108863462883376) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1153056760107286632) (lf 2483200005)) (node (lf 1368103) (lf 702640711941718032) (lf 1368103) (lf 1368103)) (node (lf 1564831) (lf 7822338317239982850094) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 1099005862830047336) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888517) (lf 3424633) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 138548129792016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 123157516910646) (lf 13490512069) (lf 13490512069)) (node (lf 1071986469458493610) (lf 1153056753664835592) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 97316511015053) (lf 878296495940796446) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 117658213859356) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 1153030366190682132) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675913) (lf 963875879145463872) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 783720898397323308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 15570526312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522827) (lf 127556503011396) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 6641602564839673528336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 7084369478396991160372) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 8707502788712033533960) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 878288798419763216) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 774704903049543708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1053954476615417994) (lf 9298113881832055013440) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 6494001588452941152268) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 7895990176750040891422) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879316) (lf 1062934733606715404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675347548) (lf 17181098006) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 1062939682415673380) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 130857722298476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (node (lf 15637717129) (lf 7084360451406527102992) (lf 15637717129) (lf 15637717129)) (node (lf 125907571875973) (lf 7896125296833490157620) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 127552476479496) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863553039) (lf 9663963152) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155303) (lf 9297969746852769595420) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 963882476215320652) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 107761669537806) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 1135001672419401772) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 819741998834958366) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1098963530759962638) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248936127) (lf 127554355527716) (lf 17248936127) (lf 17248936127))) (node (node (lf 10551960982613777399830) (lf 1335374) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 11543363628) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 882802294390292528) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 1153029267886997542) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 1153022671488221232) (lf 90119)) (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 104465551409306) (lf 117659287601196) (lf 104465551409306) (lf 104465551409306)) (node (lf 6376054863) (lf 1098975076504469552) (lf 6376054863) (lf 6376054863))) (node (node (lf 4899020807) (lf 3440987) (lf 4899020807) (lf 4899020807)) (node (lf 828759099600830600) (lf 98965710602256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 12080234548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 7305649318299359805448) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723237347941498886) (lf 1135014318145765392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 8264961085922410414108) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 9298113888429124780108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 918841538044854318) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296319140) (lf 7527136360068471586846) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134471) (lf 747682760227078164) (lf 14430134471) (lf 14430134471)) (node (lf 140753462083774) (lf 17181212708) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8560181070686570725444) (lf 1335443)) (node (lf 10773348927598900822020) (lf 15033983072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 9297978763947629002798) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 140750642962500) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 918813494055895056) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1153029265873731592) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854093) (lf 954848888547205148) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132681342992) (lf 8265060165114212745244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510190665) (lf 138553498501216) (lf 6510190665) (lf 6510190665)) (node (lf 134705544077493) (lf 127553281785876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 1135006073083625524) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 963857187447881758) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034138824) (lf 11007123492) (lf 15034138824) (lf 15034138824)) (node (lf 3449251) (lf 135251742343216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 6420178585559972954128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702576) (lf 963865983540903982) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 140753327317100) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390292621) (lf 7526983236581629083676) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 7822338327135587500096) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 90169349013516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 792713258540826760) (lf 86866653634590) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691405331) (lf 7084324430306089467934) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 698139315498287116) (lf 16309199059) (lf 16309199059)) (node (lf 1112522164304265398) (lf 90170020102166) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 153933104447496) (lf 12885450816) (lf 153933104447496) (lf 153933104447496)) (node (lf 35737953558581) (lf 7379508371979579588652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 16375570548) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 17181474884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 4764852231) (lf 4764852231)) (node (lf 12416589991) (lf 94567664025616) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 82472499068936) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 864770297789153296) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060967) (lf 7527055294175667142684) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 112163608428616) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930401964) (lf 8707691942095406694412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46731190509587) (lf 900827139401121836) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 7084360459103108497438) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 698140415144149006) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719069) (lf 7305703369191469744150) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164998020038606860) (lf 963882476215304259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 8265042159511796252716) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 828753601303609382) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 17181818990) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 7305793459875714990136) (lf 1106053)) (node (lf 303139) (lf 1135023665269669972) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 138550008840236) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 882806692436803640) (lf 1843423) (lf 1843423))) (node (node (lf 9731907719) (lf 3440993) (lf 9731907719) (lf 9731907719)) (node (lf 1044936280432230536) (lf 7527091316375616405520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 47834058006599) (lf 117659824472116) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 9002758780282980319240) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 878296495806578716) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 864776895597117468) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 138552156323916) (lf 7449731143) (lf 7449731143)) (node (lf 8389566549) (lf 1153011674090078222) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519248516) (lf 11678277678) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 1044920335634071572) (lf 14967038103) (lf 14967038103)) (node (lf 17248821441) (lf 108862791794726) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3424567) (lf 1153049061109858372) (lf 872488965)) (node (lf 15369347237) (lf 5829873768000938803216) (lf 15369347237) (lf 15369347237)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1071965573368102982) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 954842291477528592) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028807) (lf 1008906378532208694) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 1153030365385375752) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288473615) (lf 10940022812) (lf 3288473615) (lf 3288473615)) (node (lf 106114751783085) (lf 963856087936253980) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256589733960) (lf 10402988040) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 1103514964915290292) (lf 135249863294996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145159) (lf 12215148598) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 8265096195010743402526) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 11812167728) (lf 761931) (lf 761931)) (node (lf 3383707) (lf 127555697705016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 7379409277394614468624) (lf 15503581351) (lf 15503581351)) (node (lf 106115624272048) (lf 8265096203806836424750) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 8264852999531353325596) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 9298077853035035983936) (lf 15638012041) (lf 15638012041)) (node (lf 110016824868412175078228012) (lf 107761535320076) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 1008893184392585246) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 8264916051025648255006) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 747682759690207244) (lf 16309182611) (lf 16309182611)) (node (lf 7852597305) (lf 107762206408726) (lf 7852597305) (lf 7852597305))) (node (node (lf 237595) (lf 918844288233209928) (lf 237595) (lf 237595)) (node (lf 4362543159) (lf 98967589650476) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 2097307) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 134153707094086) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 15637880999) (lf 7084333429808762830864) (lf 15637880999) (lf 15637880999)) (node (lf 97926090784102505085681668) (lf 900818886755680308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 9002686722688942260232) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 918813493921603600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076637231) (lf 1153049057351761932) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5704425477) (lf 107213927071788) (lf 5704425477) (lf 5704425477)) (node (lf 93091568025198314593337364) (lf 7822230222052832739358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295802005) (lf 792718756098211854) (lf 14295802005) (lf 14295802005)) (node (lf 140754468896988) (lf 8707908120375079010326) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 990878240020267148) (lf 13690830915) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 1153018272636338212) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1153029269094957112) (lf 1597573)) (node (lf 1351843) (lf 14362632278) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 1107986673805738040) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251147) (lf 864770298527350800) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821735768159698950) (lf 864791189248278582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 7305739390291907379208) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 819740897712562204) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 9298023790048298139676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 1135024762163740750) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 1153055654555844622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 878307492533633076) (lf 3691241495) (lf 3691241495)) (node (lf 30239992635415) (lf 9298059819944828796958) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 10403102742) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 17181229094) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1153052359779008582) (lf 1409392645)) (node (lf 125906229502117) (lf 7084252365015470014480) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 109962840309806) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 140750776918086) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3309943) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 9298113855443775946768) (lf 59927477723173) (lf 59927477723173)) (node (lf 4899512329) (lf 116560447045686) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 1135014318951071772) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783057) (lf 8265096193911231774748) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256589701136) (lf 828747552714588168) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7986798679) (lf 9002893894868871446548) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 918839882200670272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 117658348077086) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007711) (lf 13154345028) (lf 1007711) (lf 1007711)) (node (lf 3260681) (lf 135252279214136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 86871082516496) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441873584) (lf 9298122879135705120814) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852630117) (lf 8707493781512778776584) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 702640711203520528) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 6715389547731715719196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772262603) (lf 12885540928) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 135249326424076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 1134996726899245086) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 7527055295275178770462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502136) (lf 130851950936086) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1302683) (lf 13422362659) (lf 1302683) (lf 1302683)) (node (lf 466997) (lf 100067101294636) (lf 466997) (lf 466997)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 134155988795496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 15637815461) (lf 7895990169053459496976) (lf 15637815461) (lf 15637815461)) (node (lf 117111747322053) (lf 9298059832039456702516) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 101164197019656) (lf 1892455) (lf 1892455))) (node (node (lf 25839664226315) (lf 954842291477438480) (lf 25839664226315) (lf 25839664226315)) (node (lf 97318524510375) (lf 7896017197248293535772) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 123158724870216) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 9297969747952281223198) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1044920335231418382) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001695) (lf 101166076067876) (lf 17249001695) (lf 17249001695))) (node (node (lf 1302559) (lf 116561319460942) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 954857684640317484) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 140748629696550) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 1153049058962374692) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 8707908139066776682552) (lf 1597575)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 7822239238048180518958) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 1071964473856475204) (lf 17248821469) (lf 17248821469))) (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 7527172381168909221904) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 109963377180726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206245908614) (lf 918841536836894748) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622125) (lf 109961632350236) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302231057) (lf 123159530176596) (lf 5302231057) (lf 5302231057)) (node (lf 134706483601589) (lf 96766955749396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327059) (lf 954862082686738484) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 8265060166213724373022) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101255881) (lf 882790749182656534) (lf 15101255881) (lf 15101255881)) (node (lf 3293443) (lf 127555160834096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 1153056760912593012) (lf 4630683653)) (node (lf 30239724199943) (lf 7822122127965194256400) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 8265060175009817395246) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1108013062084804712) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421184014633310388236) (lf 6346391615862070296604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 9298167919530025418806) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 783715955963707422) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460881) (lf 9298122869240100470812) (lf 12953460881) (lf 12953460881)) (node (lf 7718232147) (lf 1062934733338279944) (lf 7718232147) (lf 7718232147)) (node (lf 16577880247) (lf 8707908119275567382548) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825393685) (lf 963877535526600768) (lf 3825393685) (lf 3825393685)) (node (lf 9076626847213796245654) (lf 7895990184446622285868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 15570264168) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 129755526299716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 11879637157) (lf 7379472327789397770256) (lf 11879637157) (lf 11879637157)) (node (lf 680003) (lf 7527091336166825705524) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1152999579059339272) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 774708755769425936) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 7231916387398939181068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 8264925058224903012382) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916741) (lf 1071941932861472780) (lf 14295916741) (lf 14295916741)) (node (lf 14020088513050675347516) (lf 6493992586751244533782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51129237020685) (lf 112161125417036) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 134156257230956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 12416589961) (lf 7379508356586416799760) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 112162266251316) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 129751499767816) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 10939924496) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318524477583) (lf 7084369465202851627036) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 13690847308) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662515) (lf 108861181181966) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 819750800632234030) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 7896026205547059920926) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996332616565440534) (lf 1107970730014720014) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248805055) (lf 129753378816036) (lf 17248805055) (lf 17248805055))) (node (node (lf 10551960982613777399822) (lf 639043) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 1135001672419491884) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 891809493645049904) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1153030367398641702) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286727) (lf 3440941) (lf 8707746005082144538672) (lf 286727)) (node (lf 999903581552459926) (lf 14228414548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 9298122878036193493036) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1107982275759226928) (lf 6376054815) (lf 6376054815))) (node (node (lf 1140924421) (lf 3318163) (lf 1140924421) (lf 1140924421)) (node (lf 1044936280432230564) (lf 9297969740255699828752) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 1135006070466002996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 8707601867903835865096) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 711654507528044572) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 100066027552796) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566579) (lf 17181032462) (lf 8389566579) (lf 8389566579))) (node (node (lf 954862087519248530) (lf 95668451000366) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098979476296319124) (lf 864777995108745246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16577650899) (lf 792718756500865044) (lf 16577650899) (lf 16577650899)) (node (lf 135255903944894) (lf 96768163708966) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597587) (lf 3522869) (lf 9002902928456405270596) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 140750642700356) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 7822338300747308433424) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 9298077847537477845046) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 8560181037701221892104) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 954870333855924252) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842879504) (lf 112160655638556) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5167980561) (lf 698134917183275016) (lf 5167980561) (lf 5167980561)) (node (lf 1135041812513980628) (lf 129752305074196) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 878307492667850806) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 1008893184392675358) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034122440) (lf 11141341222) (lf 15034122440) (lf 15034122440)) (node (lf 3482023) (lf 17181311024) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 6641539514444890226704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047669808) (lf 1008901980485697582) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 1099009161364930670) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577771) (lf 711654508266242076) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012101) (lf 7896125303430559924288) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590604) (lf 91268860657676) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96766755192972) (lf 107212987547678) (lf 96766755192972) (lf 96766755192972)) (node (lf 92487031301390908245950482) (lf 7527046288075924013086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 698140415009931276) (lf 14295916691) (lf 14295916691)) (node (lf 7986913385) (lf 91269531746326) (lf 7986913385) (lf 7986913385))) (node (node (lf 153935386165268) (lf 1135012667535679552) (lf 153935386165268) (lf 153935386165268)) (node (lf 3825655861) (lf 7527082324569524437036) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 16509747227) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 127556637229126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 2617434119) (lf 2617434119)) (node (lf 11879637129) (lf 9297933711458680799248) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 6124994647185017716744) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 878307490117713936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 783712102304301084) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315497029) (lf 954873077803106376) (lf 7315497029) (lf 7315497029)) (node (lf 9298226494919463764140) (lf 9002839847275296391180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329093) (lf 918828892922937388) (lf 1946329093) (lf 1946329093)) (node (lf 64325255864341) (lf 7379508364282998194206) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482325) (lf 10403037198) (lf 16443482325) (lf 16443482325)) (node (lf 141304224653533) (lf 9002839852772854530070) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663780156267462668) (lf 1008918479804039244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 109962706092076) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 882796796832153638) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 135256305746036) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 8560172056890246201400) (lf 1138821)) (node (lf 319523) (lf 1135023662652096579) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375))) (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936280432214152) (lf 819734302253563920) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98530627489893313900199942) (lf 123157382692916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 1153012773199069192) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 7822284264148849655836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302181903) (lf 14227767374) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 1153012773601722382) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 900806792127774750) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 1071941933398343700) (lf 16577650887) (lf 16577650887)) (node (lf 141304224555201) (lf 129753513033766) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1153056757691367492) (lf 1409359877)) (node (lf 12148056197) (lf 6346382602065745772560) (lf 12148056197) (lf 12148056197)) (node (lf 1581247) (lf 105564793733166) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1098987171132375110) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9664315408) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 12214452278) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 10469531676) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524526737) (lf 1008892084881047580) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396644405983100600336) (lf 738675560167014408) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1135041811574325428) (lf 17181081620) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 819742003734659206) (lf 12214362166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 116558836432926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 12349300792) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 129754720993336) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 7526983229984559317008) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 116559910174766) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 86871887822876) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 954868679756595264) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944442740780) (lf 108861046964236) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 792718755963994124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206716105818168) (lf 108861718052886) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 253979) (lf 109962102161480) (lf 253979) (lf 253979)) (node (lf 466999) (lf 9297969755648862617644) (lf 466999) (lf 466999)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 15637733513) (lf 7379481334988652527632) (lf 15637733513) (lf 15637733513)) (node (lf 97926681079912863791333380) (lf 7822320306140008218676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 918841536031588368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 6715425576528734748700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 9298113886230101524552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61029808201775) (lf 81373390077966) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5704687637) (lf 963864884029186092) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740197) (lf 7896017198347805163550) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416725) (lf 828747553117241358) (lf 16443416725) (lf 16443416725)) (node (lf 140754468831452) (lf 1153049058022850582) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 120956816408724) (lf 13691805772) (lf 120956816408724) (lf 120956816408724)) (node (lf 516139) (lf 8265060173910305767468) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 8707745998485074772004) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 8560181064089500958776) (lf 1138823)) (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 891820488761327684) (lf 1843297) (lf 1843297))) (node (node (lf 13490004101) (lf 3309923) (lf 13490004101) (lf 13490004101)) (node (lf 3154468875) (lf 7822284257551779889168) (lf 3154468875) (lf 3154468875)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 8560117987306438590472) (lf 16577781959) (lf 16577781959))) (node (node (lf 711647915559436422) (lf 864776894858919964) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715618958) (lf 7527172387765978988572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644899552838074382) (lf 15033172046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676543674628493180980) (lf 1153056754067488782) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838725143) (lf 918841538447507508) (lf 5838725143) (lf 5838725143)) (node (lf 65424633159703) (lf 918821190637289502) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 738675561106538518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 101166881374256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 1153056757825585222) (lf 2483134469)) (node (lf 125905692565637) (lf 7379400270195359711248) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 9298059828740921819182) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 117657408552976) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1153052355618258952) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244958226898321416) (lf 774708756708950046) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953460909) (lf 116558702215196) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256455483408) (lf 882790748243132424) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 7986667575) (lf 8560181044298291658772) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386419851398) (lf 107215269249088) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 13288824902) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 17181376568) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 9297870661063897497616) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 78074452492296) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 878287698908119056) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 7379472334386467536924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980235) (lf 8265096213702441074752) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 17181016076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 783713201815928862) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 891797947766325260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1024123) (lf 134150485868566) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (node (lf 532537) (lf 7527136367765052981292) (lf 532537) (lf 532537)) (node (lf 6510321741) (lf 891802896575283236) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 135255500439656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 12416491657) (lf 95667175669776) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 918833285265195060) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 107761266884616) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 963849490866397200) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 8264952078723155656732) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629957) (lf 138551887888456) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 96766553096206) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 7084369466302363254814) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1062934733740933134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001663) (lf 107763145932836) (lf 17249001663) (lf 17249001663))) (node (node (lf 10551816850382935736334) (lf 117653516173379) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 963864884029276204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 828759092217905179) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 6789194543922755797030) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 1153049060304551992) (lf 1204363)) (node (lf 10773132750418740527108) (lf 15033172003) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1098986071620747332) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80396297311661228071944203) (lf 3309929) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 900799095546380304) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 918834384776822838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 85767142006812) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365777) (lf 9298059818845317169180) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510207049) (lf 138552693194836) (lf 6510207049) (lf 6510207049)) (node (lf 139104664461525) (lf 101165002326036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447049751) (lf 1008913530995081268) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 112160789856286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101239497) (lf 891797948437413910) (lf 15101239497) (lf 15101239497)) (node (lf 3326211) (lf 129754184122416) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 85771570872336) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568176) (lf 112161863598126) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 140753058881640) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 6641539521041959993372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 138550679928886) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 81373255860236) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 97316510998665) (lf 878307491057238046) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 123155772080156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 1071941932593037320) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 1153049057888632852) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825393673) (lf 1008911880586788928) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651826838) (lf 8264925065921484406828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 15838961772) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 130855037943876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 7527046280379342618640) (lf 12416508069) (lf 12416508069)) (node (lf 1614019) (lf 7896026217641687826484) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 81372987424776) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 774698305241579536) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189349415) (lf 94568469331996) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996997) (lf 117660629778496) (lf 5167996997) (lf 5167996997)) (node (lf 1135037413930598604) (lf 1153018271025725452) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 95668115193886) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416787) (lf 1098963530625744908) (lf 16443416787) (lf 16443416787)) (node (lf 14020088513050675216444) (lf 7305649325995941199894) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478020865789331144716) (lf 112155421147203) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526453) (lf 7527172396562072010796) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1098968479434702884) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 135255768875116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 15637881009) (lf 7527082309176361648144) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 9298077846437966217268) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 130851011411976) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794823) (lf 9664225296) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403519221927) (lf 7527091322972686172188) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097464516) (lf 1135019264605536332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 127552879132686) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 864786796906020910) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 8264961087021922041886) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 698140415546802196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999085790) (lf 130852890460196) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 86441664369572064459407374) (lf 1597518) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 7896161321232462676012) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1044931880975925296) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 8707908129171172032550) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p39571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b842b1856b0e5e1c9c31c915906561bda8b7c4c70d514566201907ea14701440c247a38cd21d8c36f86e10fba1c1435e87790ee61dec851915d22b20b1c84b84050dfa1c9c394856706e60d2483c86490dea1a4c19b87a2a2d3148c68947a38f2216642cf87a320330f5c1e78c988f471e8c5838b3b163a2cc42468737203145961e78fb4a2b319a43b186df214645743bd87730dc21f7438286bd22b20ffc14c82c90dee18e434987270e5215bc1c1916922c9089e10690b9044d45ae20f8440a2d3411c1e187910b32167c1ed87a3a2d21e8c463916b19ee34646918cbf091a1cdc7e7516b8bce1d6a8b4c83d11721d3c8b58737193245a4611516d883e110a8b5cc5319be45a620f91678816110a8b2c3c3208e0f6c3c88599160e2cec8b287371177232c3a787a58f4a22ea8b2cb431626458e206875ca2c317643ad446f88ae11ba8afc8c110a545762e185cf0a014566851877b0cd21d8c370915905a5456e1068222a2b319a420286fd06ee1ca23ccc84b0f32455644e86a28ebb1d5c3ae515380de026a8a6c287051e092c04d514783763d62851c7790cd21d8c36f86e10fba0b3c07182d109ea034427e90a30ba2451c2af8726a147075c8a686450c8e428c014514b861e1bda851c6390ef61dcc3bc91570c72173420081d721461cbc0c2904707061e441ed915305121aa42ce914a8eb71d5c3ad515380de01cc04885970b45428e38e9153050e0a1426690a2a2a717342009153051201bc8aa83c10f1a0f828abc24b0ded455603780730122165c2d251538ade428c141859f0b361e441ee914aa2a31d5c209875ca297075c0ea81b32295453620087270e5215bc1c183df07b61e442cc859f229a453e34486a8a29b075c0ea81b303aa36cc6dd8d95096633c45c9819f1939452e6c08d2d037636528a4c4570ca212cc23746fba0d21bda2b1c7630cd213c427b87790ba21bec2b18726a28f1bec2e8514586c6194c01d82249d7b04cc0968ebca2871c8c3b6514182a6061289fc43b225503c630a843b0f0903b6076800f01e144be8978618a27b17c423a8500a27718443a18782a2731e041d58316a26f073c212819503f544d60e78427020207f2884c41f221144ce38f87190c9144c620b86c50ec144be222912d911e2244421512b83aa081a894c42f0c1a1e343c186910bda1dbc357818ca24f18343c69125885e1e12891c57f217a1f92890c5f70edd06363b6876f0df219a43244187830e00440c6511f80a2120a3cbc00b0f321e5a88ec6b509b5128e03e84a2a2370cb422647cf917a1f3a251c4610b2a1a5c251511988721e1a88bc665090144563298222a22710d43c045718ac615c42e8511186a21012887c5f10a0944361a483b8a21701440c45109881a1112883c01f036144160a981b4a207117c10a8053005144062a185d0a1ff12f487948a9918222a287ecd790ba143ee33980530909213e443884ea1f3230c3f750f78df21d1287ac35707c143ce34690ee8fef055420247a1809e0e040c442fb8f421fda056c1d901590bd617d82f5080943c6230849ca1df118424f50e588c24392876d0af1ad943ae1158028a1bb180c3048bf88fc343743f050e98cda1b8a873c25b0d2a1a643c350e58d36127a871c21704b543860ac81aea1bf17bc0f850dd91a6222286dc17d02ee00a286cc2990629435e0ac8404a1ab1a5c869c46109454346230869b094542ee0e990baa19f150c2bb47bf91661efa866c78b1995432e685878d199543260e981f0a18f342c3c48d0c8f9322b43e448a79166229a862c6f90e4d209e2f585008f571eac41350c38bda1dba860c8c3109521d6469887490c31f5c44547a78f4e2182402c8c9100942fe827888a90fb224443e50bd8f4a21e2859c1d3216542ee2fc81f080130cc422740078012001c000865f08de089485cc84f110e1fd285bc5f70a0d1f762fc87dca16b209445e87d8a16717ec0f850b19096230c44e50af83aa076408b50ad8e1e104c3af50ab8d5e1b82854c2990621429e34586a8a14b0a6436d822d05a9428e33187290c721aa2850c449119d427e05786bd2125427682790898822422284dc3c107fe0c6284cc0e103e1425e10c909584361012849c29905ad4246550832317cd423e26b85d0a11b1b743b850598eae4162845c075022d1eb63d68829073542263ab85e70e1e1d7a843c41d20b542168318442a10720f43ebc8c90fad42068318440a0ff08a4169507d881a10245f442098226082283dc15b040d208e4648822a0f3118c23285d0a0ef0d0c1b650758a76156a839c53b0afd41c6071823305b141be1b79068a0db0d24834506b881a102c58f506985321012833c1cd0bce078a832c75707a61c3c220875d20c7413c41e4a4d953e040452650618f5a21d42bf505f883e107460b505d85e60fd41cd505b86860e6a82cc5e70ebd415e33186a8a0ab19bc24348958fda047646087f88237046c00b811c908b1eac42247958f2a22543154811915e2042406c8d31019414e0a98028a0a30754104504f9192231a826c83b2097234c3f047e991221fa2824c0af05ad411e1ef844c8fbb074c07281f08f53107c20581cd063a111405a884303ca11263d487dc83df074c0f7444788920f8c2235045839a176c20581e2a087073c301842103f541061e5841d088d40fe35d84030ba1) (q (ReplayFast.packedGroup 6 0x23243dd483391a620ca414c8d31051150645685408f3722b43cd48379166219a3dec8c30f791e4e46087928c5722643154835912e18aa2ddc8850b7520ce44085ba903f220c2dd454190d615021fbc83707ed207641a83f68f7720cc1fb4347903e0d1a3cdc81d068d027e3dd809e80171e6c00547938f26002a3cec79d00151e7e3cf800aa3ef1d8c33491f6a54318fc370529f8d0e01ac94ec50f092107b60e981eca5371a4c24d525580ca495290ec06b24390efe23083bea3bb11848ee51cf842a473a111c6590445465e0359196a23b118c88e51358c1244d288fc45f223d446e215911aa22f117c88b50df83a6437a0aec1d702b90a8e10c82a289b7118c26d41eb83a607aa0f9c1d303e508e610a82388907117c241448988be1222250c46109410d5610d83548a9f11942a7420583aa0812105c1d50415080e0ea8202a0b3106482c448588be1212240c45f0901165634b8594a45f0864917513b886a44ea87dc45f21f542362fb908c9e1301940358f08a5330ffc1fd83b8a52f09240d9449d80de1184261859109394a560838028a527188c3785291897e43ba947c69321dd4a3626184610b1e0efa945c6af0dbd48d63359234a513183c2d2506d886241b2943c3570311200641c8800a50b135c2825183841e0b948c15283a3021a8a940c01f023121e62dd88790afd47ee8fd86a283e317e40f851d98d2e476293fc88b10df2324437527da10610fa34cc699075643da93dc07d21a115ce03f90d08acb15cc2b2447188ae11c2123c20f048d491e107867d248d49e632886a2a45f1acc9175213841e49541769212a4ef048c045527580a200a28fcc20f23f149ce2dd887990f222f444252718cfa485a937c07921a549b6328926b8cee1a8a8e1d1c30f711ede3db8327110e206a8f2c07d23c915862b085d08b2b118403e8595094149a6346849f88c201cc24f48a5918622923e0c8c10f8122ae45988aaa4cf1fe41935265823e0b741935263803e047a8bcc20f22f148663329218a4c31294354525f8c1a187a90cc56d2431497634786a89063234c41883f6a4531a349145217841e485a92dc0e50309496637b863f0e89495e330922ca4ab19fc28a8490a4a718fc37b525187224872927c42f208d4936230868d098a127a243c45f090d492e24887c3820a1f0c42b41ed8bea07b2924c62f0ded45e612283290ff345e43fc52478722091a91ac45f009a48d2922c593075a06ca921c2f7080949061b88404a33b083c8ce51e58d1a118426091e4a47f18ec31e8028a47b0b7408c523ba20e045a91cc459072e47b490e9203a406216291bc4610cc2013425e923589f61212919c4f909e61742914c665245148c62c981b4a45f0bdc16380a7054522d637e84048e731a0c22c91ed0af6216439c888711694676342919ca45b1abc371522b88721012914c4bd0d51489e22b803308e1489635786f6a433117c90c52238fae1f8a8c2c2a10809212e8c2884aa443083c3428397048d487e34684610982127a90cc051243148761078687048d486e21d86150f0548662638486a42f0b8c122521585ba047a909c85924060912908c0492281483e44d86a2a41b10ec905c61522554826006801d0cde15ac24352078ada0612450c7b91072228435142c5858a1012902c7450d22449a901c8870ffd480616784fb01d547fe2c691fd8b1217428fdd15f113547e61728244a3ef1b848fac63f0e4d439603f90e4a3e71be43378648a3e319bc2b59158a0ab117c82a51ef872e477a8f6c6830af6124a8f5c8870f6d0efe34b807309410ef61de83f9077d47a60208139237145161069144a3bf083c8ef51e78ffa1f0e45987c2a3cb164425051e3802200340d751e1801a06c28efc67d00ce091a24dc4610935477603c849ea3b708bc0c0838aa3b3163c24d51d78cca1aa28eac40d080e10245e741b7886a1e0a0d9c1b7003206ca397c4210c0644ba395c15303051ba639786310e5507c606781f08dcb1ba431786e4a3a71d5c2f180b922621b1415f88cd101322bc40451d185260bca8e7c673047115962b285d0918f0bcc46388c9101d473605080e6a3971be439451c98df219bc39443a7874e0e8c20251c788620eda8e2c15303612c9605c8b24a38720e44504223841a00dc15b8222a383054c0c451bf82fe0e1a8dec0a1023146ee0508114a3730284075507b83aa41ec2e851b782ee46aa8dac6130369096e10b869904b546ce08c829b01420b628d8c45f0bd217ac24451af866e435e2178452840f435c10351ad866e114a416c8bd105946ae2fa81eea3530b5416d829b01d1469e05080e8a34b07640e980e8a347151438151a18142045a8cfc219053600a28bec05f22f946761c98246a33710ac2265199803619228cbc68709231164248519588b201ac24948b1915a22c28c9c3490809464620182d2a31f085c34a8648a31b04743d747a3895e1e8a8c5c4cb0d5146268c48a870e1a2a0a8c4c70f0e262ad28c3c08b0fdf1fbc8c2c8c30f6120664598818a3071a8c1229181823a226a434c88710d145e646088148f471e8c8bc808aa2ff457c431517d88b212448bdc08b10a7214c8bcc8c10f5d45de14c830ea2eb0a6437b51738aae45c64658871917a21c28acc45f0992011c24347a388b2083c3fc8853048e1cdc24945638cd21d8c36f87a309f6) (ReplayFast.packedGroup 6 0x3940c3537b80ee4bfa3d0c56f0f41498e03a926303714de632980310f621ebc87c811d110e0894957840f05264dca9bbc031025e461c9aa53758c2644aa9b9c67d00ba4abc9b98246901f203c17953738686108c179881110394dc633e936f8ca61a8a9b6c60d0f054dae03c928ea6d3012c0a54f718aaa3dc29b3d1eb26cb227c9905363833a1e5a9b0c63924a54d063399340a6bf12f48a7535d8ffe12948f5808aa50f197c943535b8c2641429acc6fd06a94d5e0268482a47312ec91c53558ca64c629a9c67300a6122288ec0a522394d4641e8442a69f19ec2588031269b194c450534b854610129a4c6b705454d1e31f862f0e5949ae329926aa68b194c33b9155263149de016805924ed4d0e2c884bb210d4d060298486a67f00b433b813111432284045458b8b1616142e8527b8b2249ea99ec56d223d47b633b850d23d94cee32f846f22b6137415291b8a0ab014482a51f98d0247e2999c36526654ce603e90f2a66f137499ac65f08dd4cce32e8224a513197c94453318cfe00b4098850d22f94cbe26a86baa65b0d241dd532b8d1a4772994c07523654c9e340805d02560bb4992c08b231a0912991c4bd09090b0e1618404a64312b4351531b8ff643e498d531f894e474a3ccc79908dd4c06036813901424c0298ec06d0272026a98dc3d504494c6601b82af22b54c5e01e836304494c5643885baa6270374281531190a20bec1125115a22a124a987c67d26054c3632f915b217211c2985d155110d4c263299155a1f24552983d0f904494c16039924ca60700fc32986a3113a430487c846f22b6137415291e8a50f00fc23882250aa24a1a8fdc67d23f51426415839a8a07140c2e0850890af0474980921d003e215a909c68700d60b942869212a6031a1c035811d247a091297fc30d0d2a438a94ac153252a47128c0d1811eb93bce21983ba8ad319ec44e889b2182457c8a4851d092115862b4856086cf0d9c77952fd85964bee35980a2a5f310a422752f79012207297ac619103e222a3e1c06524aa0b9c3e152f382a6442a978c34907054b761a891a299370a843244367a5ba01942878367099a12947bd867b092213248af8c9b1eed4bbe2ba8488a5db0b9c53952eb8c6e1b7a974c6b70147028c15152e7885a114a972c68924494b8e2fc81eea5c3185c2d052df89ce452296ec36709863de296dc435080932ae5d2819519554b5e3eb9044a58701bc8e252bf874206d2923c067248d4a8e34990d2a3a7018c8e951fba1ce49c28f6d1fb092142b68af8c9a9ec310ec778c61520a1326e44d927891331abc44c4857871a06d21b3cef31de209bc1b391ed1de2215c038908719363de27afc17902b93d7601c92a290af3d8403890871ebe19ec032850f0922215c41b82671eba04b48564c9b8a1e326a7b8c65b08e1326e674819b032e326c95f8b8e9de33dc41b38ef123da4b5c2d292c317254b5e0cb8cf0a47315b42434f71a58247b47b892d724713dc696091ed06ce09f47a28f790a1e3dc49538f74a5b3011c967c665090947b61b392c1259e47b296bc50f1ef14b3e7a28283259e48647ba81bd1e354b562e3861ea3db4b048f652d385c644a2953c391254d4b461a5815ca59f3ddc2538f78a59b2a041e98a94a59717e40f952c98b961402963c61504094b1641b884ca587183c10250558aea4152960c07321e14afe2198202a57b135c05652bb9bae174284dc43121354ae61ff83c0a51313a4237436780de0d9c00881b1036a10cc9449050a56f227493c5181a16249e2873d18124f10d9e1b390e705063dd2955c67b0a1e4aaa95ad2790ca200f444e92b3a18211c2958c67b092149c60319270a55f19f412252ad8d261282955c491255345fc29a436780de43c41b390e6a54f465c928d20324390d9e1e18ef31ef2143c92884a71eee47c490c838b1f023c6c1b38c84a54b19843545251850209bc91c50e780de43c492890e701354a8e2749148a1cf04847798f790a1e439a928c06f21e247b291ccef31ef23dc47b980650d0e0b8c909d115232d47ce3358484a1cf3bcc7bd8f7900ca19ec87351ed9ef612b47bc51e7818e00a28e9d29f0d0e0b8c88a5183886644e63079050a26317bc0f94f0b8a1e14347855129820a479c122511590b6200412250e78922215c41b90ad8a6a429630b85a4a1330e340d950878d3612823d1c6850f45234e2ed8618919310d489c48c38cfa460a460c67f24251ce60348738917b105c8e945638d5e158a459c21721cd22be02c9270915b017490b489988be47ca44bc06b2471224622c91ec911f01ac9284887841a4452442c7572261220e894912683c707340f141f7839e07da0fec1cf03f922062fc909884430834110421f841a087a112c20d044907960e681e483cf07340f341df839a077a0f0c1cd03c111ae22b846a88db115c236447388ae11ca435c3c5210d07fe0e781fe83f7073c0fd41f9839e07e2120c20f0481124e22c8492848b083c1224243841e090a104c4370411219e19590a4908f1d5c856475f8eae1d7a247c459091d125622c84948ec31d5c3b0409f908e027a417c847105d1fae42387ea8fbf211c3ef47d3908e1f4a41cc891111d1f4644887d08f3f20e43cf47b990721ee23cec8870f392166443885890bb22bc42e47c5915e1f12412c8bd1049207e464881e8f77))) (q (ReplayFast.packedGroup 6 0x521c49d8e411bb60b9417380371bda35dc10b811500520484470493b92ba07640ea811f03ae076470082170052117c49d548792ba07640ea8d5d05ce047c6a1547fa90e51fc6ad5489926e243420182d70b9e075c1fe85c303b2141c22f8029042e0c444b28e0112ba521ca448d5aa90f0abc1598dda9c03380417382e31bdd38062e785c90b8617346b582e521f925960ec81d5023d24de486840305ae173c0eb83fd0b8607640ea8e011a9e380c6e89487056e141c22f8029042e0c446f1895d05da047c6b6490d88060b5c2e781d70b8607640ea890d1c02353c4b48dd1056e521c283845f0052085c31e89371bc625941118dfd0fda1a1c035811d048a0b7408f896b020235b2a43cdd1056e13ac4b349699a9e380420182d70b9e075c0e985c303b2085488180290a0e37ec23084ed0cae00e46fe8969123a02d4477948d139a11bc04c88511a661ee4a43548d895212ac6ff827b1a65522e6f382e31ae152266a68d431a960b8c158895c921b24342e781d70b8607649b282b10566352c10a91030052141c70889eea90b100c1fe914aa90707640ea811f215e0b740909324a6cb100c16b81d703b225d4722c9790051390e210844292cf075c0ec896712d200a2708c4eb09ce355249dc1d512da25a449d81011ae213b46a1490d83ae07646ad890d005208546ed82af08060b5c4ba4965a1de12fc25e8288921b100c16b890d1bda356c0ec81d508be118470d8e2b00721a1c03589651bb60abc32f915b1c221fb24b2cded08c238ac035868708be386c01c81d903aa259471b827b1a7a04bc255808b0f5e384608e9217048a48546bb49659bda1184715845f1c3619444b2884f1eb925963439364921b173c0eb85c303b2085c014845f0a0e520c6ad890d1bb6097c1318e111c6e1d2c72287731c85243622f8e1b0072074c1578969121a02dc470c8e11c6e117c70d865f00721184715826f1a7a12aca4248e191c21184715845f1c3612a444389650fea02648f58d3d290f017c0455483a9065202a42c05f2701520e1588978a903118422f9481056625e2a40c1d703a635546ab8d4b0cae097c13082631aa6349c6ac8033096e19ec351889d218211c42a881c1030a35124aec1d703b225744ad8028a8ff0ac46a5547d832e07e28a1c5f3228551ee125824d21a551e605f81e4a8ef17648428760a8eb10741cc844328e720b441f54718d6a1742a37c219042e0c3aa36c5db278551ae8598049288d51a60d181a90051519e2cb85430b4d51161c09444a8cb117c23184fea8c71c6c3908648a8c310cc30981ab2255517e31c862d0e5951763d3887aa8b710cc0d38202a8b3176ca27945790c21862a2ac66f20aa121ca29c0e103e551460fe82c18fc2186215ec2c107ce0af2a27c415016a0792a26c6b109b5512e0468333029151262fd876ea88f17ec0f7544388120c74a2154458ce208e226fc5b909be156218bc6110f050c4e18b83fb0625510e14982bea88309241de543f8cce08e29e9c3d327a550f621c8784a877036c85954398bda18343c4861ea86f036c0f95435862a099418c54258bda5092a19c80d05dd50c62ec8846a85f10bc3c58452a85b152c0ae5415a82a232aa15c42f28531e2c22854278f161db29e8c15f27a150963c7876e8dff1bfc2a7537f8e024dfaa11c8bb20b1497e3c6925e90571eec415839883cf202c22481e6a84319c43368770a83f036c85d541b8662114a442c5e31109201e204941b107a11041f783ed057e0db44128806a8372014411941aa83b0fb41b6541b857e0fd41b6522d8cd248b2a0cc60d0f0d505e35e8770a82b21c42ad54138f3a20d2a08c8d12769503e38793f2a81b0f74226540b885e11329f7c5ed0c1a1e2421a876f0f061e1436993eea81303540648028a80f0ce41148284a80b0d241c354038b8e1412a00c66b090d4ffe39b886aa10342043af53fd86861c549f153978bbe1d3c9cb875ea7f7418c3b053f98b9614129fbc0dd02954fd63c4876ca7e70d0c9f1c41327c507fe2128607033e1cdc0ff839b27e320b43f253ef8d2206329f6c1d908094fae3ef8872917f211445f53e9a09e1d7a9f3c5ef271d4f96304810103fd4f8e1b6882511961d7a9f0c42f0f16114c9efd0b30bf60b3c3b753dd8832179c35e8760a7b708a49eb93d98ec60b529ebc22907094f5606c90b2a7a71c4c3a753d18e0a0e1a9e7c07700514e2e318938aa79b01b408f53cb81ba0b5a9e4c5df108d4e7e21b939ea78f1a5c24d53c586764e6a9e1c16903c54f0633086df277f18dc35453bda09e211a9ddc38927730ffc16a53b78bbe1c343af53b58e1a4162929d1270b3210bc3068783240a1a4492953b382fe07ba9d8c6c516854ebe2178450a75b10bc9d5c3df08a14ea64388556a74f0cd421584528abf157c2e853a5891a160a9d1c5ef03dd4e860cd839aa73f043c89c539d867a4e6e21793998f1a114a9cbc7a511954e5646587a50ea94e4e209884702d2233c22481e2a723136c2e8538f81b243229c6c2d3053a1b7a9c5c63f0dbd4e2621483d908994e1e2b786e8a70b2d3c05f8ace9ec709241874e8997f633f405f8b309cd301f48784e679ec639a403580691ccd39a67b18e8900ce39a27b1c05b00ba017c7b153198cbe4c62829c07520a54e0e3438244a7034c640979186a6ff05541aa537d8472) (q (ReplayFast.packedGroup 6 0x7640eb91030a0231ac0168dab026a24dc868816511c2379404593310f621ecc3de881901860c96131821503ae076448686af0d12495c37b822b04520b74014899707a60c926f2c02d1bc924362e784030b920ff42e185cd03b20754188890ca4cb14342984de580be098c13c8de5253e1a1ca418d6e9a77017ca614c6b98d61ebc8af811d0f6236ac15782a5005a04d4470893721a205943308d3b24ca4cc4a538ddd24ae4574a6094c39b9e4a7c34394831ad1530622f868903ae076410b802908ee1aa2a53d33121820a9401685cf03ae17242e185cd03b2440c28092571c3a11bc310917d0a1e43f4a4182631bdd499615782a50b9e075c2e181d91bae440c28092571c5a47e41318de89a7736ac49b90d11a760592635cdab055e24dc868816518d634ee02f805d1bd2098c6eb4c6b9b562c5e0168135011527266cf81bb1b1505962e781d703a6170c0ec8d591a7638a40168135095e116402f926518d60abc6ec8215220614042678e19162e27244e680b10052013c6c681650f62022a0b2d0c10f2e05942364c6b9ab234ec714813524ca12bc2e781d703a6170c0ec94a71bb208548818501099e2c5c5ef89cd0052013c1198d8d02d231aaa5fc84b08d9529e932805f095e00b40ec81d52662022c9c08e390f6218843de80c31aea520c08f830d1bd5499602f84af005a075c0ec81d509d238648818dd9055e022c9c087b30c4220648be850f24ca35d2868c937294e487c69d90d103b2075c2308217005201446c69343297d43466d58937294e487c6ac8d3b1c3207640eb8461042e00a401594bb1bb2013c6c690d10b2252fe0dd8da0a97712d4a5d4d359a5610041368d3507060d8c5e654a7a43e529aa5ed1e51b3152e601694b91bce373ca5dd31921724a22a5cc02d00ba022c3d887af21f204748fc8ddd26323872a53c9371b56075c0ec8d591a7637aca538e1922060a22a53c05d025e00b427484b501161ec43d790c1023a11bc31088ad048a529c6ba54b783ae074c027837b030552d63458786a96735346f78de9293a35aaa58c31112c952be01680331aa952b653b8a99294b0c7453254a38cfe45f29dfc661277e1b8aa50c031005a352aa4dc661229d52660279444a68b1dcc71f493791c24d143578937094a36ac20181d7080217340ec949908be19ac88182d32936349c69782af006e4d5425681330fe234e43df869326d64ab469481450b1e030c46e84dd0c92120437387190e05526e25c8936a68b24dc0eb81d9268a440ca4cc4b9096634da9a2c9371b5607640ea84b91a4e34fc69782af26aa04cc3f8881912220c9c69482dd029604526adc11d115d24de6d58d2d026a356c49b94a31a96194c01894a123d6227c35186750cf2526ca4c4d5b9b5634b49a28d5b0b9e170c0ec81d7268a440c28088e10cda08542308029294a1abc11586e2a94f0b744b254a59a5a4d140ec81d7042a1184014804f2206529c6c481bb291e36729a2cdab1a5a04d4a569345294a3692a56c02d03b2075433d805f22fa4ddc998850f1bba35a4a41811f061a373a9a2c69f0b9e17242e185cd25764ddc9a2805d00b2016c7168de91ae6367c97f94ab87520a3a70dce17269e37526adc02d026a1a7c2e781d70b8607640ea91030a02133ca558e170cf645f4998850f1c3a35c46ad8e1aa95708540eb81d303b213a48c089cd162e19ec014822f009e31ac0b48d8aa95302c43c954a7a94e22748608f5ca94f49b493c86750cf2526c72454a5855e4d549bb87f100b2016c40c832705ba523c4b28d64a943022c02d94a0a94724dc23081d703b20854014804f1a8a06eca50d48f1a8d24de0eb81d91aae528433d805f220635540198936a943352c6ab934f80be4d3aa4fc31d14b9527604e81250f8714543e1549b8b1e434a34cc58f0d3152666b08de126ee4d1402e80591c9237cc6bb8d7ca92f017c24954958702062aa49c6af231d524631b86e2a91f075c0ea85910361523632886531bf6014c6e8548984660b4aa43c5010dc548fe0eb81d9247d520620183fd03b20754344868f1c570c4408f48e191c236aa708c13309d2297a470c8e11b7d376e0e98bed02d62b62061c09d024a030a470c40305ae23846ed8d2d1c22011c6d985c30b9e011c28382b31c5551fe6db84a91b75384601585cf0b8610046938047008a010c2838d5528fe352ca408d591c220a0c6a9838307aa2f1aa40c8870fea213c96f4ddb9bb635229b2c05f03b2075408f830d1a9a391634394829c83017c32684b11c6f19ec4504e1b9c32386c6f34e2b89da2fc26edc4eb0b9e170c282812f0566020c20182d71bb5386e02e867d290537b625284b926d638a26edc14b14bd374e2378d979096022a6bbc1d903aa356e186811e9a7b43e440b49919b3a38344c2c3a923c525a60eb81d5038206ec6e98d97075206ba4aec60328a124ee02e91f892230b9c0928326921b047c87e47f985ca1a0402e83270ff20912470c40305ae075c1fe81d9121a238410a821d220625a4014936512220acca408d5d1a9a0c441728990922311842e185cf0a0e100c0e983fd1ab6390470d8e2b12760c446f682e5130a02fc488493b8cfe00e413082631a7a38dc09784ab00be24de04591c324f12386486840305ae075c1fe81d9126e5224a3f88e10622085c72248e1a8fe075c0ec81d512ba) (ReplayFast.packedGroup 6 0x22a406187bd000a05946db8325897e4daa0b2cdab000a0c9420182d30f7a1efc2e785c30a0205946a48db31b7612cc488481b8b9e17242e185cd1aae0abc95d47bf91de030e3de8403064a0b4c0028dab11c20ff418788e310363804972895b006e0abc4af93550fe21fd43df884f01863d74a4540c3826619ac023890d11ba026424284dd018635cc023923f2521257e6ba82e31bd5256e6e782e31ad1206e6d588e307fa100c18787bd064a0b4c00281d3103618f44ad890f055e02fc6eb89832522457240dcdab11c604cc1fe8403061e1ef400281d703b2059440d8028921b075c0ec845f008e00a2471c3fd08060c3c3de80051b56355c6a68d43025a0b8c23081d703b2206c91f802921de0264471481b8b9e170c0238501012629c45398519012e29ba3dec0051b56100c0eb83fd03b21ef440d830f121a35346a1812d0a1e0b8c4c38a73012600a2486c3fd0806206c18785cf0f7a0c9416980051b56170c4af89630a022434274896712d60abc5ef80951c2125ae0998dcf1e1235a4343850f013a0b8c925496783ae0764014896712d627724b1c3fd08060c3c4af813303ae0764023923f0052190c4b186f71c0125ae157850f1ad1258e47180991301257e0eb81d9094e2434023923f0052190c37b8e0112b6261c1578f0a921b37546b88de7055e143c1718bba90371ef4201832505a600146d588e10b9e170c40d88a911de24342808911095a129c70c49118266074c4888097012624de54e8a37017e2972488c13303ae07644888028921b04cc0eb81d9008e00a4486891192223694157809911b924464b182af1b49243620084a5095a50046ec856b0ada0abc71d8d8d07120da44af48ef91c2100c19282d3000a1984a40925723164572454c40307fa52c240dc48b03ae10040ec8d4d1a9622a48ae80470052206c6ac84cb243247c4a4d8d451abe0e244b583691331206e343806b03b20754256881b26e122a60eb81d91152355433580470052190c37148a98d0e01ac0ec81d5094e484c6ae92571ab249e440dc89b023a485412247bd88060c9416988e10b9e170c22f86330c82521a3dbc2af1ba90c960ec81d72206173c2e18501042a0014022802902ca36ac6a481d903ae08540228029220636cc09984e9094e23bc04c89cc82cb11846db40c58d0e45f2002c325122203146d5893721a2059447088a90a32001406084e91aae2b5c4b540c19c2e017c286850f1c3a35c435786890dee0c347228de6800b03141928911115214646d5813509ba24dc868816511c2173c20181d70b920ff42e185cd03b2075422f910305a6495c4b587b7257638b4157890d0a22205c40d8d730f7a43e48f5811f043e022c1888005042e0304014816900a2362a3dbc5cf0b92170c2e681d903aa017c286850f1bba43f4157811f01160b743db496b97c2355a488c1d703b2528488194ae91530c9486888a91aae12bc6d58135018a1374470893702ca19842e1917d0cea19fc34386831aba35346b086af26ca085c3b986df028a23cc0c648a9864a031426e8dab126e43440b288e109d222a470b84af132e100c169821503ae07644ff90ea9153031426e840303ae074c0ec910305a63a22192c0c509ba36ac49b90d102ca238420181d703b2349c69c84e91a6e440c1698d2f24ae0abc69f850d17f503164708dab126e43440b285cf03ae170c0ec80c51a4e0c9469791030a0234dc4549257042a075c0ec89ef21d522a669c84a7007204cc0ec81d51a7e143433f949d24ca34a44328863023e430445482dd252611ba192c403043a0b4c0628d271b560abc470893721a2059433085cf03ae074c1928d2b12221a2492b915d00a21aa489e8184922334e40eb81d91a7e14345f5896b12da49d48ae4325880608741698d271b560abc09990d11a7224dc0b283fd03b207540af83251a7e14345308d351c560512192c403043a0b4c6d588e1126e43440b286610d12495c8b7915c818b23846d5893721a2059433085cf03ae17242e185cd03b204d419284a5095e12d46ab8e172432440c6c592bb055e0314486914f1c5924360ec81d512220c9c90a8d72818b00b440b87bd21f203140b4821e864b36ac09a893721a20594192890d1aad2f862868d5c921b017c0eb81d9121a352c88194af1aaa022c3d887b3218220dc23792650c4235748be8ad78a1e4d946a1490d80be23843308403043a00c4169808b0f621ebc3d990c122be20dc99a8d5524ca357492b94c11a9a4a7c34394831a850c966d5893721a2059447085cf0806170c0168325043a52ec169890d0a02385c4cbd25726623872486cc6b1b560c94201821d05a604d486881d3132e2b6452f896717be0514028847917da376c4868d8a932f117c201821d05a636ac09a81d703b2265c014814b11b9265e201821d05a636ac09a90d103a6014423b847f14ba2b5c5f08145121a05ac6c5490d805a07640ea805f26624e0404586210f6243e410f811f290605c46c28d8f04924bfa192cdab126e43440b288e10b9e100c2e485c30b9a0c9416992bb00be00b409a86612662022c6ee87af24ae457c8ae94c11a750c96635802d1b5604d4470893721a205942e781d70b8607648818501121a098c13c8de91c1e017404587b10f5e1ecc3de811d1032030c8fc8324921b00b46d5813500be45ec02f85cf0b86)))) (q (q (ReplayFast.packedGroup 6 0x36fc0eb81d9000200ac0018033006200bc45588990f86225c03b802908be386c6c482d1288a040c70f48998b9e074c2e485c30b9a076495d88991c2d22ae0e981d91c3a22646ee489783a607646b888991ad11ede37880811b7e074c0ec8dfd1c0619ec3db8bbb0f8300ac45547b79bfa085c03b87c103ae076401580330052117c6fd46f1810236fc0e981d9112e017433e86f11bfa380c4608d6d0f6e2f848be88ab806600c46fd8dd1113313ec16880ee8f6f0174006802b29051bc644b80811b8219f402e8dbf03a6076417291f9118624dc3fe87ff0c46194415288ab23d61bc4045802b01de13ec3db48978102020c6df8de91bde017c9a78dcf0cda0b44025828d04720df46f881038c9e47b2040c08102061e8a3e0cbe122f91e8e002840307fa01dc188808303aa052c08d41059be61dcc6fa41039b7e1abc002808100ea01dc0818d350f4604147148deb1b42225c7088e3c820b020469a800500ae003447781050ffe47ac04594af005a00bc4b68d44820b040c0408d350f4636fc357800500ea01dc9128e11020a37a46cf91ef1c610416002808100ea01dc02b88ef02091e8e002807500ee015c16e810d0f8238a46f487a3255d1f06002805711de11643e08d591bd600b434393248f83001402b88ef0106074c3d192af1bc635346cc9377005a373c47d8a3f01160a343d787b3296e20646c28327029e52a23d1c00500ae23bc3ff91eb011600b46a44105820a00b43d184af1bd6368444b8e3c8f4719d4258934f01161ebc8f5915f113e1a8c93c864f0f8236643d18da28f8322446f08e211c9606fc2b58e1506fa517a082cd591a8e35346b084b1112d0206081800500ae23bc6df80811c5237f46b98d57013a12e493b87af023a1f049388de91132041416e82e71e1638b2456c95b0b920ff420085cd0e061d8c3c148999ae637f46ab8dbf097249dc3d7811d24e237a40028e07153a35ca040c8990206001402b88ef115a12c433d80811a9e00b4045917d0f5e47ac8af889f0a1e265c02b807b1aca22446be867b1b7e19b400e86af231e35ec9904e078d5e1a548ab4dd99c421dcc7124d4f8cf612c46a1916f0f5e457c94e4081896202040168d4f1a86474c6a6408181060014040867b0962015c47781d501161ebc08e915f092615e46ec8e071ad537664778dd89c0f426490e4dd98cf612c46ebc50f22f93636328846e915b001402b88ef1bfe35646ba802d095e022c3d7811d1b1a368403d8deb0d0e22b26c6cdff1aea356400284af293a38e44778057005a022c3d7915f11224d1471e48998206001402b88ef08060ff4a508d8d01161ec487c8dd71132092c1874dd79c5237f440d88871bad226600280830512094c47780572942040c6c6808b0f5e457c44c8dd9269e356a6ecd2251b7d226600280830512094c03d88ef00ae52846df81031b1a022c3d7915f0f6243e400d8dff1bb235646ba8da126324e04a4e88911c32197471c8e3d113238ea6c6c4af097238a26adcd6924aa37725ddcbbb1bfa35b46ff8e030cee29d628a917c82070014041807f02060a22522c68123f209141768d6c92bf37ac6f7926d1bcd040e041800500fe0a341fe807908060c3c03e88ef028a381c08184b91b4252dc0dd8d8c820701e403e807f00ae29146ac8da11aea37ac4af8102948b01fc03e807903aa45ec7008a4514de29cc24b8a751ab6065c6b24d5ba2de14443d78d5b1bdd45ee00d8dbf0d5e19b400e86930c9201e403e807f00ae45ec6b58d651a8619f4016808b0f5e47ac08e889f23de1a8c6be8d7b8c9e1be46bd517b80fe45bc3d7811d24e2369a8b7d2771a91381e002807900fe01f46f18d6d1bfe353c6cd802d09724c9c93b8e030f5e04748f78e070ee6382a894d4b31bc53c260e981d91e11440e08f8142a1a31d0c1e04f0b8d2a4892784c2cf01cd3a268578139027a0012722c5c30dca1b8c334876c9c57075c0ec86410c8600a2708c6910ded37b62ba9494820700b493b809d02061eba6f2c89522b5376e20181d303b203a4076804b05a9357e0eb81d9042e01fc01446298cbe00fc8c3915a84830c0c08d419d85da1a0428891288207083c3e0811d048a09040818629033a1e4a6aac4b90cfa4d326a5d23f21dd34f61718a709a77048408d496580f2259269ac4af1bd934be006811e9a574b142374d298c9a1a8a693c077023d31ae2f384190ec12f862868dfc97bf41342214bbb9bfe12c46fe4ad7932e2a76288850f1c59297625c8653267d28de2f3876093bb202442049cd8a2235724ccc3fd0b921e124cbc5cf0b92170c2e690fd0a1a35ca4c0c4ad255525b60eb81d3240d25ae9aa89679a7a0c9a4b1c4af2661256e3b9818c926f0b9493391f892231a4c91244e389c620ca477c0051b563524092812f1ace01b469648e3807e197c470931891bb1134a56416580c64b4a061d47f1b6500162e785c3000a030c10b890d0a0236ac20181d703a610040ec8d49026609bc135826105a6237423080290086024c04b8383126e238c25981651b1228bc0b48a5a91c738646ec82af1c21237646e8e191bb238a42748039055e197c8ad84a711c342e423748dd8b9e17242e185cd0f7a23747ae918110a219ec17d93552575237670b8dd50cf61efe98493548f7b12b42598e168f6f385c2868e1c82cb1edc6aa40c38186) (q (ReplayFast.packedGroup 6 0x1edc457812101161ec43d790c1023a1bdc16e938311820c3c8c7895b01de098c26e80c1266a11bc6b486211bad030622f8dbf0cc21abc34488ad091603048be86831bb1256e22f805f1b7e00ac08288af02420a941688db30c52369247dc05f01161ec487c848b1b7e456c3148621018245f2460c30d1b4d22be0e981d901d21b7407348ad803a46623dbc6890d5e191432387b68f471abc3db4105800a36fc04087a3113201d403b86890d5e017c477808b0f5e457c08e86f705ba4e0c6cc88910209226634486af08060ff48a586890d5e455c00247a380be23bc04587af22be04746d580810f46226445686210cfe35749c082631ab522b62e785c90b8617348be850d0a1e43f2454c67f0d0e37ba44cc48b225238049c148979b8247e46d3484d9b7e074c0ec80e901ce137415282d11ba2197c3e0c46f2172456a378c4dd11f51a663309260805700ac6d542fb8f621ebc87c915f0922188433f915b1bb900ae040802b001a001402482fa8ad31434a5142fb84da36040e08dae80571a6417d800d000a004c00a8dbf010219842b4800d000a01346f38de9095600ac6f788a90cfe35ac0948a748d330bec0068005002600546df80810cc21a6437885698d5e1a2432485690d5e004c00a87b78b8622b2378c23b0056003445486f11ae6484c6bc46f180ba04a404587af023a457c8fc929f1c591a660068005009a19e625a84af1c2d15a636f80e30dc10bee17d80808753197c98b432982de05ac51942fb801a487a040c081097236ea12dc215009600a2040c0811b75040e094808a8103040c04083a90ad20034026804900961bc43db8dab0f8235dc44b8651113249b493c8ddd1b1e19e40e08e491c260eac12d82dd0d322134428881905f60ca4112843d21e91a669368f710d32391a44cc00d113a227c86090f923d611c4045805b1132523c6bf4899913225a244bc1d51baa36243298e1d0cee1a8c44e90f9228a06ec4c847c1801a01343db804b009211846df88971baa36246b8865300b2022c3d891eb21f2227c11286a306d219e433b8e1f1c421f0470e4897801a1edc025804908c2020c6df81d3115e452426e814901da0a9446087b123d643e444f888724da49e46c186791ee2225a460c08b00b2359a457c1d510a243043dc889d011649e402c805b0cf235946be83b523c522660b78224912f37746f08ddf0f831abc37c8669231d1ede0ea8121026a04ac8d08d6c8de315a400686f1024204d409590ec8de315a400683a902061bc4045805d00b6523c6cc46f1810215a40258049009a004c1d4810323d6227c37887b700ba35523dbd1eb113e1ec486084611b7e379c4af8d850d5e1a4c7b892791be219e43348df30df21922378cdd51b9e194433e86a28ad30ea40818461010236fc0eb81d91abe15a426e84fb0de21f0444c808b0f621ebc860811d0f6e45246ea8de7042a22bc0148079112d22660eb81d900ae017401482151b9d1f0604083a90ad21bc408184611abe22643e046f19b7e074c0ec8121026a039c37890b90f6d22666df84fb09ba1ec48f590c1113e45249b88de68ad3040c2308d5f075202040e981d901de469415281210ad2221c3fa91eb0f83022c02e8da68ad346940908dbf03b2074c07782d108c2357c6e88dcf00ba19f404587af23d6047444f88af255e49e42b443a98206118404080831b7e00ac0198031005e357c1d484bb246915a644b82dd12c90ea66ea8d890cda0b4411c837b0519040e0408dbf02061abc1d48569005600cc018802f0f821f0e27d8db28f83074c0ec80ef05a237546c1866b0ada12222b4c7c1026a15a43d8808b00be36da2b4c1351b7e173c0e985c90b8617340ec90c121f21f0c6d9914909ba03bc15282d1110e15a495d47c3826a36fc2e781d30b92170c2e681d90cd613ec24480ef0ad60a9416888872576377c02f867b0c9e4d9c04547c19b7e1abc006804d0092012c44c87c109ba035c3e190c11b1a385c6ea88ab826a4d3a44cc04b0092003415280d50f8643e44438da48f871f0c0eb81d50f62215404581291b6e19ec2498579215e06c46b181bb1ac91f0e0ec81d500be017402c8de91ae60c3408a47c18096012402681d303aa03b409087c10f62022c02f805d00b6362c6f48d9f0382261470747c19b7e43e43e08d891baa194c11286e306d219a470f47c1a18236fc2b48d8b1ee238bc33486e28ad3017c04591eb113e1f0a1d4cdbf03a607646fe805f075215a404587b1218243e437887b701de0134024948d1bf6361c2388f710aa238148fb8e448f6f137427d91491bf51bc66df82a505a2221c6e8456983a607643e043a980be36fc0e981d902420ea4015803301d213ec6fd43a9824236fc0e981d9075203a407384dd09f60a941688dfb2292374442882fb110d0ea60268dfb0cf615a493c41038102020c6df8103024204d46fe8e0300be0ea470181d303b203a427d8be1099e33aa1d4d48d23d9040e04081d703a6075437882170f6e040c4558e2d0cee22649368651113a227c86091eb08e2022c2a8805700b6367c0d783a91c1e07049088d8a913336fc0eb81d91c2e117c02680291132015c9a648ab9b7e074c0ec805f0cf645f404587b123d643e444f850d11821f0c70e88ab09f6221c47dc2a501dd1f0e33d87c2918319ec0268e1d0f8719449904103842e) (ReplayFast.packedGroup 6 0x1e8e02892ee8de3132c9344699807e197c238467980de441212dc1d703b2096a1b4c3690449188603591ec8a630034877451584e20e1a25ed2830489122e03a811e88db00ac6df80491e110d9e32f862085f7197c01f80c0805711b4015807309860d9c6a5408181ba1b7a015c02b1a5a020417d8dbf06ce122c00292350f7a36dc25e850f1d12359a25ec1d703b2273c4e9802889170d9c04082fb1b7e100c1fe840103aa01c4036830f091614546f48d7324e20b8c09687fd097a20643de83270cd647c48ac9235054a206c2b6823904ee0e1a28ac06d1ace0bec040848b07fa01c4201806d061e0754256812d097b02345268a6e89170ff4038840300da0c3c0ea8dfd1ada12b42878c31171e023407b8a9e810302046dd42fb8102075c0ec84a508da13241b382fb1bfe38a424584bd1bd6085c0148e891aea04b4287809911e512f624591d31d1235d2245c07100da37ac8e98d7486cf0034020800485f70bec04c8dbf03a607641b382d101cd0bee17d83678122001217dc4a51b7e100c0e985c907fa17340ec809901ce03a415284dd0daa14c4245805700e201b403782fb061e38442cb83670ca6188470b8de723a635c2245c1d303b203a426e80e7054a075c91f8515005212f43288621120242bc24544bd920242bc25e4515a15e1452310c03f0f8114c66e88dfb007e213228ac21707fa0754a37948515ae261c47889431c0203dc6b640c19ee20da49884081805602042668d2c810336fc330925d1b7e19848a78dbf0cc200ac20183fd06220304040846d00da380428a8531011a23bc2018a5904f60b4a298c8ef07fa0a94046828311b91456040800d08da074c0ec8515054a023407345159b7e0204006802b0cc2030402b846d246a01b404682fb8a2a36fc0e981d901ce0b4417d45158b9e17242e185cd1bde3874716931f21f90bee700840307fa0c4417d848b097a04143f6811d23f204b46b544bd825a35c2245c12d1ad111b60158d2c820b00fc32f915a810300ac6df86610182001491a810500820202082cdbf0cc20412060c40307fa0c446998dfd1bc622a406080050082041691f86a8818337f40358e0303aa01b40378d6d148a366c28a82ed0ffe2d5c42c81970929020669c8d3f1a6e34c42539212805736fc015808101821a3c34c40c19b7e020401584a5293600ac060848b1b560414172846c891712bc6f4446d9b7e00ac060840307fa0c442528081010619e491a9219000a23bc17d814500ea12bc4e442fb83aa046c56b8a72820b12bc71640c1805612946df80810d1a4a92015c02b018236da015c1051b5600ac0408dbf08c2357c91b846d05f642bc09084bd1b6611846af81d903ae00a410a848b03a600cc04587b10f66430440c948312ca188416e846f09ba03bc15283268917122c6f344bd80ba016ca5e42fb88c200ac6af82fb00ba01646b542fb87fa11840158d5f08060c3c6d581d903ae11b401482151c5604140408dbf246e1a3437b82fa8917074c0ec8dcf09161bc4314446d820a02046df923708c200ac6af8dab0806074c1fe81d900ae01f403c8135061e12f470082fb05a209e407784dd0f4600cc04587b10f5e430408e846d08de14c42a8862123ee09146fa47a39b3a06fc7064531806611bc310865b048a37c225ec68d24490bee09a82fb03a607646ee8e1d006218a404582a50f6203bc860933685f7074c0ec82fb054a03bc26e848b23f21ff43ff883723d614c40458511006635c2245cdcf1bce00c46cb933485f724dc6e786291bcd04166d5802b1b7e0204330808308060ff400288ef003a041417d8d5f00f24c8c245830f028a464492b8e01297229cc4e68d4285f736ac060800511de041402b801b003a36fc04086610106355c016808b0f5e047425e80771bd247e471686af0d120bea25ec8ef08060ff46b98145113238b456b831525d9122e0158dab000a23bc0828057003a36fc04086610106100c1fe8d5f00fa01e4991830f028a52bc04587b104f2122c6a381bf1aa5122e20083fd076e07542458de71b3235ac22b84e9013a23ac52793631519122e25e81bf1b3a122c6b244bd9c1a35bc245c4e91a7904168ae84dd0102122c914800500ae23bc0608dab010236fc6ab949b005a022c3d787b3023a20dc082448ba2ba1374002805711de03046d580811b7e12f46ab802d01161ebc3d9811d106e041444c807700ea37a46cf8e330ee64884718410580ae38b48fc85311bd201dc56b40c181020304016802f020a52bc90c8d44820b36fc04080c1006200cc0828dd5098e48d217dc6df0f461922082cdbf0056030401981d303b20b443e180ee81830304082805f091636ac01580810f6e098c44b813501161ebc8af8d5b15ae017c04587b1218236fc0e981d922fa0bec33f82a501de137427d93351c39225e0ea80772342048444b917d0cfe370244bc50d1b811ede02f840307fa075418887b70236048404587af023a225a3dbc8a9091604d456b917c818304146d58dbf01021984357868901821b7c37084dd09f60a9416887b71b7e13ec34486af0dee0b744578135049623ea457cdbf09f604d402f808b0c521ebc6f3811d27051ede02f8dd5026a022c3d887af21820474237862122fa143c37b8d6905ba0c349c18dce818302043448dbf0d5e041402f802b0cc2100c0e983fd03b2))) (q (ReplayFast.packedGroup 6 0x500a93ac29d08090e560e7904b101a0e544184e1d881a3874222526781ca4b2a932cacd01ee2baa930c83d08892e9e319872697232e445d3848d1765496e5a68d6f15992fe65fc8d6f165d492e08d8ef6a493265c91dc341106148e621381fca46f075c1a590689d7b179c20c91fb03c5044e0898ebca43f1e4490d52178e860eea908c70d272d481e1438071051d480607c8cd29b0b03dc2138d84a3f7428482c51ef90121f6a8f6c11b1df1476608d8dfd1df1473e575881b1879471e82880a11be9469620f9109052650cc41d5199826207228c8d051014e37d28c5c727070d461e08c92c6a30320343ea517d82ea05ec014516f804e06c2656cb7f195a18248b7517b8e4e0e2a8b7cb7f1c4207f28aec609226d45661ff8310a2af1c143a7514fa106111227fc5f109fd452e8268444a28b10841eb8bdf11e135ee5a68d7b17f144a682681fca247107c2108b5ca1fb51a489550f599760f347db50ed89ae37d2778c8b300ee3bc286cc83b2173412c89a8d16a15f0c8462b50878c5a4922837c19b038d4196024925a9ee330846ee86eb1812315c1498d1701f60bcc40888411c8a25b27b1c405053a1bda785c07524753c261ff840319353bce1ff83849d7b04440144e89a25641ec0da4cb7996e065c5bf4e4b9c6239263c88d9692e70d34381497192e225cc3244e47838e1f463e888429c8b0f2c65d4e3d944a28843244e3b869600a271cd069212e0d343244e338bc6177c6804e319baa323a1cac2ef072a07da717c705071136663a08d989c5b17e444081ef041207c4715c175005138a626a84d70545389621c87410e7a326e84b8c9b0809388665680f916fd387e210841d16fd2efe1908323177d308620f8c209c3b20f482788969af710846bd4e1ba106111a1f7c32307dd386675e8ec9024e3bda610c41d1841385e0988ec886df10141b782d29c2b10e486c4e13869a101259acb3510363402707c6310c5a1d12706cd6b0711382e08d8e079bfa3c1a702c8a70fe1380e895932920a138062029097053a19226ffc11b1dee37f66fe8c4701f22d726fec0f701f62e9a6fdcbdf226d37d6895905100ea04626f9d04d087d37c602684889bdf007c0da4dd59baa33826f5c895044937a6708921a9bc701b49634dd5878610346ea86bd1bd23774223883d209e1d842f385df1bc537a635e840d0786379c223883d209e1d842f185e71a161f7459f4de7881a0f0c18d832118ae0f6c21c8cbb1bd210740578443107a1f5c827884d0ec2178c6f34de9853200ac83782d29bcf342c0728b3e9bab1e446ea44ff88ea13fa6eac3c31baa3774223883d209e1f5c2068c091ade4edc6f1cb3f1a6a34726f0c0a70545377e07c860903f937761918c089bab0f0c6b18447107620f482587d7209e37541ed8229054a10342528c571976107c6bf93b7176e347490d80f10d22377468584751f8a0d9c7c24ddda76e34742f1881b0ebe2cfc382817f07120d342cd87449bb308cc16d4dd588720a641958e0b1ba30b546e7c36f0809358e18d832118ae08a46b14da38c2a10ec3c34da182fe07ca6cfc37b05b5367637a86489b370c848844d998e7a19224e4c5f51391365e1eb8fb69b1f0a749974d8b883a42126c4c8450885361e1d6912a9b0b181c0fe4d8381ca0b5a6c0c0f320a135fe07b819503ed35f6379932e9af703e40fe43ef881a221445e88d107de21142224d79886610126bbc19f0c0e07ea6bac5cb09fd35ce0bf80e503e535c6118828e9adf179ca274d6d8dd60bc26b5c3ff05b135a61a48ef29acb08a41474d6385320b52694c04926f91886256862081831974060419d80c606724c0c12d130116b633e8d2889bf16b426f4d61881a51da6afc5d50ab5357625691ec9ab719ec9904d59896646026abc4b323f525a633789689aab10b447543698cba0da26a9c66526bd353e19094a49a9b0434a254d4b8c0e51f26a3c4112785351601b92889a8700fc9864d3f82b24afa69ec04d240115060319216868f11742a041d184260d1a04fc1d1013d1e6e109879a94df0cac5374a45882a2912426c419109934e601f93349a6f01ac9c14d358bea4eca699c051247134c603e93429a5b11848ec489180d222425f0c42d22712eee20690649103074c440420983aa08223e0c66d0f811ef61bc87bc8f4719bc3d14b8f88c2357a56bc5fb0ed92a7e26592d8953b01fc8434a7580a6473a537c4390dea09348544a4d83e641542814a458bca51e2519c5e524fa51e24e9c5e50886420ca3c49cf8bb6104430c886128d9273687d923505a527260f790c90142436a127c24f00da0a224cbc4190bce1f5c82781e327a241624c8c5df02d610640f149858492471a0dbc60d036d25b62048323087d25a624085f928a925962f0944e9037179440d495f869622a24adc79101e1234e2ff88d292870f5c2234937884a0f3c0ca81f70fce1f94408882d20b923ee89181fa91e70fec19c82d491e3181c0cb81fa91d70cec22948dd81e607f2460c4311ec522be1ff822905a922a6188831501424f3a44cd3b90709225e20693b6909b179c0f2456580a21594a0048378dba448240dc0b703c91f0e61a8cc106422a821c7c3f5083a10fc1c782ee8f83012c168823889ef13c427b85d0873f19a4a49439d873e0fb41ce47bd82aa4d623dbc05d255d1ece86090f9250d) (q (ReplayFast.packedGroup 6 0x48e0e38753072e048c76d4d7f82a2188c4df93d7069235fc8578e4528963e5a6bfc9bf27ae0fe4311815128964d626b1c0cd059e481c01449bf8c46054462681510452358ca4087630da6188c0e9906d0e421c6c9e190f5138226fc53786489ac705443118c4d2806358c6bf4f1ba7be3e9a6b1c1510c4617ec0e98435212e358c83c83d70c2a4762701c61520f135fea0181511c8a42bc31181d3288e42cc7cb8379058a10ec8ec4d6386921f2421a927499671a24a5a4c4d86fe511a311c1510c464234366d3171a15188e59f81510d9a188c35e832b005641b43b186dd0e464f0c6708e451f6e0dcc834841b28a91b3659f81510c461b749e18ce1215e5232311c1210452520431186cd07860f6c6108d63088e20ec8258c4d15d6526c5824c4d8452054439194810d9a0f6c3118c210786358c223883b209620f43eb840b1c060484a198c4d196635fca418bac9c070fec21d82d9015e07942f08c4d196635fc5d646cd8c4605441149481291620dc090875906ae358c8328e4518424c8c78d8f751f5e20ec5758b050d9a412c3558d7f1f622b343bd87791c0541963918229069210d41c19065272e1f24012801303093c6e0a882292902522c0908623292a4afa311c2292902522c26e81510e464f0c3ac82a506ae51dca4e837f1e4e3c6c32c82210fe2229c311549d82a24f0c4df89c104525204a458723293a0f3c64b8349086a0e0c3e49065853a49d416c81d720c91f2621a83490e42518c6cc87c8a93b05441149481291620dc09087230eb20d5c7ba8faf0d9a168435586111f621dec70191d8a93735fc56694958876520aa2ac40b28aa523e8418442a917500c0a887231ac6522aa46c1510e4651543eb883d1285522e62b8b3f083e0f5c205927d28a9521e39b94858a7623ee30388faa9071854701548185320cac16a547fa88e0dfca255477a8ee2c429bec42526f950ce2f09432a8ab102ca2a85e1166951e6a3c8b10a8fb17eca23837f0ee151e61bf87231e3a51de0b58cd6a8ab102ca198b34a89717ec85982cf0ee151162f0840b286705ac0f1541180da01c41875403a78633829e8c3ff06ee0b529e7d21b01e2185434892fea787054419b83df089a0f7c19b83f907f64f6c22a53c19ba20b542e1837d0ee14ee60b59074a76708cc9a15397802a009c0c25383885a11429c0c7210db21daa9bec7d520964df2704c419103505460a88e09085e3382833c41920cd4df66ef8cd2a13f106484f537786920eda719c089039138267198e089bc701bc6f14e2f883238ba948c4190bce4a42164c2c908094dc6895807520a138ce1ef8e32a6cf05ec06f81eaa6cb3e1c77b82ed1f411d6e8b8875aa6c701bc0d7535f87fe0b4a719c1511c664d662268ce09ae717d46b9534d8832419c994c7df28214c662a785d0a3670dd4202514d869610127f6c8290fa93cce91291b29c9308cc0bd83829c670cdc704c15119c1379e2a794709a0301bc0da4a4d846a22624e6c0110369054621e81511a491fce0af83888f9309441dc475d87ae3e5a10fc439263105460a882991c920d5c725821f078608a419582d5269a273435e8de71c65087e09083571c96054414c8e4904520cac16a907f01ca037c9e0914c82a339241ab8e4b045205441a483db27ae0e0c0bf90af081a087c46888451285087e382875f0eba174c2f185df0d7a34040728a4c82a3391461090af081a10fc41e822906ae392c3ab8e4903b60a9499487911c123fb42d385510bea35cc0bf8da11e66037c01d821f0fe61f240b981510f760a4471991f305a94ca61ab8e4b265209f49ac87911d054d660448cf4a69b499c072837b05a54d1621b90689c670b5435e840d088e20f48278e330eba17d40bf87050aee150c2d24e3385a60b5407286bd1c661d829a1c0df05a50eee0d583baa67f06541cd4da18bea3682949c5e309d61d82724ce49063642bc6b18d25167e0a6483f86bd081a4a4a99bc41d0796110a717d06720b2057c717533583520812724ce4926631e447d34e4986563922994ce450f223eda778c61508763bc2992c34b02a60e0a991c447088a102c1e58b04a0bb0ffc1c44e498f22382c3c88fa704523e1415283571c920f0c132827f07b609f42238f951fb23084741883b0ca619f402e880d105208843f6811d048a091c21d861501e2486c89590510dd61cc40c780f320b94c86206875ea63f1d0c3c34e0b8242382a367c83b088d1b2e205840915b9188e36786230d950f9e1f3843e9ad735ac1c153198dea1bcc71c53178a3a345a986c447088a0f342048bd293bb2774a214395a09603dc1ca85b503f9453e8a7881aa613488c40d52ffa0f20632977c72307114bb61178382a5b31b4c36c8648a5a730244b28d1c9c0b0cfc7cb4123815e048c169829105dd1b3615284dd0dba3ebc32c82211c0a1b3295fcc21215e102c222883d0fae20ec84686dd0e464b4c14883ff0706057c0f185af0bc2313465992bf17594b4e16c80af03ca178468e52bf81ee0e5295dc43f12da102c56e51d982424762957c4211bbd2fe62068421088a20ec41e904b0fae377c5fc495f87f20ffc4af4d7b969a43746bd52ab8b7e172c28352a58fae0c8c930529f843a0e2a94ec21b1c754a4e2f380af25231d84944d0a110994a1e0c783baa13f413c3eb85e7109a427c3b052838b7a) (ReplayFast.packedGroup 6 0x47346ce8649049a0c6266bc12326fa377458d872319ae387ca09932299af4df45c58b1119ae325a9bec3df2939335e0918bdb16361c8c66b937d12c9528e20482ba8a2b14541c44d9d8de636724e6d25b139a03aaa50c409057d526e8d0807900da133aa3cc00d03094fb61c3804f07094cc683c8112a57f0c5418880772341496e00b800d01d5490e011801501cd392e7d093ed01cd2e4639185f30ee12c6e11f8b1b02463d845c88ddd12b60c0c9984b9187be2e42592c12101da2c9495f4dd58be2141c2e58576972334941ab8b911baa392c722d4791a2d37565c88ce097f30f3c7224b91847e2c6c21b81d5089a2e441a492431ec12e4611f8b1b086e11340ea86151ec2082489582f7060610146d1834b24612c6e6928b1b07b6375411f8b1b08620d241ab8249130a0ee43a184a30f223f445fc8b8b1c962e425fcc12317f238c669a85a097f337745fc8ce09bd7129469c4dd5847e2c6c5f2c33127112c6e65d94a32942375458d8d350b4d2d363db8653006237aa58dd4a129460f0c09183571c622d3458d8b8b24b6387c841896c9637526c212896d107a20fc3eb87cf1ade2c6c0ca8e32969b2f6c5a68be5081a387c0ca94a588861f440e454a387be528665d949d0f220f3c7db549b9622325c091949b17b5527611f843906621132722ce45192d526e9be8d6ea92b1b14685548d8b5615faa45c41d087d520e3338663071537766ee8ce09767066c0ca8bb2a8ff18fc31b8744a8f3148467a54038ee6500aa3bc219042e0c42a37c6110f0d515608b946ea8070c1c1dc53b38c6e1b829a4c1a7034200a2976c4251bbd4a7e024804b07153e861ff829f01ce308602492ec847f08fc1ed8123047e4a7c0909349067e4ecc7648c21026239ca610c12328064ecc859823f253e04849a4833f1d922c942fb826b04ee0a0c7c38f731f3a194c610876d1f461d1c7d28773251a3e843108f9a984304849a48123067e08fc94f9403276642cc1e1872328f2308495d9413907a1f5c969d2d3167d197601885f709ba1dc47d184fb0cba3e6425a88e191c20892a01c123047e4a7c090934927870cfc99851018be244029d9c12302424d2419f8123047e4a7c0908cbd0c2a10ec8e353a1801a04629a4c3df047d2fbe30a8df4964b2c9456e80b717dd31366268ad6a5f7029c9a452bf9d92112c76b529f87be20724eec9dd23dd48ee2fd81d328924f3c35780f0977f17dc89086d1279d2c9605a8b24872b378c04d423f824208fc1ca8bbf0c2a10ec8e390b2a42f1cdc9d052078a8615dc2cd92349bff152c2e84bbf824604845df881d067e37fa8f7c40908892efe1ca878b177d38ae39191be872b2efc1ca87909adb08ec6b64395872a3492702c7e5117b1f3c0e34395847e074c2179097177e10f40918c57137e358c14988bd072a18547029371219635460e985f9110207c471543959ac6048c62b89bf0526105c11f8d35085e1d5c5db8dfd1a3a354421381cf20960e544188d8503ee32ec1a08d21031e485a715ce2b03dd3dc6382815f20e938160e990790bf2279a6bcce290a09354646293b6977f4ebc091881d177e048419f8cbd01e2486c21d823f03a6384435b840506923dc265ec1211bfd302e1c18671070d2efe9d78ce0968310cc1dc4b35869235e240ecbbf181630b2405c417276d200e143828f00e2438a311ce2908090b1e97d8404847f048c090862315ba2bac18f82c7285608fa3aec0430309188e11f875d024604840e68b351682302c19f8cbd082a02d414988030c460d046a887710d7a0afc40588090892513c2d792bf083e20726a8c293016a105460581cd0242174c2fb87a901da354495f4cbd966a481a605c321063e2f6a5a0cb35024604847028c2c966b08fc3c5812318ae08fc3ae91430ed61db435e85f71812105405a831f05262cd48f782be858f2d04588423f967e07343ae812318ae26fc11f8c0b058e1054149862310060d041a4929f197908fe0918c57137e1d746b180b5052648ec1a48622847b08fc11e9412a6b301d40d7529f88460f3c6d88830900710543ea880303be4a7c15c4623882a0e141c3821d02be188a91dc293016a105409189bf039a1d5c6b787d50fb6202415c821d19760e14211923aa69b1a3c87146238c46077a94fc15f253d4c5e309820aa57f0d041a488310846325a702cbbf16830f5c702475d9682048c090833f0eba3382903c12102460cfc5ed875da15e1d728fdd063088946ee8dd800d23994766831905887770d241dd506589ce34e276dc42d20a12f960448be49c7305ac9a64d7f8c2606ac1054b41a8562d0259ac41512ca2cd25a0c7051ac62d046924d63824630225a0c95f167d26fe18f8c0892bf47ec6b74623a3de0ae2163cc0b016a2d020a8cb4d016a2b32091c1510c46074c09182c7087241a41b89446858f048c0a886230bf626fc3b886d30db24f5c512834b07f2086c14c832b276608a416981d31ac6257c3448e388247054431185fb137e1dc436986d903a608a46bf83c307b6500c8578c21088e20ec41f880d0f9e1e9483286151de210ec83c90971db60e24202815f02f605d416382cb233e378c144869f024543d60c781c68247315c65d8123039541960a88623280642bc6bf812128fe37fa76dc61504520d341a583710c9207cc65980df019a0b3c1448de30051))))) (q (q (q (ReplayFast.packedGroup 6 0x42d61e983c9192d42768f1872aa07f0d441dc4fa38656092421890a88a9b15343814fa186860f14a3a4ec78532093418686490daa4cba725c645004e0d52710c01f002203a26d6c01f01d136a638a85df02de4f8a6cbc4292819361e1908d7f8816453a6b1c3d1291e351a623c215042e0a1a609d0af19c105460b88150979708ac07182da977f010407442b9857230225b8c3f51f4d0ae615c8b3e88db11b465d4b25832e071a15cc2b9000e2c946478ddd016a10541e98447107a1f5c5e54b25857233824dfc3c5197525b69008b8a87ef03e46a543f581e20c0c7b042b987ea1e2c1fb82b8903b425c5df43f78856506a1b1c15103bd0ae660483f7000e0d8c15c8c2d16ba304c2108c471bbe412c40e42b986c60fdc15c481d90760f4c4b642b9903a048419f82b924ca492a1acc435263d0ae640e81211b5a36a41498007016a3b248dd8ef701ee2dc45c591231ac620f44b6835905711c46214870987ba113a1b1c70906c62cfa384c9bf18ad0d8e0038c8f06c6315a315c7090e2218aa407c71306d90d8e1fb83f50f160d8c2138bb686c737f41498363101e1f8c3758bb7224a17f40fe43f787ee3022407c29306c6203a1fbcb25103a001c090833f087618541fb8af715d62c44149841f07a625b47cb883b1ec2203407982f30dd6368c6bdcd8707c10fde00383f7191d35de1e68c6087ef02d45928121067e20747b08ec902d20fda1b1c0b50fae358c2d7944e857302d420a81cd289e077c2d782b886b710cc6bf42b986c60d6c97b82b886b3103c1ac4b259812315c1fa878b03aa10b484b8bbf1aee0c7c5924d77885a50a41fa4d63882a07343eb88050f76077c1aec35d0571335e12488c1062632b61ff9402989b07e40c79441130a1dcc8ac4be5884a20a4825839903ee08ec079830e917b22f43ec4bcb82d2077a597d09d107a2b761e9844290130c0c19f47db86124bea1fac3f51a490fde56e8f1c86b31f543ed883110120d621facb3f07ee35bc3ef88d121122cba1acc3f506b20ae256ec04923990fde0038add169a2f2a153c2a707ed2f6e1a78404969b179c9c94b2f800e323a470c66705b51b2e365886a8f93179c6a346cba8e610fa363c4110bc205c40f146ab907a197620e844288db2edc9768d16863310946bb42f58c5a1ca215ec4430e0a476214ac7d703c508fe3ec882506d508360cf860707364fc40fd41c388560cb42274151a16a0db2091c5e727c5001e00383db02462c6c0a885fb047e001c218834903a6101414f9185212e26141248be50772083414a83850462070a14ac431069209241dc829513090836a23817528d617ec56b9499041a365c4e0420d831a00a4345806f0515054600383db047e001c21883491636261412483b9041a054414a8387070a08c41178275228217cc0e18daf1b861d346dd41c38eea070a14ac3490e361c843b187650eea1d0c3a08773038607542e681d70b9e06c481f88ac838741e47124151847e001c5f2812102460d242188151052a36bc0e18d48852b2c6c36685f70eda4484368820d047e001c1a489850862425c20282f70f923d8489d801d22dd0836091823f000e2f946ee8431069204840a88f971d92070e1eb81c282a330847254007963608fc00381d5086e425c0a885fb288e51ac0ba861526623d820a8c23f05ba048c1ab815126fa37745fc820d1ac602d459f4151847e001c21b8b1b03aa425c091812101da490c2fb937d17f218547b08209225647346ee8011009601240da8151057a1dc41c486d70da20d343248d9d05290af621b81d5212e1c6c39083731b3a326c14ac73f1b4505467b091cd0096010421b81d5212e03b45df92431f2e054417b82fd06061d8c997828b1b461a2ca314151886e07547d0929f080a039c8e6834b002e41448da8202800f048c58d800721660d5c11f82dd26fa2fe46ee820d02a2070c21092bb1076412c6ef8295024635ea14ac0b5165d08367658ec904e2099413f827d1d8a3b1c7688b4d1c99070e5ed80b51621001e9be8b1b047e048c057800703a617eca238ddd0872070c1bf83710ee2101435e82912826387c986883b107a412c40294a11af5070e10684dd038608fc58d937d000e2fe421c81231bba511c69a85fb03a602bc1ab8f97052a1dc47d986bd09f6169ca098fa9094a387c986865b107620f482588051af60af401f88e0852b13743ac82dd06f252643b182f5080a3dd47d78f8905ee0be432c8ef91f62018c3558681048a1fec45286c6841b08fc58d937d000e2fe421c946b288e074c091812101d646e414f840506e23be4710812326fa2fe40038b1b288e05d4090925b035e08fc21c81d328d603ac14f840506e23d2c0ca8bb683872c6c9be800717f231347db4191825639ca060cb8b032a325a003c0af26fa2c6c11f8123024203b492185f717f2377466b87710d7a1b5c36884fb08720c64003827104fe504c3658e1f264620ec41e904b0fae201406090971af64b4c15f82911c2610146ce8371286a481ca4d85a4818310042368388800f4df40578121024603b458d85f719ae1dc427d86bd1bba2fe426e83571f463e6422b94130d96387c991883b107a20fc82588050f9e32b46bd8e45057a0afc252820d0cba00fc69c80c1000e0a540e1884903221e4aa09d37d19c10c6621c92431f4236bc94f8e13212e) (q (ReplayFast.packedGroup 6 0x44da71dc1d31c17425c71d84049bdf01cc0a442e785ce0b8c7c84ddda0c6111a6bbc6390c5a1c9a69dc3c322ad32de20691fb2641304e44b840d2109302e0e9863f1bc2384a5d9cbdf03f92d46213895c9637107c88491ef16a128de2ec85d70baa34124e0c603084251424dfc3870df2267e605918a92e310242068a6691d7005c6f748678bea4e3a40ec019001a062a162c427039e0b12403ca45210647ba384c43b10391bf621788ea8d9b109c478446da91a211a1d1cad7245a51221ccc5f322661db2174c4190fae413c4268a37015e42d20a8c71302a10b1e0cb8e0511e1048e3878122858b412c414883103ee0ba41cc40c1800e0b1c3668c13087203040e98ddd053210141a082c507460c6c6478ce108da345c4df84070fc6208c900851d1a151b36163831b21ad0e8e21a82c706361c246ee86cd01810b1e1638fa685f32ecc65b42c7800e03044338ad7289219a40e982c70746201c21c87810d5e0be437a84050dfa38f2403ce0b01810e8e16380c110ce2b5ca2486690d7a1c1409086f927be0cfc58d83c30872074c1f0944721661d041d1815f015e461464d89711382201c4cf4b1ba6620b1e060886715ae512421782c708a125b61e781c8858f0cc419b81d307ba511c85987bd058d219e58d8867058a34ec16e843906560cc43c082ff06064d0c1e1827104fe09f4722896d23aa0b146bb896c9c8b391478b8f0f1e1a3c4c72e84a50e8e194c3db8f150ff61ba4860856b0aa2489c788486796364d6469d833107c20cac13e827f04e209941c683ad1eb63e547418f851fb2219c8ef80310ca613743fd90c121f208948e48fe90e1e34928e4c6e9239215442398fc4a6b32c6c9a1cd3b06624f3a394c6710e514cc600393cea63f1be4394862d21ed381e2fa90c89a7734ec1628e06a6130f741ef8354a5cf4aec99886489a770b1469d4115822a4d62162c43b0c2a44ac7b080c107ea0b1497380f12436074c9a18c131bba1bcc18487dd212e1014984815926ce22bc98f86330dbd4d0e1628fa6a47719841434f3384564d0a1fac43b03a6425c91d42c5a726486c078869108761854060812107ea0cac7b09371058a2fe47998ba787c23eda162c615087644ac7b081d3212e48ec90d873d075a0ec420282c5014e43242fa93cf1c924f5c5d39348a79f4b4c7db43f5a72604841fa53a1875a0f82984c3b126111b2e20e86caa72703049c183df24364e0c21d861522560eb47b080f103a64c2420283370fb53cce1148f32a6fb003c9d0533f801e003408b4115803e006408a5331915a008c08a53238436009400d81b107814c7e0898e1087eb0fd419f481d83aa2072986c61128794c260ac92faa5a74b4c67052fb8e020d52106c42504194bde831916a918f0a4c46350fd8c2643f25f2c19517c9438603d90e0a5b305ac79752d387a6323a932c40706d9492e41d91eea403039493382d302be08741b546cd8fba1b32705c1211c15473e167833e937f26fc647514f881a1d8216fc2df0731448e2e390eca13b05bc83a4ec78526103c3dd4e1586860f1c99f48038c5a19b44014e0ba7be0cfa6fec7e310460db265ec00f003e062257bd44728d606221afd44915ae074c21693832166511c22983dd0f7a0cc419b82c6857720143dd835f0575219e3728fe106c73494a4a8c0885730f4470d8d46818332f48a782b91c16219c1b180c1000e2bdc6fe4363800e3e8c3b9879106c62bdc64783d31aef2edc68b842117be377a1b1c12108720cac7d18e4b0532092458889c1171642741b183c31d8e0ee21b1ccd3000e319c0b4800718ce10440ef87d52096377c28e83ed06c63322433ce0b197a0ae421c8299229e001c0ea9097224635dc003912308720a640ea81210f22219c70a512388720a640ea8fa30f22219e20286cd144a219a763c8670d9938560ea829908721014537832b1b463854854870102223b1c1aa801101d24b648494867a11a219c37e8d9ca15f1974a39839c9c170ae47058d25106e1b3257bc40708162bda777d3091bbd392e010801b28a9382e0038c8f169a2cfa6fece1f000e323c5db8d171976377c1e2904d0cb935de7258404965f104459746cb878a1b2a65ecb3f1c1637f46bb90af197937f60038c8f1c1642bc9004d7b85a61abc33686de82a310440a84d779af62cfa060c007018105460a886c68183319c6bb83e1018135ee0038c8f229e492c18d84111af633848918445082220ec41e904b0fae206c8e78b9d01ee07f42d48d469af70f5418d8d7b24963bbc223883d0fae1b1c68e82b91af6492c6fe816924c94aee010801b02293bbe8a781210572001c6168b8b01ee05a4932818702363bba932d08d0242046c2b78eeea4972cfc003924b191d496e39b874ea497382c18d9200a4871b4c36c8d98a2df10ec0ea909722dd480630a843b07aa44ac0c781691c8f391c22351bb82d2071a8d6c01f00320462705d14f19c135ee6bd914f0f22382a6bdc007191e453c3c886150876453c003921b07aa35ec7db4ec790ce3b1a8a7c42f0572453c3c591aca36b0f1c1cd516f8ede1b4c9e7514fa29e2cfa8acc5f10ba213cc2bb514f9a4a001c5a68c8ea16b1af416d423f882205a411f8d4686c7104436e908d05ae1c140578362a13b02bc05b90930dba3322060cb11018205a47a5909d1e3d35de85a8d7718cd) (ReplayFast.packedGroup 6 0x493e19e924eaa931e2c8a15547a0c6390aaa2c3df08a9550e3719448a5f30f6497c55418dee368a918c027003a0eb491854378c2a1742806c5f9286d3a4e74984b1096e4032a9fc45f08ca1c8ca9ec5f30aed54ee3869080aa730d0c1e48737041942de231845f0dba037485b5537887637d2840c40d2101420e0e985fb20f1284684181e292570d241ec8386924f103499b43b786920f6421483b6923b009c00a8185123a3cbc0b58a0a8aab1554505491daa6e249c2fb85ed1256247428d8920924f117c7e28027002a06145089539124d28460138015030a278c50895398aaa3cbaa9bcdcd20f154d6480852313fd54be2f6846308ca54ba49ac1d3126954ce1969092aa5f0754a97535b885a4d6a8bbc42b22ed54c61588104aa5f183c2e8552d8b7a07ba66bc43519ad54ae30885d0844f00fc1135525832e3c62a8cc33b0899370e21b905092371d644f18db3123624c449ac5ef2a31246e0e9891b03a618cc322859f126a1c9c6e14db388c236cca9284a71b6d5496a9195269b67117c6d949e393c65494a94c46108be54a47dc84ad1f7554a625384b31f8d5496a9289e2aa4f118422f8fc5094e3f42a92c4a50c7618cc35450a1a1422912a8fc335271151961a483d9132d281619c822905b5279e0af906693c727644f189e708be5194a8f8a051b673f146d995238c3a186c83c551f93ce167c320863b0c66191471e54658eb218cc32285510e4e5192a8dc7d910e21562a32c45f0e1a3f024f3c5e713ce222c71c9464a2db0f5c8b649e78fae413c22f951e93c727642f3845f2a3638e44f189e728ca222c3eb904f2a3f213463580af0d7a140ca8e54658c32547c300859b13e9278e2cf952313c5279e50289e70be25192a8fd51f0c31548e2f59464aa4313ac7de551f8c0217fc4fc529388321f5c8279293109954764ff851b13dd546e27484e725213af6382815f1d7954663069078a8cb118c22f94650a021af40579290aa2f1abc3598314a92318b4a4845418a82189c364551580b204ac25c808a91c713a447154ff8cae53fa8adc65922b5544e292851f19f954463298d5aa9a717b4a6950858832421463551c38cfa04d48e1550f80ba12f2a86c2e50f6d4ac6032850f256153fe01c94feaa170e342bc867890f3134c2ee8878aa13143c0968a72aa0f00cc96f55058ca212dc91355038e8e3f7a8e1c6a323865382928d251232946e602582cd1bdb04ec8dc405380a637b2a80c02d0262022aa7fc4ed08dd53f62c88e689a57139c32b8d2b0a6d456e158915aa9f7018c17184bca9f31f7c70454f78d121a5414454f58be24b269648576897b19f425e54f38842101c1a1843f058a20eaa78c16b117a50ca8abc43122ad53be0b5906729db218446954eb8c1e10b489554e9832a44dc1e38e0488e300cc32b8470844f197c1134f63a0d23d8aa73c0db0a055396036809aa9c700c404554e180ba022a8cac6872329537e9cf86f6a9bb420c83354db98021b1468154d9a9b22a842928aa8a9b314ac2948ce4a9af52bc2274227844e11caa3cc01928f143f621690fca9ab065421291c8a9a71e3c3b64e0d84523832911d067244607ea229c78f08a5534645d9320a99f1a3424d54cd8bb628fa997c6d1265d532e36b871f0ee12b762038adca8db1e2c89d5415a7921c54a0a498180ca26020f8c1d303e135f61508d7c86d300ec1b4454d882251b21a9c3530a9951de201802b0d7a0b5a42bc07510ad4cee01f933a915351dc454529580ea4a52519c415146552f620594bc949b198c52654c9882e1d7aa63c01f0309531620a81e4a987005c00680eea9831b3c82154bda91e079249ac9270e1a24d2a5dc66f091152e607b8b50a143428444254b7884223c2a5ac07b238941264cb884d07fe41228b3c42122cd48e607b9238a6cf12ec2d250178c061f54825812d03f9395e2fd944707021dc26f8c4fb1be106460c89367026a395a749ce9309523a52807d00f0956405aa59c5cb0b82506ea0d8576a9630fe482854af87f20e12a54c34d2345529e0ab8184a91b0854a4654a18bf61dc2053c0a708092c7e2ec85db163d3d7e2a38f5e8e3b0d3438e4b3583aa2cd24e9c41513a552768be81eea937265c445549588160792a46c21905a951d62eb85d5198951ce35e802aa16349e48588d8c954f175c2ea8aa6a3eb19a48fa86e6a8ab198c333838494bf297c54954518cca121a66dc5d90baa336aa20d04d23dd50d60b581c69e2b518c3b84e179e2a385aa14d29d070e0e1410a917ca827109c8e44a43a826290a96dc21525b5506e87d838aa82728b45228a4ea80702dc55e53f1845e0152610cc2101dd4f7e06b8028a79f0d2421a83b69ebf0d2c7af539383660572160c603058207e29b3c12d03214d662ec85db0bae2ca238ec71d2345159e2ec85d71555157e2b3855ea687368c21d859522554cc62ec85db0baa2ce296dc2170509309e2138c26a34b0c748d2522d87b60a3a900c66b090137c63358df0a07f10d439e903ea3f7102c204840d15c106460c88ef6a393180c16081faa31702e405a8ac4a30b108489451579b321e1a86bc34925b542d62ff86189e2f164c8954f15826604d47264e179c2e39ca367d04b0d9d29c603a807726ed297e538831d14bd3c4e86092269e1f17642eb8ba09e1b17642eb8ccc9cbb14ec6014e45a096))) (q (ReplayFast.packedGroup 6 0x41ea8bec40d276e418c49351578a7617fc2be51338bd6187a87ed0d70e8943ae0268df1091219bc3b850538d62029426d4015802a414a86dc01522ad42de00a90fca1070054a4e5079802a50a2700c0151c013c5600a8f14a0cb005494e4e0b802a382a71dc0151c750e6600a8398a07300548be5017802a490a7bfc0152691367600a8d9c9aa300546a84e2d802a38b2089c0150225087e00a821e9937005464d4f09802a3c226ccc0151b31389600a8e24939300544e448a9802a22a2789c01529250e7e00a839e9baf0054a344dc3802a518a6a2c01521b528ae00a9408944b00549f74a1d802a4a52505c015233d27fe00a918e93df00548994883802a220a0c6c0150319192600a86488053005401449db896a41924ecc67d00ba27641e7824693b3194c018931a937b0b3c6f649b780ba4de449049a7883e20444208440932b12b495492b092f304ac6eb496b8ada4bca4acc0412639254e2ef9414927f011c241493582a6010c3d9493199222f343628c7c90973514425950092430174a71491b8c02273a480c67b26dd239e32b803f05624c2a092c1250c81236e0ab81ee91af07542f791fd22552246210840b0bb607943eb901724c11dd61e8955a83c305ac0f04739802a0b5c16a80a121d5096e14c88c1086210144c2802b00ea1af412d82d48c8b0ffc1c14641855e25aa31dc01501964f7a319c01501a6479a312c0150cda524a12dc01504b600122aac033297e022a292c01123c11196a898ce4822f005481f8d9c804f149428d8cea8047211400ec40b266d00562328a25126a18942328a25002a25e400e80230aaa167c2ce8a2b2a5e045c013462588ca289400a897911ce236c46b455593b214844ff45118bb25572232c0152a69118e96b888a88c30a64197831488bf184c4a340c38c1a1dfa00ac0150186289422f891b2872276a22fc63b002a18cc4a940c38c76005431986a90c2e118caaa85a512f2118422f952701861e44308846488c700544ec40278a2224044904015813219144f784631b8625e4013801508be1dd43c890830c4a3ea46d790790be61d940c28fb30aaa3c7a312c9790f221dd400e899507ae0f3c4d38743137a16842f9953f12b241e48e2893f032e3652231c64513de1294231838d0c821184013801d08be368c21a87870c2206c49968931132a3ea47d58e751e96224439c85a110aa18942a88f12932b25e41eb83d5132924c6013801d03623a04484cfb511d306fc7ac44638c82009c00e84631b4606ba231c64513de118c7ad8e83037e3eda231ca2512f219043c8951d1b4626dc85b95531262118c0578a0a8c8b50e42ce859f0c66191439389090c1a187c2f788e89213548c013801d03aa074c0d8891b121228746ca49ef93de190421d90389b871294090864108c2117c7f28fc51fa2370c74149ef8c82009c00e89ef248a06bc0d883a50b1a1e1a4f7c46108be27bc13684ce93df118422f8e67099e1294090864108c2117c13f8279029227bc7c58e711f1a3e446e1c0330ad127be320846113de370c73c8e7f242639ca6e1c64108c2538c3d7811d1b863f2c8fc8f9a9b87007401192151a6d27be32084611ee63dfc9098f7885cf03cc173497993de25e46e18a252a3a507c85b8a2aaa9b1854939503d885240f2a94c3d9221954967c98fe305da3c12173c2e726c9515e06c82d2a72f0f64a1552738f164492918c415286540f61ec932ca07318549188da2a03f15bc3b84e9d9a7e10123c0c42f0f0125e64bc8e9d08c6407c4f7cdc313dd407e0578e9d1b862894a0f893113fe176c30094572989144632085110a1a143c781446388c6117c28095630a05002621580089d3b407c6e1c641224d36ce25684b91d39144632084611dfa14447e549e381ba140248ec5df0a7605bca0a4905886644aa47cd27320e523a648e8fe891b7102c4f18db3120a23a4a97859d11b6451447c44df8a7605ac26f883294334c2420249f99be652da4a3c10f1b8519063208a25128e54724fac4e909ce3b4a4a3c641128e27bc512846308be27d44fc8501015e0374aa98a0b8bb6186444587d703ca10544bc49f983b617dc51549f58c8255844f7d5351449251e3208a252a6a251c49889b788c6117caa64947a03e190649a8641126124064fc89f5128e26dc1eb81972aad1906320863b0c6624044ec89538d5254a2480c953126a009c00e859f0b3a4e5c50581b1143205aca924641926a190431d801500462564a6f85e90bd603a4498939713de282c48080b702d63afa80fd51d14491d2e3a5903920761d2480f50398e8e1d34811474ba04240f43a59038aac7190431995630dc548c6918912a945724c44f18a2aaac3190431d9560aad3107c2224d65866e3592ab3c78b106d54f60af80af03c11196231845f08ca15842af953caacb105415981e4a2ef0cb48bb55638bee1b82aa6c5f92a994456343806b2229558637b955f821e3d82aaec40d225d556ea5b9559a09a390a50ec1971439555e20594f0aaab12942d3541d87ae101c0b78713283a110a701d12d088525660ea8e029213256448453bda77a222aaa9c6010c06251aaa8c3d908a125664f18958aa8710bc202500fa83e4f54aa14e978d8e4fac2ad4e939d26403c74b554f87a61c3c206884727c623441f68d88aa9b036c280554b81b6368222ac78b08a9) (q (ReplayFast.packedGroup 6 0x261c4a7517b86fe0f8276fc42f2129285628184da941b0c8c76f49b191fa269629189fa92ab03dcab54913881617940f140258026009450a8599030a25544898599134a18d432387271e55255649689552b2628524aaca150b3228341e1892d12aa26c2506c635002600943238215030a45ea4d8ce9714192556210841d12aa56144d855938b3238e45034a15925a248c50a49958a1e265250ac3d708162854aad894ea8e751cca46552f87b654ba75ec3851d7a0e0aac8c60f2255563e2ef870d29a1551e20683d32a8e211aac6d0bf2169562e35e914eaac71804897556181321aa2831d5631da63b16ab08ec505623b226d4d06307da36a2ac4c3431b51561e2ec9320a3b34764221492383aa248aa43c19f290d3a5e2058e96ab0b10cc10b821b03564342ac1c6010c31505ea0b802aab03180c84bc5d90c31266e3c48ad6924710ec84b49139226248c4cd557f8bf607ca45fc443117e1d4aab8c9c32ae223f2abec98d12ea0c744e1557b885e55eaaaad55512e955ee4ba95790432086c20282151b4b36941588daaaaab289c36289ea934b26943879554aaf300ac84b557789661e62abac6dd2919248e0b489229683085c00d8025043606c45a081b4aae7190c31a87dd0dbe5232ab8c32312e955beaaf86f701e11aae17486aa930f261c47e4e4b8872392a831d3c920c62b72489c16b02de244a985c607032e4c2a6b1c4111ac5096e195825a930f03dc07c8986a12b08640e99094a25b44b4223556d9ace425aab5d185088d558eab08f7d055e3e7aab0c2b705663dcaaaecda5056e36fa4d2c9a50e262832aaac70d133546d61a191b4a227366488946258e7e4c7218ac43105320c540e98405069e0d4431280cd01be00a2aa9c1131ec154fe346926eaa6f2a84a9ac52b0a3e2abaa97c2492219549e2918bfaaa4717645a1551d862a3c4c18755138a462ea2a71ca8f0a362a32a5fcab92853146c55753ef802e0034074522f917a419a229c42d0c1e4dc4a758be103aa50943c7845308a248bc74e505b833e0f2439b842520b52f7e5ef81fa816f179405b94bc9b071b746c1532f8eae177c40f52398c1e44ca403c41f063a201a8a5c4210642452c91c5245886e44e2150c2a1265d26b620f942886bf49141af8e0719690d7e1af8c99135a32ec6578601233e222c82793ef248a42caa31c1972391491665789ad197649142918a90a853557c61153798c2a54da979c6c527f5491606d8ca5135a4de465d513f886e4c6a6f6d04d226926b61af8c991bda32fc4d6913f080e34d463149ad935a4bcc5c0843b24894bce65a835f25e632626f6c35f1932103489f8ded196949461eb8e429bdb0d7c64c889711a221142068ded152217bc4d683d71826390c6cd841b07da2e0461191391b52183c10481112106318a89fcded15220d7c64c85990b3e32e464e83d70112556c5c0860f1a6a0f8473a948f227d37b61af8c99135a4f9c5ea84090c1a50e465f83d724a232d469a85990b3e318c1f08cb9193a1dd45c0939f08763d8489f93711846041c6578e69036a0c746a2848d002207b48068ded200549461eb840925e6225c5c088d1273e21146119161863a45aa6cfc66321890d7e1af8b8124a217bc2fd85f90bea32ec65f8ca5196a180c8cf888b209e22145ea8cbf19760d7c5c08603233e222c82793c918c61c348b0842f0d7a518c06c833b03d6367c2265251a4a20d7c5c094bf197650a4548941f271e32945ea85d70c061864445904f110a1e2c65f5429a97e50a465d54e188560cc482354bf8f1a49461af94bf197617bc86f81ef273a2a445c089ad195e03e478391a100ee4a5403680791f2a3d6c7418fd1032e022492854bf995e146c2918ca5283e2a42a0ad2430f050d7e1af8a91283e329465789ad28d2146c65d4881820e00521afc35f0f16505465a89ad28d232ec440888b209e32fc9e48c63085a18549b88d510a5232921afc9ad28d232ec440888b209e505465a842d06be32fc9e493ab18c551a62f790df290a07baa0ac42d135a185485b4881995e2204a0a50b7a0a24dc44e44881910232d42fa81ef02fa43244d680cf216e32e4a3490b4910326b49bc8ca5110207c485b8cb9293b17fc8cf54938e7e1cec324512da25a1862a47cd010022454aa42d4eb252a2f829fdc40d27f61112952c40b016a4a94a6254538bf605f4a2954698bae32942ed8b07283e518e54894298a4632ba94ed075253a23c2a0ac51b1949189614c862488c30a64230832f0c4b0c3c849862505a550261eb94f0a5e71084a0487e307ae304c65f8789135a4b5c21c92f318455026827943927df225c65f53df8c1a1e342178782a6f3146c65747d183961f4422153498c1e082298ec6110efd4c6e3079139002a44aa985c4211c0b38140fd530787ae1034aad52f3a26a32ba96bc60d0bda1e0c9218784a56b102c1eb8e97a91e50ca0b8c5e102e23a5a954c19729094a7643887e486fb29d41be828c9bcb00c402e8de5048d214e343949710a653826e9c033096a01746e952958142012400a52078e46481c5c852618646386ca2752458bda183c0f790df28d644e489580a10029490e348876f0d5e0632373c39f0d5e1c64373521580761a8c95a889d02de4c1a081c059020547f603c90f0a3cf1abc3498648a3c33c140958e80a33f175430c518f8876) (ReplayFast.packedGroup 6 0x1a6c3fe86410d360c3491248199d0204947c98fd70076087418d915b21f222743788fcf0d361ff49b781bb0cee3d647f194ab26f51ff625291dc8de312c448044c5824a13147c94641a4d63f8a15ac2b51f0604947c986f11d0204a432046f1818a13167eb826b098919060628fd7056a3e0c79681251f2606ec9a78f591a623f3a265d15b0562259a25fd0e51f9d0ad679682b5005e12fa15ac2b5097f3a0413b8fb5018a12fc7eb42b5818a3f5c79681c11f6a097c7c992710ffe47aca8a40c59e5a03147e786f11d0243fc03e9146818b132c7d280c504de3e4c092827b1f05031679684cb1f4a0ad4782812d0a1e3a0401784af018a19047c945ad895e25e215ac5ad1f0609ec13c82b51d0116b62d68f9304de3a04320c26d056918862c88f588b5b0aac7eb81251f4a132e1408e8104fe0ad67da81c124323cb2155c1251f4a0aac2658e808557190476a81251f4a04ec0508d3d1fbe194c0798dc71b9600c425c85ad2a1e227444d82dd21f204744438225056a0aac9b986211f9e01e48de464181e604946e38dcb0c823a0402e84b9026229744db4641824a3e94265c27d098b3ed425fd1f1064b1d347f3412589963f3c4888e81098a3f0c3788fd7024a3c141928fe305ca12fc09081390c823b5225fc4c51f86244474084cb1f9e011c25f8073013504964888e8109963f3c2628fc30de23f5c25f82e324e2049409687fd1daa206491a832705623f7a262c93b1e0a244474084cb1f9e2a2c7f1936b094a13144718fd7261e3b52545c93b1e0a244474084cb1f9e1a048b288e31daa010409c93031fae1314545516589963f3c4888e8100e6129425990f31fad127624e8f589277244474084cb1f9e01cc6ab924d1fad24468c68fc3096a24447eb918d1f86197c02e81351276374c3148fe309ba139c15292571fbd24468c68fc30cbe01742658fcf0cfa12dc473916511863f7c16e89111fc54636018805d09963f3c8e98fd70ca619f48c691f924e23f8c782936b094a470a8c6c0310ff6047487c918d26aa456c2528ed5246a3f7a8e9c4cb24523f3a8b2c67d096e1edc08e918c8997132c8b284af1d0145962659165094e3f0a8b2d1d30d0e01ac8f892191fce3cb41b487ed023a091c14191648997475c2658e80a3af00c48e9868700d6484c09a8fe312421a243d887af21f204748ad82451fbe0b7491251d39fae194c8e991d71d0200c48e151d78996474e2568fd6a31b194c90747bf823a4c049388f0489971a1c8e98f0509963f5c3298d5b0f7e226c9808ed48997474c782918d1daa010498081390fda212499d8fc3099648d47ef82830cb2456c1588fb500760884796836520aa3f9a8c6d2131fc6238c7e184cb0d0e1efc7eb868911c6475c7e149358d0e01ac49a87fb10aa091ca859194951749a48a98fcf05063d6411d8fb5077a223c95383910ff62a2c860851d1a7124ee09a8921231a24ea93dc677026a12e42b488a11f9e016c93d8f58ab3b1d347da559b9096070476a9599a52a3cb2acbd4470ade266aacac5f503a6150c2e894472166363c2b794a09177176438788bb108d564e10285bd219155e62b68df0aaeb004400681b4a7ef0ce49fb557383ae28aca3b54eda9da1532ab7c42115b92f6e2188299061e0954ab78a2b03ae2f6aab7c431053251dc230d11108c15586205912eaa8710e43c1552988620ffc1a8951c995b10d465649dd863a27726d2cda50055532e6c49572a31f18548c752078be6481aa43c425290d1dd6203877488cb009c23241e18bc20782a60c1d526892c5e02e8b16a91b10a4a9452b1895a4ac2a39c5f72995414e205881a9e130fec7844b0786be2c1a6c7c4f520a50aee36a8d8e847b103c15d420f841e08f2744d3711d110e3e1f2838e939b23ac4e649dd883e2772991c21726451b2e20386ca9f43101c7d048038cc2200a90bc3cf242d41be1e7906ea68718549a14a4d8cc2293270ac4251c29505630891190542524a9e5c61129261e0a9b2c42f24154b5e217861124171e2ca0a9272a2531e4489d4881a41622047b04e039c061862781c78925ad3bd636e93ca9b1351cc6b3c2190436243c202408192ea020418d897fa91a1af401588fd8432086caa1408192ea0c6ca46897f12ea0c6c4e188fd121e020247ec31b0d7a55e2040c081131a0c8447e4081863602024c5c3c31b1125fe4ba831b12fd260e301861892ff086410d948d0d7a00ac915497d833e3d6a040c6430c6a086410a82d301025232371c5ed0c8618d43c4860d0ede44cc371490f8876243a49ec2e726ca3c0c1728ef4921f25f44bf841b2252269410b82190036085401084390ef6047c4c182e7127a243cabe4983883644a44d282170432085477b8f031dea55f4172890faaea4f541698d67121e260c05792da92fb44a44e1493d842e3e1c21c84350eee1e2449e897d1f4a262c1c983972981359e1e18c4692ff26948948fa7188e0f0c10b8f951ace106c321863d0432085421c86f72afa3f9441b82d3125a0b944c180af12fe4b6e2f294bca2531e2c8944c478c7a18d4623956125b544a610c821b085e3734202500f8c8618f4ab74d67934a190c31a900e934b23f44d28d669b8310e44c64da7881610843018445024e44a26b3d4390c7a191c31a86431c790bb66d38d6705da3702ac2c3c3088d452e204914a930f)))) (q (q (ReplayFast.packedGroup 6 0x3f0c0628e810066029c7eb936b2a2a3c12062c0c51f2604c47e781e91f4a029c7eb867b00a63f0c1308f8311ce3f7c1358fb50e9a3f9c7f5876304462274a884223a18243e469c8699020a13742a882a523e907a6062818b84ce3e4a098c0c506f903ae1a7942c818b03147c182731f4a03ac7e78119814e3f5c33e80531f8619446ad889b1ab21efc76a40eb818a3e0c1398fa5023203ac782411980a63f0c0538d571fad03ae0628f8304e63e940538fd700a63f0c328936b1fc6230c033849c818b029c7eb867d00a63f0c95b80c51f9e01cc0928fa500a63f0c01f80a71fae372486090f91b1a221c26e82a502323f7c372949109423d7476a8041027e03ac07680a5288e07a42c54119814e3f5c0298fc3007e430496f411580a63f0c0538fd70cfa42b2062c1251f4a014c7e1803f014e3f5c328827d1f6a031442a885b21f2200411283c9243903160928fa5014e3f5c26291950af2029c7eb81251f4a014c7e1827d1f6a19f487380a71fae4874923838d291e3d62053c0a71d02031408c8f92814f029c7da80c51f2604547c1812504fe3e9208ac0a704f23ed2053c0c51f26014c7e180331b8e372c1118f830316029c3fd87ff218221640e081bf1e5a3d640a991e50f423f3c7f39195232e196c302846f244e134c2ee855311f1029e0628f9300ba014c7e18033014e2124428915f0f72022c0df8121022a3d648f28fcf232a15e442b40a78262088c7c180c51f2601740298fc3006637244478d37243a3d6416e838d04be216c3dc81c101163cb4090804f02a61e847f3865b244e15440c48375014e04561118f831e0a04a413a8fa4814f01d4053811484bf03147c9921d071a34dc16e888f1eb246548cb857904be3f7c97295251b46498a12fc60500a63f0c0198dc71b96195c238846f0a7621e2111c0531f86062c0e08f2d04461ec486090f9020a0a940298fc31a7213740628f93024a3e9402e80331096276c76a8fdf0092495c4de8fe3264e3c12111c0c51f2601740298fc30316070479683c30066020c0df808b1eb2054c8f28fcf23c2566c0098b410f6615e442a91948317014c0c58fc2818b014c7e1826f04da3a047da80c5031712ac098cfcf23ca23a2062c0531f8609bc740803304da3ed41348fa504c63e0c06287b1218243e434c915b020a4ccc2a88fdf054a26dc7f340c5818a3cb40298fc304de3a04019826d1f6a09a47d282631f06085c08181bf1e0a3d6494a88e31da903161378e8104da1b9a029c03b00a6031208cc28104f63e940928f8280a7046402984c91d01014e01d8053018b48647eb405380a63e4c0628f83056a097c03d8908818b014c7c982231f9e19ec01885ad1e0a01dc09888ab1f49014e08c80c508ea0aac3d7811d0f6e0b740298083007601441668f8306f609c453a8fa50fba4fdc938818b103a4a0478242cd855647ac44f867d023212949b740c5823200ec2b684bb26a63f3c0628f82855704642528083059a3e0c49082ab23c10b360298119094a00ec339837b04e23e9458b8ed5059a11d469442cd807615b49a94053823200ec7da836913b23e947c18053097e3b5416694990649014e01d87af023a491c3a68f591fce054c3d194990fba014a25fc05d094a54021b4c36906361a7c041828c86d33ed41b482b500f623a21b4c31b0d3e020c14742b5842e097c7da88e9007601440a980290ada0ad49a9413184463f3c33d83691fc60bfc12e8f83006216b4782934f024204c48de8ed486d3088c7e7805f007615b46ae89630c9a3b546f88fde844712ec08cc03b20aa3f9c3a6803b02323e0c2b6934082333ed401d90551fce193c028822302323e4c132826b1f4a3a04018856d223e500426e8fdf22b60ac43f890f9114e227436486270d450ad60f8914082333ed40928fa504fa0464111c2231f2604947d2827d09723a02111c26b1d0212c425f41199d02017433e8031007641547f3864f05561ff2062c67d0062259a01dc03b1f6a03147eb832500763ed479691f103823a0201dc2b51f4a03147eb86f1056a3e943208f2d10323e0c488893b1d0201744bc800f001a013476a803b1fce0da43f687f5023a47ac122892124ee0b7409081191e0900ee4bc804d1daa20647c1891112763a0402e95010ad603147eb8f2d00761ec487c888704460a947ef89b7a3ee3faa4bcc8191f0603147eb891112763a043298f2d12f23f9c8aa836892f303147eb8f2d007619bc2b5848709763f3c4b3c2ab0b5a3c1249dc2b504fa3e92488c2b51f4a244413e8e809223031425c8fd6920318b42424819856a09c47d247fda3c22282378c67d0c8309947c944c5827a4ac4782437da1ca3e4a15ac0c51fae0ad48f88fe7098a3e0c13b959c814f046410080a6856b13147c182b51e0a03147eb8f2d1d0200bc32086f11f9e12e403c8e811f2601747eb8673042a0c6c8e181350c9e19340458fe71fbe1ebc1be811d05a254343db814b1fc60b742b186930d5e434c08d843b27951bc674086411f2603147eb8f2d005e12c490991c31fc6193c3268fe71fbe158c7f546e783823ed2320c4c51f063cb427dc1c104be3ed2262c2b51e0a03147eb8f2d007604943298f93098a3a0440c8fdf0cd6190444e90f926aa221c1b48ed5054a3f9c27d8df10dce49ec7f146419d023f5c32086f11f9d19060928f931fae) (q (ReplayFast.packedGroup 6 0x1a640b4816f16311a66578816b18dd004e0098bda8cef004cab946698026482a32fc01326c9194600992d68c93004ca0a464780262202321c0132529190600991128c7b004c8f3463b8026524a31ac013248518ce009913e8c4f004c98d462180263c0a2d6c01329090c5600983148aa7004caa944fd802642da27dc01328d113160098738897f004c31944bd802618ea08bc013022d00560098014893b004c86d44718026420a1d9c0131e290e66009839886fb004c81c43758026405a1b4c0131efd0d9e0098d9c864b004c6a842fb802638b2089c01302250b360098d98856b004c97f42ab80262722135c0131219097e0098dd68483004c6e142238026351210cc0131455085e0098a24842b004c50e418d802627ba08cc01311050206009818c80cf004c3244029802600a2012c6990cbe4c42010c0672441006e45a876c8027248c01282230c6a190c08c8219004a085412094570dc2004c00d80db2aaa3e7a00dc02521be006c0124013804a004c00dc1190432085412094571dbe0202009c1190432085412094571dbe18f431a82170026006c01085ef0c1a55f421c83111c760c3c62383e104d60a24354861f0b3a097a135c5ef0272432212fc7732645090676f81190482532cab842418232090495d89871ded090608c8e4a8103190c31a82230dc21e4408c82151fc23e9c7c282b10101088e08c890f2129009608c8223125a009408c82411b56359a120c119042a02046d28d66804b009408c82150f223e9c7c280810482289a012c9c3004a04646c486e284830abc1589290844725fcabd421b8bd2168a0c5c13d1ec1046608c833d0232190c31e86350c8e062c10d8e3d04464f9c371422393860464496840b066618d4323863d0c86086c71e818b13f6270c08c831b131a107c222883b209644d44a78789201d086e4fd89c30636086c120898d083e088a120c3330231088e49685db0816558a10dd0951b8204644fd818b212a248c4a7841b0bf6270c18d9135209620ec8f7938f12e9062e10d86430c7a046419986f7138603c40c5879084370464199898d144e27ec4e1831b129e07a66f69108831704640128f610bde04ec864414f93ea3b32092c9f52a4104664d28a27063626c45108125138600942f781ef02be04643ee89eb0bc6553c4d08d35140e0f5c6ee8896823326944d88a21024a0cfc4e18119004904964d286430c7a18d432388fd03aa0ff4092832d25ce261cab6412583a6190c31a8013042a008437080e712ea55746a4411983a618f431a8647043610e464d411587a64202081c5d927f503161169480814f17dc3b8405b8466419202cc3b3075e1012029c14f00c21e4a022c0a71fae014c7e184b300a63f0c0538fd7008a3a0401981031f4a03147da80590f6243046c695071eba13747ef8ed51fd60b3c3728763064901660538053008a01642678fc31d0200cc7eb95151e0a01e408a805d1f261a6c02d4115814e01640298045099e3a040628fb51f863f5c0df8f590b2200cca8a8f052a02070476a8b412b3103160538053008a040c7d28fc31d0200cc7eb81e904be045444e889f218247ac6c695071eba022c26e8fdf1daa03148f04115814e014c0818fa503d23f0c93c8fd6820704547c980451d02014c7e18033024a227c8f581031e0a01dc02c80a7099e04d434d8118826354b48954125822a3e4c0538fd700a63f0c9368fe30d2a0c6c0228e8100661944351867b1f9e01fc09a805b01161ec48608f5d1daa04940a480a71fae014c7e18059008a3a04019805b01161ec4860914921a61674a5f412580fe1a54186937b0142434ca30811e8233022c02dc05b0c42434a08ac0531f8601147408033014e3f5c32891c2808b062c7ef81151f4a04c47c981251f06011410a80a71fae19f40298fc31ab204646ab8ed51f9e3c1409c80a10f820b4403991e9239a13f4841418b814e3f5c0988f930cfa04547d280531f86194435194fb113a3c14860806d29fe3b5409c80a125be000491e84bc826301640538fd7031619ec098418b831601640298fc3014e3f5c32886a30f32226c26e915f09ce35647ef8ed509863f3c9588f05260647a41688f828317014c7e1803f04c23e0a08ac0531f86029c7eb8651022a3f7c273818b2aee00fc1398f828317029c7eb867d031504561398f8304463f8c1338f93022a029c7eb80531f8601641358fe705f63cb42618fcf256224d4782813d241a0902135c6af00a63f0c3348feb0ec642ac36f82a509ba0d9a111c0531f8609cc7c18059014e3f5c32886770d46226c8af8d591daa4c0c78292550263130c7e740c580a63f0c0538fd70ca246e44de8f830092485479640599fd6031474080531f86029c7eb8033026243046c684e91daa4b7c7ef826b1f9e1374a82865100b23f8c33b86a31136227c08e91eb2a2a3c1403c80a104463e0c10a87c1009646e416880ef1f4a40e4a868f2d09f63e4a111d0f900a63f0c0538fd70ca208943898fe70ec6088a02cc0531f8603147408033026243040538fd725be3f7c1358fcf0ca24dac2b18f0523c23f9c02c8aa10e9a05247da81e9114109ae0538fd700a63f0c0628e8102624304a8285510ca2356c33d889b22be525c2bc85a284bf017432041e9814e1bc47eb4131913a1ec40298fc3014e3f5c32886a30cf619dc7e78fe300a6) (ReplayFast.packedGroup 6 0x15e415e85a0921b0af451148f5831e483242cd20d2166511c3218f608aaf21644e342bd857a27142ab88cd8bd2497a43cc78d0c3d155e2ab88790b4522762f7925e90f32334488890d10f205ac2cc889c916b0cec9c448798b3221e444ec9490b32233422c93df0f1a44ec2c9858f135206547a74879921a22742f2845708ba156443987df119a21e44868991246222d49e2897a916b04644664879921a22742f288790b320af422b845d11ea05ac2ac88730fbe264445a8902922353ac2c993de913b24342cc88cd0c16227489989e10bc2115c22e816b0ab221cc3ef8991023227c2486c8cd273a243443c88cd11da243e2f5925e921b21e447f88cd0b32182c48685ef03de4f9c30f815f0f1e282422b845d0bba156443888cb145222144bb490d8aae246428c891e91d327c4a0f890290f3155c43c88e9121a272a474c8790a4e14844ef48798b32282448788e9121e21e451488730fbe243c466878f106e48c44bb48798bc2115c22e8878921f155c48789190a42247a487c5eb119a182c487861f0f1e28a2487c5eb03de057c3ee845708ba177c2ac88711196202c4bb490d8a3a2742485c4d500cd233615e89c4913b0af444e45bb88ba11642dd47ed88ae116446642bd8fda0af44f649098cca241e65986a891ef3d849b5934291cf041c111900c8fdb241c2ab845708b250e451487ed0b32285c40e8951241a3d840c7807511ce26bc0d088f711fe041c734802908fe3ee247bc12111ee27f2483c55713ad23e6a2e851691ef148447f48e58e464232424c49b21e218b400684848c67437c06681ef01be18ca15ed43911ca24bc4248a17057a28a440e895101e2486c348881d12a20f5c5a690a1134625dc47b89af0336239a47bc1d521ae41b414e898f29be107c05b88fe857b239430688490f12285c4978a29081620741eb8b4d12a242844d181d5087648349b88977031e48bc0af88e7135e435c1a4906d0342282c4c78233083e0af41c448e788ba116439b892710fa1602472c60d1092285c40e8951087644ac42e91389093166421e855708ae1fb4424878922760f5c2f6899b03de25a48bd90149093212449748e3a62a1562424c849141123662f790df019a07bc06f843b0c4d235620583d124fa351a466cdb51b7248a46de48c38872188243ec87d10851fb63f68a2890db3d8442e920c8d97066c365485d8bde437c42dc64303dd215e38981709093115c22e85e102d6546ca2245578aae2122428c3e5242d2126a1c8a288aaf167c2ab87ed90a228222ddc7ed10ee15f22abc8570aae21242f387570b7623942cf94eb031e073422e845913e64f7c2ce87311406160430288e690af212438685570bc2115c22e88569093239447b85568b77155c0e6884910b6255c2cf859d1292252c2dd86051289216e08c88e48aaf2394424855710b604644ab485b89f6230c4994557909221b422b845b0aae236448385ef27ce4324a0f8939015e25042f184ef910a1b14466885d09dd155e472886d08ae117427d88d511c6177c386855710e2232ca64885b1aaa242a472c86d08ae1174472859f137223e448b93e712c250e44e385df082e1c348b993b691f323e4a1c89c691f3167c47489b890db2714424845708ba116408c93df0e6223e492f859f0ba617bc492859d120e24a4a75818f0b0221d4499870d10da155a47ed3eb286523e647b93df0e62212492f859f0bd6167447e818f241a25244a088f929f221ca47ec45d08b223f447c89e11406160443b87d71c1123f622e845910da21cc43a87df0b0238244f248f98bce115c22e870d0aad23de9ef87310232212422b845d08b2255ca75925f0b3e063c2e98a0f0b3a286c2c0816b10ee21bc2ac485790ae2642474c5e708ae11749da870d22e5239e3f6887691c713ec2cf892491b721d443648c38b3a114a45ac11911c9004e197801291570c6cac2481d8c0e52dc3f290bd1039229e1eb88a1881a390a44ec78d1389221e1eb8c1291071c3465b488193fa27b428e88fe90b71e3448b4857a7521f62428c45708ba1c342ef9173112d16ee2ef85ba9093167c2ce885110de212442d885690f305ac2ac485b8c0e207443f87eb0c42106c4784859936a2394a1d891690af16742cf885110de2124303881d10fe1faca5b88570ba6216492f89b890b3174c0e7845d08b64cbc92f89c690af181c40e887f0fd6073c3f683f311e1212622b845d1406212450d870d0bbe155a424c5ed109216a42ee85e113ca24a442c89bb283e23dc3c48621106e10e44b7914b131121462cf859d0fc621dc42b85a9103a280c2ef885090b3115c3c7942527464324abc8fc490af167c2ce88570c12181c4fb485790ee1f8c0e7881d140616ec428ca1b226e26ac425c4350c41212622b845d0ab2057c0b59447125116ee22b845d08b61d5c38693a90b75207622e8459032e15f240cc81901f603dc5d44819989203e45af4801872e37923ffc70529911ff61e98da88fe3351c7f691b48fdb116c22e881e8f834f244a988cf0b6620e48cf47bf9f523eb42548faa8f7310346c59320829f12fc8644125824a053a3dbc32b11811ece30787a186d244aa012c03f00491e660e988db0ba119a621785f70cd11ce66d1843528de1492378c029030606240668e068dcf10e419790a88dc74f54a1d949128911a6e08783128d33))) (q (ReplayFast.packedGroup 6 0x20ec82589ba939718244bf4891884222424ddcd131bbe2ed215cc98700a621e431981d505322adc20682b913630c6c59d89ab07ae435c11486ab19710ae60ea82991676179c15c89b1083a0f5c223883d0fae414c63d90d7194126c66bf8d068c6717bc319405390f2014c62989cb156d014e629805310f226c44c38ab71b3620f43eb89d11a26148459d85e70f5226ec2cf8be293a310ec307893480a726c443c898718a62adc02989cb8642344c0f48bb480a7314c55b87dd1676366c41e87d70bce52540578321083e4fec35e843b0c1e17ac8768504807700ec029462b807618aa107c03b041d002e01d800a8f3f00ec3cf479380761e4a41ac03b10691e5601d87948f3b00ec3ce479780761e5a4e4cddf07ae55624d8c8791362261a4e3cd0707de30124dec41f177926c655b89bd1362271c68383d71826346c293859f19e1271e210841f16b526f655b8d071292314a4d8c9bd1676341c62985e306420f5c08a8c13136232324dec41f083a2ba44b18c1e90f326f443c8cde937735bc4c88bfe90f3261c59d887908561e349d589aa90f3270c4c388791375271662991351a2526ee3c6845d956e2ed44dd845c90f317ac307887893872adc683851d1a2526f64c3889d19bd26ee07b80f9188926e619b8d96936f198448349b5a09e1d5c8a791630b6208f24d8cd351a350f9e1f382f2935f48dc83681b4903b180440e4987930e34824d5cb4d191926a644589898fae26224d2c7d7209e2134833905918d602bc0af87050d7a37544d1c4750b4926861ef8d64933b0f5445d49939c2643f24c7cb4d18f526362948d06931332342a68b3a930f45a455b497f879637ea4bdc6011749224620e8b7c826722440998da692f3057c8d54977908e2bd24bac349132d25ce5818d4718bd25be1248cd701e631324b4c5d9277a56024b3c70d272a4ed208ac70f0229258e2f790df03de01244b0c4330f66028489c42df8fc61f943dd882d05bd116635e876308b1250611483491d7924ee86b83d9059a08d4779493382b21fb248bc78b07e924361eb8e0291d34edc85f919e8fdb01ec0da45bb8d2238447b1834928fd128e1a483d92935117608d8f0688b70a641958d8288b30e2410e94a287e31a4492c42bd8d2e128a0e2c4d509ae18ec49d403b8076071448685db13fa18041eb83f08077271401d8a29121a07142ed845d08b61d5c0e692f50c0227f201dc1c5121a176c0e6845d08b600ec4b085570bfa4bd201dc03b0f16071448685db039a0af422e845908b64bd447489671c6900ee2fe8669007616ec48b89408b7717f4334890d0c0217fc3c589df124a16ea22bc743207900ee4b18969038a24342ed893307d6180c30c888b0fae078c0af845708b21fb46da8db90ad6163c6e28747007525a648681c50bb60af422b8459126636d46dc89678976169a337c66f0901258e0e2890d0bb624cc15e845708b236d49b38db892c317cc22b878b284e15ac71347698be606343b444a3a1a6128c4abc079258d254e490905092a30d441b3476d8be61db24a7c40b033e181c5ef494d886a1cf43c3494b8a9225ca15ac999056a1744358876e9273368c2a1861512724b1a4a4c41f1b0d25160b483d520ed24be3c880c091db10b430988ed26b5237e06c81f29103184c12f820a81c3101c99b40cf819e038401446358ee618d2323c43b0c8d216e42d90ba8b77146c4fb44ef8a8617d42cd8723172205fc6d092350aed071648688df0baa2824440892f11be071427785bb0c22565249dc6110a8610ec12f8da3041624e62cb859b26d516ee50085230b75237e0e2892f09de28a4440892f0bf6194446f48ed8c8644aa46fc9c5125e0f5c1f886010c0621644a24881838a285a277c4ef142d20761e7841d1c0513be48684ef0bb21d5c49944ef921a20744a889390bb2115c22d920d1ec2220405780a104be038406f88ed09de237a440c9392176220249cd20d035606a40d18f61097e041c490891f0bb207ac3ac845708b2057c028817b0dd224e43868591204d24e64d4899d07aa503a40ec81d12192496492920c877710ec3a183ba926b471c85d493388ba116c0e7860325e924b6442831d25ed24a62a581a302ea4b42492c5932435248eac989218216041c0144911886e044c1014903906610cc2fa82030342053a419c10b28b50fc622e845b0c320fc444483eb07d220ca0e2c1c5032e23d44a848ff8bb2563442348e988ae117422d8e271c464bd22bac6dd211a15d498948e78e0a42321f8c45d08b6380c1f883f325e9197e1c7839a8b77175c2ec88e8838b2444486892f038a197c22c845d0bfe15f485e888d0c3217642dd481d8a4627f22ddc5bb103a21644a8481d92ae271c3e9c6151231197e486845908ba17fc2be90bd111a18642ec85d7122224bc0e2887f0fa621142dd865f12ae27c43f589030a4628023f5c8e71ec1197e1eb81c70392111c0af81350cbe21644a0465fa01a23fa2ddca0f10b225222abc5f30cbd07e630a8668838b116422e85ff0afa21fc3e987eb039e20740fd83f30b76174c2eb85d9125e07ec213841b03f207142ab81ef02be071c1e1942b089a264c19a8902838b07bc0af812b0389247e11181ec91cf042c4734919885a13f23d1c5fb21d655fc02887a3091219aca504131885a04c248bc2bd129a146c4a249118aa2) (q (ReplayFast.packedGroup 6 0x135493a87a30a0a173407186fb171e01ec2cb4a5386920f6c1dc4379a99a1aec30c888920960de22c4c1d50b110de635d94cd14d60de489b8a528b1318443c8843b1ec248348e38df5235a4df42c480a9030a17443b387651c19294e52992b5145929ae20e841f14d5307e8f1914096b72c344f942bb8ee60aea586cb0d13fb166c4fe4b0d96b62c34099951296b7148c5ad4bff879a32ba5add461161a102c5ad9337195d2f8e12f920c96b72c3441e87d7081650cc6874b0d8a462d6a51dd08d0e421c6c5d349d98bee0eca15dc2bb0c7505460a88a9916fa03340a889d90c0228ec5868be311161f5c3638ab297c718048cf8ab2961b101ca668a3d07a6467c701888b07da208c43c4a3b82a22a124ecca3b155a2a0436387d7107a4b344ec8adc82a32c5c2cd8be302a203342918ccf161a05c62ea86c70fae222c30c87130b6605c25f1cc6902a3033458b852316622ef42cd852307a62f8c3eb883d15ba0fb40a88d0e97c71b1c6874bdb864255a25dec52319092e9e1b3864896fb166c58b4b5b819a2cc258cc41d1ac52c5e4fe9536962b176c581c5d5166d2a9e2ec85db16292a3e2ed85d5161d2a0e07b8c28942f163c5ad49fd8a4654d467548ada8c20f8450e8fb68f7b06343b847a383ae37fa37dc8ad01a200a2194c329147a05a454145658d760de430c88891116224c825904f108a285c2b283cd11422ac489a8a788d77180c3008a508acb29b489a8a948a930a7416b439f853248aa066c0cd0fba2c621bcca8f151229ac524810113810996558851b1555033637d8a250c22074c30b8ba70fba169c58b8aa70bf6511c3d180cd0c6a1d0c39d873f0b0e0ad44bd83b30eee1ef4a5040cd8bf642cc0668471092e2c0c08d86110b2e15241328ad728923c6c98e8f071fa20e7ca8482e31f29099630885fb2166033423884970b2e15241bc826512f61a944fe42658c221e1c1fd85fb2166033423884970b2e172ca508e570d760b5439083b304ca15921bcc5fb216603342388b03288e074c3bd8b7d244a3d8c1bc94a096fb32cc04884ce954f185c3c88a55154e44ec0ca94e2962f1f7430881d316fa289c3c885fb162d1ef63de9274974f1bec90646318e7618c41aa92750c752c5e58b89fa8df7063c51286fb0fba2a9e5538a55239210844f846fb8c2e164c90d88590f2118c631686310c5e0d5437d4b7d95ee1e445134b5b9b464dac9634b418f0e101434a91749633166ca6c4b178da64d1ca504b03a88e05d4a3590b303a60a6421c906906f25284a2586d915eb087c4544af18d6a2ba605484da944f44ec5138a1d87ae0f3c50e4a8b86422d7a52ece110f0928ae0d681a5005128a630b8791144f44ec5d34a258fba2822511c603172d288630b9128943b0f5462d49f193e22a4a50dc3db2659285e5298a4b112e295a507cab115021f045564a0786920f0236ac6db0daa019a456ca0700511a762ec85d5156909961298265115a52bc2a486f90b2d1596352869c8a0314042b285048ab71c342ad4a098a4614a467e47c182de1f02503ca0b2579280e2e080ac94030a641958f3293fb1264129869c8e07152438149fb803e152c9c849f795ba321a4e8c0cd13a127d61fd9371141527cea148aa893e3146c54a49ef878e56224c6c61713ca2adc0298837131927b619b95448c8b19149ec838a93d708a483f82db0ec63bca4f2c7c50f16014a4f0c019001a06224e1c5fb0f1610ac0e982990386101400d81551385277e00f81552695270e0e98a18931b263469049bba2d234823e2c98700a62adc4e18cdf13be2ed421089bb209620ec22e8b3b081627843e2844493c31e2441b49df9386014c4c387890e11276e1eb8e1b288927661f6815088bb014c4c3878911860fd422e47958f2a226a499c933061d275e204912e92ab0c844aa435d900a101c20f829306ba3b1a4e8c0df0051272612493ce938f05bc0e349b18e2605bc6af49ab94de25ee36c86d300cd25de17c8f4a91231cac78f48798e2605bc93247c58f8a3012355c3cd0d5521061a183c902a11f161918cde8d0318c4950465f8d7a4aaa1f3c6011a250bf623b850285f7180c4bd42b98c02334212dc7d72091082620b88e8826f18e431f954080a7014c69140cf819e07dc39887e72096030c408883b0dd60f9a067c421079606540fb87e70fca412c408882d1076197a029c25b10f22adc0298c050646250c41d904b176a10844dd4053930e0ae412d805310f22adc60280cf026e20f43eb8d6f167504de1918942819f2adc60283230c1e17ac1049245241a063c09b81a1019e44c40af83d71c8d04de079920d0412075417d8ab7064610dc26e843d1d1206d41eb83e102a6111c7cb92cb108220fc40482fd015e363c27987c50f4a44647d88f89026e3ebc7d487310d02021c36195770ea50ae612d8879138e2ada12dc87900a60ae414c8ab713921f74448897713622cec20089ab07b6096a4bbc9c90fba275c55b840d088a20ec41e904b0fae413c4e8884d20ce416463585e7015e057c38286bd1c1a25da4e8cacb1bbe2cb2448c891081a0f5c4e8844293930a640ea87dd1362272420e8cb90532075486b87dd13562cea4d8c40d13612726195840d088a20f43ee909f167525de2068445107a413c4d58976857321e415c8ab7081a344c5da84211391275e2108bb493a3) (ReplayFast.packedGroup 6 0x29645184c3b8d72101261cd4d517251bf63c586fc97bf04541b9c6110f1610bc3c1873b0ca2170c89286910aae0c5c912862f0d6e1dac396840506e650aa231c78b067625ec22a8d3b0ed506f60de84629387270cabf487987ae21e24a7c425129d297e52f81211a89285e2c88a16928b10444a24bab8852464a3d9c4330f650ebe1d790e0931b03344c647b785321eda5abc4312a5d23be09088ee86df446c14c842b065a51dc1b74b55878a53ca528c40b23b127de2108bde91af182c46b49ad879e496a2b4c4af0ad118c620f841d1831099620f842116bd05ee20e89ac822b1194318817b022a36641328c39172e33fc20f86030acb17646e242658c6205ec08a8d990c0227dc21082650aca37146204265884218042919135209620ec4448add10c2467c5289251081a370c1328c7f1b122fca528ca371b8a34124fbcb551e1e2e8420f8dc493e318045cf8d0d13af0f5c21086bb8bb2275a318c17b19fa05ec6cc86310842180461f8db9226a04044ae904b1b1a20ec2778add18f918c60bd8115173d05ee6cc81150a3605ec2eb85290c62033435d8a5112e2108448646319b32045428d817b13e2108430185d70c62103430c91c929aa224c0c78cb1108a10d43a189f68c631084301863093e3146c2eb8b571756107c081840d07ae2d246b08443182613ac41e8ba3297a413c563943101b236845b549d7881a380a0bdc5d70a3614a408a8d9902f6033435d8a5113e2298421089d697d72ea4539d4d5195d05ee08a817a8c63175c4864567881224320bdc51b1892366420f85670bae146c5d483d70c0653547018caf0812101c5fd8c8501b205ecabf45678bae146c5d48b3107ae180c6ae41159b7a29cc31880cd1b32159c61c8cff154a2fac20f85d906424a9408a8b211ab231da2b3c0cd0a4618042b38971187624326e1c40d08162ca2318ca7319fa36f453981d51b32185c3008c3b1b86248c31891d50b3628dc4864dc38c02370c61dc3e3083e10746208c1911d234a461d4dc3a6b218046e18b291b8b10344864dc38c023706205890c9b7b21645398d991b7a30e459083d7083e3a5c2cd8cf89b7b21646cc86011b7330fc5938db587ae107c6d4c5db1abb102c7014a739b52146c2948d991aba03345398ab1020629826d6c35f1a3232144f78d0e9abb36a430b8dad0f2235726d6cda91b32146c5988c491a320f5c2059293083e4d426d4c8591b32146c5988c4907ae107c74b859b1a1d369ea6a835e9b4b05a49114d9d820225726cccccb0a3633526c6c5d70baa340a175c2eb0f75362e2059045037a390a6c4c0d91b4127de50d89f68207107c0814d878c022ea26c1c29b053a136a1acd137192505ee0e984350e8618441ac834921ae05ec0ba8f6314161a540d68a0696cb2b0c6a38b649aff44d466a4b878c02180c5c34d75a09e562a6b3ca451a8e2f0a081c31d0d8a040a6b2c3c30636096a6afc40b1685218620f831d23dd0dde8cf886128890b6690d873b0e7e03c421d81d51aae45bc4bd876b062e17cc35b934724ea0ddc16c4d5d924622b26acc92313e5355e06a80c917c53546390876a9407097c895492d88124582318d20d0346184c21d892328c21e443184929881a24b2491c6131252248c06980c71242097c10249238c2624a46a4892304be24845014d4982f607aa4f9ca0913e5297e617831f17b927c652f89f094b3291452c4a5f94be146c539831d14c1280e82883fb140643226a2cd4f06462f0269ec37d2afd34e611c804f009655fa698d1d51c052e3e30883590e862e3a66bc32d19ad34a60d587431271335e1ef919a941f1a7450786010c32222c827880084b7413c12d4a6994f250c45344a57948e50c452b4c5f88525542420ca9129aa295212dd3dd04b5200654288471575033606691af18be335c0668337085e1e2c82388010b361ba2400c7dd1082166c19481871001335e420953698df28c40b48a689003462479546858d0a200262fc84113e528ee1158ef114760a1200dd4490bf6006a318c7830c621e1223bc477099d006e00d897a98b71a1c24a43179c220c5a626c6110ee6165a18ac32d22ee095418a4c478bb253525c7c30d077923be01588ef0d7a376a5adc71317612d4e3a1948c91c319844704549a44a1522586c61106b1210606683371082502a2a4c5490ded28ee020800d045622cc16d923b147519161148644944b0b5c37d86de81d7069407549fd90061abc3c586de908327f406683df07ba148c5128b311a1e32144208cae835f478c9f781ae8023007c00891ad110106be6d681ae95072ee46358ace94d718b49754a5388560a64a9986fb2a2e1b7a3fbc1d70fed28ee9c682da93ff08a4779907e8df70b5c33682d28b13444436a45658bb2175c6204301a94e48ca110d19f10c22642066c0cd153203340a8c52319a903460688a83170d034607c80fb16a503362b280cd261a2c34066856502a237345ad9537043e0a64152864b046a1b6c16a907105b203447c284a51b9a0d5c2bc830105fe382c7ca84971fa2465442a90f90441159606681510c2e1e4451d8b5a86f3184436986d9043e18ec88c40e38b7e35d2066c0cd161a53345ad80e3106e54dc2cd913b124a1592071c0cd161a185c0a8879116b61b745c885890236423439082bb0e3618442fb837906920d6421a8a5313fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc42ed8b0b15fe2bcc21084628de3260c444888b17ca1f5c57f8d4718b90d665cf835906e7176c593435993062224445889320961f5c42283592086362c59343598e862c2c6a38b5718c9045600280590c2e4d643c8913b022a260c5cf42098bb6535208ac00500b2224c422820911262114444904b000a0164301811506b108265c28ac5003a2de208acdc324a10016013800500b2117c066861317e233f430081ad123204541048d02800b00144f941ad964e2aa4a2c8bf0800b009c02c800506de2e7c301811517e2176420b94d511d20d7c3788d02800b009c19a8059173e0dcca6a8ca500b22e7c301802706e618644458b27139e31f497c83730f162b5497c83d90fae25d45868457298a32b40d680af000a435a6b0cc5d0a9a2bfa6accac51a8e2da24bad04f17e62b64a188975178d35166e58b68938f0f1c4e3405980b227ca181d54d060650ba69ec3cb215d203e1e7840f068605bc4074a5b945e351c52d405980b2184c4a3802697d702640a54b6b8bf6074c21c86110e862c3486b86f3053e0c1c4fd8a07035a12fc69e4b198f462bda57ac3df001129665a786c5177101664f9805916a5289e3c987ae8acf05f40bb82ff8212043401440598bae180c30c82ff00b2180c444904b08c344dc1af40599bfe009c17f80591112412c821818f0862074c2308349080a1d0c5868307140d118601382ff111201643018421209607f407984611126211456e85d70ace2f32460c24925722302230c43103a60a6406c846080b301646cc46298532036419790930df61b7c3578fa288c7101c4bf42ff80b218a417f846314b2289c3eb883d159e2e3400e8b80944f37ec3008d5888c7180c6fd860308c50bfe31482ff14b2361c6fd42ff804e10c431480590c2e180c89d8743161a1e4437986f51bf6222457a904b069209045138b132086063c50382ff060e10142e19416944f180c6fd8893108a222c3eb8889209629145138bdc95eb224c4228af51626108456e8af895eb224c422888b0fae222482585d71ace289e6c590428c53016430b85d7004e2fac51386290f220de450e8af51bf618045c38b6b16f62c645634af59116224c3eb884516ca2bd455f80e115812bd62058d470cba2d8a513c6170bae180c314879106f2289c30c437988720cbc14c923706f2170c01594770d7a035416a8771115208d438d836686f310e4197829906f2424c16a80d5046a2bd2513c6031112412c89b8893108a3264ab78c628cd710e414c83e127821af401583788c5310e4308832f05320a940908dcd144e50f491b821f0df608d410c82d51f0a015ca0886610cd63a0c7ec8fc5096e18a25f5c02700b2185c218832f053244ec58687910dea004c0868677073e44441a7823680b301645a9c51b17511f065b98bb90f822eba02cc05916a6175c6d3436fa7aa0dba5a9cbcf004d1bc619a842b16a609540d6810d061e0ffc868436f83a60cd414c80d906de0e7ca2b8a5303d60554115810d0de12f3e19a8d9696a7381c8db84be86df03641b74ad39a8e29145e744639112222c82587d7226e351202ccad300b2118c2eb851b17d5118ea368bb880b32b4c2eb805908c653545834463a8da2d0a02cc60315a6009c19a85d708c60164a6a861911161f5c6a24059a8da180c2eb8e230c32222c3eb8a45179e2c3422b8b5306920f6403d83071ac20162231c603004e175c70d8619111a1e9421586110f1649cc3c186f50e621cec2314e1b804e386c2eb94d5197d386e56a946d1c35388e30189ce9c37180c2eb861911161f5c6a38c909bff180c6fdc5d70c3137960ca84251b49376e8508b4f1b7b2d3485085d72b0253544458bcd28ca2f5256ac3d922352b4e0138ddb066a36f4444888b20961f5c82788852862379455e8ad30c0644dc9c48ad49bcb1d644268c6b270a24c43019137271235126edc335053210ac6de888b209e427ca188af906de48dc10c810d282205226dec5d70c3256046c34a19885e184489581a326b607543c5942b24e61e0c3ed873b143125e62eb8b8116e60f3c4f783430e1e2ebc4bc93e2973334d45cc4dad8a362cc26cec09305112f7e2fd865086e7174c6de411597be17ec686402793e6009c61f8027022a0dcc2e985d917bf19446864373822a009c5ef8d9d06e6184c216843d1a1a43346eb4373804e04541b98ba09b3b33f45cf86010c32222c827943108ca31f44918b271c72327e2cd8d0297bf109c0fa8bdf1b3a33fc308946d0aae36b25efc4271b3a5604a6a91c91116327c0c7904f0e862f7a6e5c9cf15892b966088d4715c936f632893589b5b2e5c67c8c9f0baa53525efd03d286231da013c9f30a3631245ef8dcb022a146c2eb80271a3242845988dbd1752166ca3089231b59372e294851b1b9603345304dcb8a3631245ef81150a36175c0138bfb1a320cec308842f1b7a2ea49ad912b020e355c6e5825e9b7b504cac094d5031e222c657904f0e8650c46de4dd79e2e1e0a6e5c095029537268e081ea817302e4a014dc7977222145a74dc5982a15345764dbda07a32126dccb6b0a9a2b1a6c4cd19110a2fea61dcc3b09b535860ec8c210009296644587d714b1357619e90469ab32d245228ac69a8b2c1c5228bd4846f08644bd82d705b60a74505823700cd34ee1ea91ba9a0b28fc5228a6494b32d3c5228ace9463) (q (ReplayFast.packedGroup 6 0x25e6a3f8da28c530f7c227436f8f162dba00dc2590bae009c00d836f103a17fc30c888d0f9e18a45448a7b033653544e38a4b152e25ce21d861509f918a62eb8629193253545c6462981b2483443395751b910dbe2eb881d0bfe186444587d71b5d0a5e3e28a3529da29ea00dc259052e18a41b7801b1082185450748418bae210200dc1d3053210bc3c58a6f003518a631489730bae17fc30c888b0fae0cb4a178dfe92e70cb4a17955f0bae17fc30c888b0fae2224825832d08ca518ca6a8d4b07c603cc52980af03ca2c1a314c027156e557c17d836f0bae37ec444888b20961f5c4b9913714110a5e12c8027052e18a44f985d70bfe186444687cf085e546456580d927aa0f0c0f5815f164a071c0cd8979170518a60138259052e175c30b86291c36262430a8e22931328b41e1942a8c530ceca178628916b2b046a38b628c53009c14b85d70bfe186444587d70c522006648854d168518a62eb85ff0c32222c28d9293166111962eb85ff0c32222c3eb8dc2852f175c55b846515960a5a232c6fd1312222c6fd8601190634545a68b2c84b3119412c8ad5153241b41978677021a004a12cc4650c52096454c80d91b420dd601392e084b318a423283490bae009c66f85ff0c32222444587d710de096451a8a6d1642118454b8a4b166a08a4906829b14ae0da454d818125dd09662eb85ff0c32222c43787d71112288c12c8b3504520a6c1ba8cd916422c4a3e0c349086a0f6c3e0437586921c8c45a838884b3288c2eb85ff0c32222c43787d7111210d4013880116422b8c3918b910db21b4c1ba92dd00ce0f6ca02910d265a09648e24ae3971211846154a23869210d430b8a2303aa49d44ad87911bd1295e82787d71c5d288e2eb8c2f138711845c648b5830205e41b48921258d2006571846115851f069eb82410e820944886462988ca0d2421a83d90c5222d40e995191c92101414d88010f82295249dc4350692074c202829b24ea0f64724893b20f240f403d910c916b11941ec8629116a50ac1ec85d70bfe186444583491576265c51f47c18bae118453b462988ca009c45a8ab688cb175c01384650f82270c54c93d50c51270e21a8bcf062a2adc07985ff0c322224445904b209e352c4e18615122e283e48c8a0e93870cb40e9829914ae270c3c5801b0dea4afa3e0c4650bae009c3e0881d0bfe186444587d71c5a175c2ff861911161f5c444904b144603cc0878d4b16c9288e1528a228f83119401387c118de557c7134c6f8bae17fc30c888b0fae0cb4637942f1b96146c5404c6f865a50bc2eb85ff0c3222248258299065a10d45a98d4b01e60c3c52982551373086433b89a9869e0e7a3e0cab70f8217f44a382fa8f8326a46fd4465804e1f0423289b90c2e291c1ea8a7a94d30354064880186d248323e0c02708ca1f0454c8617148d1f060138c6f0f82175c2ff86191116413c5348917100129a60138c6f0bfe1864445904f27c2295c2308a688f83175c2ff8619111a1f3c06c93d51c0e07ac0af8b25038e063c90687c098df185c55b8a4781b2381c2d044658bae009c2328c6f0bfe186444587d7148e389c716ca351a8e29ea713c6150c2e386c711c5570b41386e2eb85ff0c32222c3eb8dff950a372e2a688ff148136be6d78c68948f291c6e58c689643073429d943303c205ac5904dcb8bae17fc30c888b0fae36be2a68b12944f289c0454c6f956e2074523c43506765032232c4651b4d28b62ff8619111a1f3c44587d718de28b46a38a4698df11846378b2488cb175c2ff861911161f5c6d784649b872b3c6a38b729b5f175c2ff861908c2222c3eb8dc49b4f369c17d8dfa9b4f222c3eb85d70a362cb46a38c829b2f1a444c94d8b883a485a668c829242d32b61a483db04520e0c7b893d69403280408987b6993f17fc5e3c41f12192e5e1ff8386852f32e4a6a8bb481eb146c689409f852e03d404f4b6fa2861682590c55907d6138a56cc19b0e6e15fa565c42d01b24e3c552c1eb0b7a4dc4882912a949f2f044428c589473221460249ff845227fca9e838a9447004c5ee4a219a462cec8508c0494132b2c6a38b6e93e31c144d646f1a8d61bc240ec51b19a11bc68e0944689df023c0a244658a3636e2230c42728c5117e3008a22804f009c4f941158a8654aa02cc409080e2f1a013c02708be1bc408a805908ca0f5c40e93d508c210242038bd1168e2f1ca6a84ef0baa2fb2230c983088620ec8258b9f0c06118240ec0590de211944c18b9f0c0620724c1c41d08422de2232c6f1022a01644c193d517e210242328b9f0c06108448685d5193d260e0028a20903b27c42b28cfe8de3001402c8cca8cd73c34a6a8c92822b045402c866b1472148c590466b80b20454066866b0de206f44c194610bb62824546881d1549260e5278523172d19ae002811500b20dce5498523198506f620585db0c06108430c8e03037a472208ac05906e6009c02c8005022a043c1ad866b1b321bc467e817b12eb180448646f18812102c56c466b804e045421b810f262e06a40d18299065e086418782d304c20512231c17b08850d6620e8564822b009c02c800506b204545cf800500b2180c23189830bb62c2c57f8ad9084210244bf44639112412c89b8ca4822b009c02c8005087204541ac8299065e0de43358a1d1b5e10141a08b9f0c06) (ReplayFast.packedGroup 6 0x128c68390b50bfe291c686888b209e1f5c6358a4f199628c4ab28bf094a70eb49064a4f869208a452b4a47a6b2009c00d89ff9a0e42d444587d713fd290e85a8a3d9112412c5cf94b7199528ee5d094b7199928d663294b71ab128c61eb912c8947009c00d84a314620f641a49359216a222c6868997164d28c69ac80270036128c85a888b0fae4d6450489ff9a8e31f2251d3591a122c8c67d8b4d0c0218642518c7a93e327c44ff42c997221c8c3598385059243a2516c4250e6e23ea513c8ff194d288e47f8ba09207240c3ea4a21951a02d45e84a0f97e6513c5554a09965223fc57949fd87a2101c21f49bd901a4742499c87d0b052456826892c91c70f448dd44e189d21384471490390ea41ca45ec3370e210fa63ea83e90fb122d64c983ff1ec5214662583f714f120760b488bc8a3728741f08f4a89bf066c0cb8b7689a7180c6f243eb90660aac48143e990e2073426f410387960e7207ac3211575006e07a810310b2006a17dca5f295903f61ed93768037009c00d80f5020603f42eb82fb07d20f5c30c8893108a30142048e4317690fa621e93d50f89040e00d85d7004e20741f483eb0c2a040c2ff86191116224c8278845110a21841eb84470646413c55d8615128e293a081c4090bae014c4a381031a2a31543008bc68207040c28d8c4487d7175c1f585ff0c322224445904b209e52dc6e343eb8812175c17d890d0842146c5d243e9903a03d400d85d7004e214430a88b507d22f044a389f287d3175c2ff8619083e222c1eb8565121a34c45fe83eb07d234d42698e5d103d22d60298c0717ee1034300955f137a2432428c5d710a217fc30c8889209652dc28d8b4890a3301c5a582fb13ad207607a80270c2e291c4f940fd903a006a07acdad01fa009c07a88d311161f5c522851b17f5200621d8933258d096620e8851266d03f6013801b01fa03d440085d70bfe18644498845111621bc3eb8889105222d40ea8259122a2bb4a60906d0682362c583491583aa102c8298b2112264cdc0af89150fda41b45484915989e308c39188c9869208a41c442598bae17fc30c888b0fae37146d68893108a222c3eb840b20a6351c99b8a8504b2318a45ac0f5103b175c2ff86191112412ca5b8b52900317fc20f85d71b8236b23f6c43b03aa0a6491b832f021e41b496387ed061d1f6e1a492750f810966087801281fb009c00d80f50bae17fc30c8889209652dc21e86170f2209645a981d5087603c490d86910fb60a644c980fc8fb7006c21e86170f22009c07a85d70bfe18644458889209652dc12c8b53243603c434881d50fae4d847088745053a435c4004259887a185c3c880f50bae17fc30c8889209652dc449884511161f5c4938b5303aa10ec078921b0d221f6c40e82991326175c2ff861911164a4c12c481d9c223714611829d1669200e20f8adc8fb7175c2068c9e8e7308a417446959c221bdc34a948c8d73185421d91908ae337d4294c29b21ae23aa271c55706e903fe1ec92f081fb222c3eb8800803714a400d802701fa03fc40e88410bae17fc30c888b0fae138c5ee455986920f6c71544e3948a2c4a1d3c15f0e460dbe1ed940481ff03f400d802701fe115401386171c620dbc2ff8027074e175c30c888b0fae34121d3c61503aa10bcaaf8f61241a4dc408383a72aea382c6f084658fb625e21d3cf61020e1b94906955f0c2a07541a483d9166a0da46108de10fb64fb439c862f0d7204942b890c486df009c30b84551c62288207fc0fd0036009c07f83a70c2e0dba1d3c9c7074d0026217833112de00221d3c5d70bfe1864445904f074e28246ed8bb8874f175c2ff86191116413c3eb83a7148a221428d8b32874f2b7c6de8c0c852f1e2c8a1837481fb006c07e82971b310ca6a6d8d1e852f27cc07f81630bae17fc30c888b209e146c6c44163885e074c3c59449288e42cc9d3942b0dc6489497e8781080a0e9c9bf40ff804e03d207ec01b0bae009c07e8ab701da0a5c2ff86191112222c3eb886f209e296c4428a4514821e2c07f86150aae061c1948a3d1b263b046c8853b09c6156207fc5d7004e2adc2ff861911161f5c52d8a45209e22145208a4308c250bc1988a3081fb006c2eb802701fa03fc2eb802708aa058c2ff861911161f5c8278a231005115630a843b26e248347b081d52a9a50ac3ed8e9c82c7146c4fe40fd8036175c01380fd01ff337c2ff861911161f5c6b38b1281fb006c01384651b4e175c2ff8619145a28d444687a51116208c3eb8aed066a11541e188c9141e03f455e88b5157e203c4d68ac90e0a17cca1340fd8bfe186444687cf1112412c30b819729aa352c59281c9122a2bbc07f80fd005e16940b184a5144d23266d385ff0bae18643c58a2d146a2bb419a84551112412c56786171a9603cc46486f30dea0e642d04a358bae11845674a2d8bae17fc30c888b0fae29146a38bcc94472b4c6a3893118d511960138da70bae11942ff861911161f5c12c85d71b7a2b4a507cdb929aa2c02504cabd110a2b424fecbf71a2a428459648039116096682787d7100250c457c401b84b2006c4018d9893db43dc6d14803804e185c7188802938f009c420c6171c61200e66b8027249e21040ea842f10061e2caa689898b76486a401c027249e21044f683370c2a10bc1ef8229147646a440186df13fa))) (q (ReplayFast.packedGroup 6 0x2f4442289af17b63062043c16301c20484043875900b20d5c00d8173164d0a5e39b819b0bfe4104518883b035b16ac8304173833617fc4698889111a21d43e787a50e6e0f3c4d6907320de160c3a9857f0392059c02f864f096214f4045871711621ed20b1c0e10046027c004801b19262bfc20588d311262114074c3d708c5038604f80090036009c0b14023813e002400d802701c2263c074802314862b12011c5db11a653544498023170903a66498aff037a2de2070ca4f1645027e02c8297010f006c07080871556148c67f40878c2e009c07089870036002402c81ad01d20d7c2ec90b5112621144938a930bb242d444687cf1126211449389b30f4a222443a88290336076c2ff83570e6e0f3c83789ad0e1a15fc2c18753073a072466285b90a7e017c33e80871b4205cc05787c7023a1e4c04f824481d3006c07081ad0c2e009c4c3805900124d6485a88891116224c82587d7209e21141ac8f61241a23acaba801501d20fcc1b985ff124e2a4c585945918d641641ba8bd687e74d646538c9315fe453cac3884d0d7a1c147068a20835b016430b80271c62185c01380e1130e0164004801b26b242d4445888d0fae1e941f981ad1652283c1ef833713e106b600d8b27003601640708617004e261c9ac90b51116413c82c870518d61af43eb906702be213405785ff1c1a06b21f9d359216a222c82787d70bfe329c57f8a8d28b221348338c6b20b22f44057815f06eb1af43828e0c86e72ca400e8ccc86b319ac4c78a3b2086249c5bc420988ca0a8a070c0e1138e0162070c1210012006c01380e102c608241e7819b26b242d44498845111a1e943e7888910ea20a42ff81c7039200bc4d682590e6e33342c18753073a1c2c5004209803600249ac80e1004e01640b18209216a222c82787d70bfe329c6498aff229e0f5c6d48a310c6255943f68bd0841342d4444904b0bfe28ec335840d130624320b1cca11646331c1e7841d146a36a2070d24f00b30164013816313fe11740ed8009003608245838c7d068603841b9420988ba245c3c581b309a5016600d816300b2009c4ff845d001217fc1f9820918ba0d6463f4209944e0d0c070405993fe082430a80588413009c0b189ff08ba002400d866d0aae54e4513416386ea058c42c86150012006c01384e3143a08242ff855918ba2bcc632841d1b5115662ff897906861564070c41d01c2334441d4559939e2c2a104ca3d1645058e1ba820902c6006c0048027143a15644c78a2318ba2da4521ca2d0b565352511ca2313061dd456e8b79146f20ec1a18cd094472e14a9c8c928ab332845cd8c7b198e0654301840713ed0826004802700360822269c98f1eb5082626985ff1a8a08242ac94e912f3273c57f420998ba0824579455982d254e457f44d3948e2c8a1bac009004e134c2ac920d11d60dd245dc737117517d615192e912f10dd67b086150876002401383750bea28267448af112f2136a2acc0090036009c9ac81210ab217fc85a88891116223441488750fae413c3e787a51412351c62e8c7f033641bc39b83cf135a31ac0e48167073a160c3a98655140312c44f9c06b1c6d263e0cd819716f119b662e8b69188e31fa335c66b1709134e2698009004e06cc00d8a230bfe155c0cb83750bea076c9c781ef0dca057c7a9893129d22c1a269c0090036009c9ac84d3216a222c3eb8d5929aa3582269cd0919422c8c5cd84d318f51566684898f1645128e90688331ec2068425f8d491241117e0e9839f069e2802004c00913e50fce63288ff1999002600484a307d60dd202cc91906e9002600480590946074c00d802708be15645cf8d070cda41b41f985d528ea2fb4289c40922890fce0cb8603039e1864a3182c111120fcc2108875198a14ec8ab92f50a26330a336ca43209622246c690b488bf002402c84a30036117c3368b85174210344748b988cdb006c02c845f004e0024251866d1a6a28dca3183e3084233344748cc48cdb34244eb8cc6801301641ec942b00362e7c00d805907b219b452b8889209623c421385ff001230fa52bca57216919b600d80271a0d016600d8059173d0c5621a87871ada0f0202cc0270036128c18a866d1a0e0164a23815f14b64c2c1b94a5b87aa0f5c6324059804e006c25183150cda341c0cb85ff27aa366452d805913ed296e1eb8d98948752dc61388f08cdb0c54251816313e50c56251801b004e0c54683866d004e006c2518d0714860c56511831514af17646864315a16a222c8278889209617fc2ab946308c2352c1f180f3062a31041ee8008862b1d8447f8931062a3042511cd09173625a463d466d8bb23c3c786877518fd155e5118b688947006c01384a30aae27fc59384351a0e234c44587d70cda511459a834903aa340c1ed82c88cdb332c59a878b2a9a0f6490d86b70e820b341208d510cda3bca4ffc01b004e2c9c2ed89fe947b31ec4e78a358c0233ea2abc4a30036155c9cb8b270036009c5278a3d11a5155e00d8b270036009c2ed8557149e42d4444888b20961f5c6a38a34949f331c0de8b9a8aaf176c25184350036009c3c58a47216a2224445904b0fae35646a3946308c2352c1f18ae501e650cc63c8c770aae17cc1fb85c9284e1dbc53f87190e3e004c19a95292922326a523cb9b0c06273c63d44a380362c9c9ac80270036) (q (ReplayFast.packedGroup 6 0x22cc50585c50c224e4a3b6c7190c622fe405d8339002608a41528121075e22643b88a05115e23cc9dd85bd0b8602bc06a8c1f030a00644598717050632cc3b481951e923d1c73287f91ec63d523b4cc971c3e1da238bc0bb0672004c11482890132169a1d7c0bb0672004c11486310da61b6438b876d0366307c308863b12960e244bd83f906960ebc659936305111db62d08f5701761b6436980130c76252c022897b0e8e3d4438fc6a50b4d19163228c1f1e951c5e3188195197518c600980bb086a18c43ed85c98b8617243e389988c63004c21a80bb05de18c420187da8c6310d405d90d700561af49e0863085df0ce405d423f9a4216ec163842718590876aba872a802702ec37e871f0e2e332438c8b110bca4b4c6338013192e0d0c38c8b1101760cbc14c843919a6351c11f82ef0faa087466e8be505a6355c5c547178e3e1c6400992d30e2e323c38f843901760cbc14c876d021e4b1c187818f04763e823b6c343083a1c7c21c92d301760cbc14c8add0eda2f9441d471781760cbc14c8c61160a328c2f2871707da387c11f81d5021e4d1410e88011aae0b4a009c01301751de62a190f50b2d1db65ce871715991c7e6708d0b18ae323c20f87170e3d1da658292db19451d4637b89ec8c9f193c68b471f967e1c669ea80ba8de71e8c25e42ef83360bba070c2f901c11bbe25e835c835b05a40e381ad004502ee05d8ce1067a50ba373c77329520d9a177c16920de1cdc3028087035b06b43e542a187ca1eb20f1c195079e53c20c9c5f716ae0f6c33e82a10ee102ee05d8c090812064c65d82ef03c51906204865d107e1f3c471462b883a102421f871f10790bbe68b8609046b10744bf41938176064c0f1d55f176d064e6048193063602ec68b860908120f5caad83d7084234843a18e4313ee20ec0c7904b11ba1e6a0ccc6f30eda1b4436b871906ce19020c9c421046a342c05d8c0908120f5c21f883b209623c4690823d0e861ed464740bb817632ec6048c5705261b9c20f8409046a342c1e68193176e0754a1d8615167e24b441d883d107e20a43eb88050e3e1f3c9188c8f1a3a2e448a194730d7a1b443bc94431a4202bc880863b09ae24e43e0825e83270f3486c892c81771fb45db8c570dce302411a8d0b10b218541eb892d01760dac3b440bb967e0f5c496883d0fae48c468e8d291a4220fc3d287cf107620340e68615071a0a4c20f8409143e323c0b482a911c6345c0f180bb0162063c0cc819306824b1c18a87970f3e03cc39887fb23a20bbc8ef86ed0dde18ac3a847ed9812315c373841f249642e462b471f839a1c7a3e0c5f70e46060423f92c88ef341bc90b815f068211623b4c5f70c2a075486b8e290ba248340d581a10a9e2e441488709069220f4402856108b11c7e0b4834303c50a8621c872105411bce6be876d0ed21c7c37a8640893b185436886d70cfa127490d83670ec64b72324c6d105450dae9b0894c86bb140c282847f09ae00a2154c7d7298a077c2d7835c847b08f436886d7174e18ec38d894a847b17dc3b88d7d13b21c8437a864883c7208c3eb81e303be0dac1b685af056e0aa411e42a18e361e4c1b3910d0542095c1204401a5ba0d9a053d4730bee1bcc37a863506ce0e640c6854523461de40538577080213da3c9c5f70c6a0a84166467d8da21b5c16645bb87ae4c2a183c405060e0f0211ac5bb197610746048235176e10f45fc885913a62cfa2ddc235087a30245db840907ae216459f85e50b76291408787d9258e1f3c0c7802329e2071c64783a71a3908d611a8421181232ec20489cb1a2d08d611a842109ba302468b8c8f08120f5c221914513a620ec6908b3f20962dac89a8c56846b10f41ab867d07c2101c1e88421039e1f042f281691a8e36c43ea904b0f2608d465d47c78c6a1e0a3e0c67d080e0f4421084431076412c583915d1a2d1e4e86e913717a519f633e83d10f261d0c3dac421080e110c41d904b1a2e18244fb81fd031e03cc199879b886223022fdc5fb284234e23c9c7751a411c5e2f28d628cfb315c33e86e7863a302233ec42121b227f2327cded0c9d11261fc83b387fe0d34a8e42a7922a44d211ac5e5017e53143ec882508920f141a1836b054e28ca10fc29905aa424c21c9237046a22a437a86f3043e170c1d94237a44a1e1a009c439065e0a64009810d0cee26a4888823704ae1bd437342eb85d63fda318c3390c6119b631d894a8cd70f344a7464f9c86110c20f8b5c8c631f041a4829d27b5084e29d88568423084410988308b77315c4038ce08b7317b43c7861e8b0f028408f455b8a76156a2acc79b0015155e5788da28a7f1e143c193610d22384429f8744856b161c15a453f8b0e51c222aca1908a914f63098a028a372164497436186c220c20a7c1ef02ea053a0b9c5e302e50b6621d80f1243607549c0821f05b216ea271c32f2125134e166878688cb0d241c443f38bca52521bad0ef23ba37ba1b9c69321ca0c4a1acc1b312f905ce18e841f25e5058e1d88e2481c306cc28d4087878e008e40e8d46801301644e3801b164e038402c8009004e008c04f801b010e483430a843b26e206d47b087c50bfe07544698893108a0074549945917ae26bc8d640e18046185421d809f0036021c9b8920d004e1f142ff81d500b200246498aff151a102c46994591126) (ReplayFast.packedGroup 6 0x20fc42188050f9e20e42cb8b37233e16d42db860115b610241498831068210149068e29031e068c0d481c7097a057c22c85048b2f185421d81d5172251cc880866d0b361b4426b8181142e18ec2cb437986ee1c5c1bc471986923d8a1bcd41f087a185c3c880f124361a4421d81d5116a107c32783790aca17fc59d4717887a185c349c79112490dde0048377083e0f9c349437786ee1c242fb840b0bb6073430a843b083e07541dd86710d2616d43008bff297a110c057883b107a1f5c402904502be19b438b831d052620c41a0840508b235e238bd2b517e919b62fb866c86ef10f430b87910816176c20f837722760f9c4864377887a185c3c8921b01e21a4492c843d0c2e1e4407886150876107c0ea831706ee1a745ff86fd9826343a1bbc41f06ee180495a8d108413128c1be861508764dc4906957520ca3d8469a8c0b0412267a369c09302951a7620f86010d27176c6e0467181ba1b74502466d8e462e442a184f7219d0c5e88084d5062d0de659e85ff06f21fac5a1464f863a2b7a1f3c5ff07cd18c618e8c0c85fb042c49084bd05f90dde1bb8d1e87770f6c1dd42218c0208822cbc88104be165c2a5892085c318c41708a768c630b841d7c52318910b861708a850c620b841d7885915f1071630981d528a64404a3981c4875f102c1d78bdb131a210c41c88d28c8b1cdcac7463185c218c4543840d0bb2107c4ba8a808c630b8419086311126211488486448c630b84190841f087a19142ec90b50c621f12322c523190d18c62918c87110614ac640859b18d917162ec85db15f50b8617081d50876185435c920d1ec237d459a80a911d6170e8ff85f7004d15c6a668361225e102451745498a462cc2288c61716dd14263008b30880701048e642e185c2100c28480cd00a617fc20f8565019a014c2ff80091ae61a7407a8a308a13142420f8549063a144453045498bb2220c69a8aad0a2318042b2450992e2107c5588601121a34d434e440385c2100c20f8509131a17fc20694cd121914266a78403081a533420f8445108620e4441843d299a42d43e2861303aa009c21d8f611bea02a48808aad0c02425a201d4cd083e2904558840b0c0203d489742e188060c8420f86170a12261c2ff851103b60c842ff8a310a4617541704509804e07c49bc4403883e100c30b8509130e17fc2918565166514260ea80270c2610ec7b08df5015244042918b33110e2caa236c5712419100e20585db0642107c222883d107e1f5c3e79495241a063c1eb9198875f176c3d4852317910de68fd9331225d0d862ed956085c3344469a8b3285bf1bac8e841f7839e065416f81f705c60b84415420983aa34fc1048404862310844fc42f98686108c763850885df179c46a42d98e1e1d3c45b88b910ea413c23642d5884e4f92165cf09062102ee19e80ba81c3489431690aa8177338464780bb0026349205dc33907a2038405d955f0636111c41e904f27920b2c3f58d1c8597111c41e904f0fae20ec3ab84071812315c59f841f0526073482c836120cd038619983d1080e038213bc503221e11f44854253936a20f205dc33d0175090603a9107091502ee19c801306c602ec3c88fe0801f003c697418d812a023c01440e198ae193c5db40bb86721b94009c0bb0026559c05d801301ba1b7450280bb0026423406e86dd05de0b6c3388ef505360a7407086150876138c120818d19662f2c29e89f5241a06841f08ef1051a02642d24241a8be1cb42a486f91b4505060a990a281c302ec00980dd0dba281496980bb002620dc36e80dd211a0ce477a947705b60ffc1fd829d045a05041f08241031a038415d86110f0e2d046598693051a02648f887bf19e9090606e84e328be1cb42a486f925061e1a0a0c0bb0026037436e833905b608b477a829b053a0fec1ff908d09c60b34120818d04a24a641e0827709160502120c72d25060daa11fc0d51bb1045609d8f608027004c11f80bb05b2045211fc0bb0026045411f843b0c2a0ce41148f61241a4dc41208a05115e0b5432182191b060e243b2918e84833d840838615067208a436986d90ec61d9c26d918f1d122484336863b012625eca7b8da2847f075421987da822b045437e80ba822b004c318811501760cbc14c843906f22fe40d982f9047e36546e88e13135508fe0d98976822b02ec0098631022a4f545fc833904a6090411f4253a7020ce4114876f0ed622bc47985bd0b861c6c93a87850f061a4403342418176004c08a93d522864e0436983af0e3609042d086251e264b9438b41158c622fe405d833900261c6408a823f84522e2c5668b9d16fe387c00e8e9725b620f45d680af0fae1c8c83f891307fe1fca08ac0bb0672004c11484030e462e4408a838907fe0d341a5907f12f6481c10c8253011a0a2435285a4822b02ec19c801308062e4435e802b0e461c643188bf90452057c0c081790b8a0dc408a80c905960864202808d0efa1dec3bb91a312f6094c144868d0d4a08fca338779002a1f3449e87d7185a30f44898aea847f2fe411f41158026057c05d833917221af401585f320fe360c08a823e8b8b2e44391833913d64f5c10c834d011a25ec129940688071c643188bf901760ce400982290eda1d8c9e8871b0e42281447982d5015e035420187691c020654322837f0b8a1c7c38b45c584a6)))) (q (q (ReplayFast.packedGroup 6 0xebc0808b270bae27021d7cb31226a040482589c1107617544308b3711ca2b7a1d3c23f01d204cc1bc8b130bb60cee213833a847f00145da800502660de430b823f0f222e345678bb922762e0400e88431072361c84b423f800a03a40998379004e08fc4728b8d083e2ebc95a8ace847f0c5c5c6823f0b360e265c9851f175108fe11f8bae86f3507c004433b92ba040466a4317971a0c745a7413381d200140994297a33e3362119d51314a904ce3e2823316fa0a5c18b8b37156604cc66c4317852e109c30187c5019a0bec18b857115310c5e2ea94b8852f1f1406682fb175e2e3411fc9db159d08ce3e280cd05f634d41198603047e17545598cd92296300211fc603297228c454c42338c2e1f1406682fb278642cc057833f171a2d3c1eb89dd1f2e1af4a3e419f881a108430185d90c321cbc6d48d65111505fe0cf8a2c81d3305400280e902fe027c5af941f0466027c30b8c590bee1e2c3288b6e82ff00240d4817f16be3164119c5d92b0253544458c2306920f644cb8aec82ff06a40bf898d1ae6499c2ff823302be1864444888b209621bc827823f06320a5c119946307c60c5c382893a862f41d43af8c50852f30942ad8c1c847f2d842ad8b5882ff2d7c30b823f02fe0a5c4c382f5184624ac38283170bb229e42918c4a862f180c30c946311160f8c827875f18b10bd60cb8a42852f2df411fcb5f0c06185c11994d50c32308c444904b047e261c47883e3052e23a462742978c2e21444c3423f83a62eac58692e9217508ce2ec85d518a106a6217878b275503a600281a90012507c61780e916bd089e30b8232843b3f1411382291f0903a60de8aec800b0014074821d182a11b4617421d800a06a20f2c3770ba106a61d78a7680b3185421d9371097a0cf40a54005800a0164002823f052e3d84906818f283e185433481e506760b4c57c843b089a0f0c0838617192232340d488d3245e17c410e888b02be0dac1b487d7209e0ba423f83790e5215da169c0dd06763d84083843b0da614f20f2c23f0c2a19a414b941f000a2be40f28316843b17c490686150876087474482d309aa1d4431c82f4862f176c30b8c91191a42d40d489a5111507960028297047e507c30a866915f248340c78f61020e10eca30853d0bb632146488c63179a18041e78619245e0794445815f0be2150c23f904f0ffe15da169c615087617c41bb8e88857b383c6d142bba69a0a1214bc005150a00145de423f800a03a463441a995f206a464842218c2e14a42ff89ba84130af49518da2800b10ec07480051aba08241108617074e1e44119c009211a1c8c2d042219ec2041c30a843b004e24946ab83f10a7a19a419d8233047e0b4c36d83ff0576368c9b082210302158c1c442218e4e0e24021814a841310ec6ae829700123d84083920d0c2a10ec0ea82090442165c5c8864921ad0886004920d1ec2185c3c880f1062e03840d082fd2149082614b820900123d84083920d0c2a10ec0ea82210bee165c1a4836b0342188c98c45978bee4dc40ea95751d1238a4705420990b23d84083843b0c2a4dc41044297852e11b621d8d5c852f0eec01389230c2e0a5c2cb8791062d0a5e21d8a8f162611b45ec8c95052e333a1f8c617004e19c434943178c2a10ec0ea80f124360c5c1f8446d97ba180430c888b0fae48c466c42219626088467143778b960dda110ccd5044233621c3c3df070d115656c8b06852f0f3c14b4379909a31ac057865e800b0de430a843b03aa0014066846c86ef17c44d18576800b0ddc30a843b03aa11547b0920d0d7237d45d580a911d60014880864508b210ec0ea86b9175618548e3920d0bfa170c2258dcf20c603842c98da28c8b10ec9d545fd945e298c71c8a668b8753345328a91157628fc5578293082e108c3ab81cd0c0218644449249111516de34a86b7175514a6a9394590a91141e2918d1888b3148c2a48d0f1c7234621bbc615087607547b08377241a4dc435c91ad175606d21bcc6150876075430b8f61241a4dc435c8df5235a0de405482fb2786435c2e181b4874f10ec0ea898901e10de6066852886ef0014170c5f903de23b48644297882a48c4a7887d7031e222c89585fd233d054e4958e8881d303a460a80e900b20ddc30a80e905c210f40ea861715f250ec80687eb0bf248343c8829702a603c490d869126c2379c37b4297887a185c3c8829686ef03a434e8c8486df0f343224297887a22b20f2cc85044232220d4cc8d29de3222074c2e103520024a0f8aed0bb6102c14b837906ee222c44987d7108a079482280af02be0dbc07486dd04520b6c4558d6a81d317dc30a81d501d20dac86b920d1c52068498c436f8e460dbc0744379852e102c21e86170f220e9c1bb888b0fae413c8228379112e313a1d3c0f124361a4430a85db03aa17c4708922506ee1ad4a38888b0fae0794057855d0a0d0de60b58c50852f0eec1bc8597189e0a5c3eb944486f30eec21d8613087a075430b879101e20c5c1bc8e39189d0de66288c25083a4ad21bbc5db0c32234c3008c44852f176c41e888b2b06007460d41a985c200241bb8379035219c41eb85f7283e18540ea864f088e20fc3e7829721ae0dac9068e29031e06842e881c7074e153a14bcb07052e2cea0d4c377283e0de4338864f0e1217dc21d841f03aa0f5c4a1883b107a) (q (ReplayFast.packedGroup 6 0x10e42a8802716fa045c131824916ae0f6c81f8741004a3e141188f0904b5045e1ab8017162e12948a184390aa2009c0128f850462098c1248b5707b640fc08b87410595098e02981b304b33d6c12bc19b032e2e02113c027074e0d5c00b861703521e441138193036604cc39189e506ee16942a884a508ea3d340128f4504e209d417a8f4a844f185c0d4879102662e4436886bd28e61c8c1ab80170872009c01582270cfa435c38e86e7053e019c12b8a0721160c4a113c357002e185c0d48791026651cc39186e7074e279401381b31ebe10e469a85a5044e098c12c826d062608cc11080f3032e53341604263812e0fc212cc22702660e9c30b85a508ea0d5c00b81a90f2251cc39186e704b211d4a3d84ce84b304cc69a802706ae005c1898289267e47341bd94f4844f0e9c30b85a506ae005c0d48791026651cc3918b910dce279401381b31ebe1af401586d10bfe10e469a91db07e2089c1d58067069a384c1c2829f04c6039c1898e1701e6533430c88891126412c41488451a96292c12c8a4887e30244014829f09ae4afc89e43ab851a089c125806700520a7c70943a786ae005c30b823d29c21e421bbc197046504ce1ab801706fa4b8411e8b1725c20d5c00b8377064a04ca1bec357002e185ca70879106f308f42d04377894a15e416e824b092e3e5488a8fd0852b0a5444543618b7e4fe2184c17b1d2d0bd67ab874d1ea10b26687816b1661096e1ab80251f0a09cc13891b3049b3a0c11fc25b1f6d009e1ab8017047e3d84013857904990a8e35286a700cd093621b81d5049a03c212dc1c11e5d093690d83090dea264a11fc009241a0d5c00b861703521e440c98615004e15e421b957511d63d8408980150b4217c4391837720f5089e12686a50519009e01381a986ae538400b413388b22aec5598e39147d04be1978299291101f603e8208804f009c1ab955f002d009e1ab80170f8a185c01387910c2610dc6eb402786ae005c11e802681470df40f540178266005c0748005001215e40978427032e11842d585d90bb623ec398822708520f641b0903d291a5014292807b0362007c0eb8e0b01461c8c21485b70f0e171c5a18da12a964bf427f8b1681470f641a481a90ba64cc493380a2844f04bc23085db0bb20b9caa48d3505ea2c22097c2e72a9208fc2ec90b5025e0d2444583d9132e002482782271ae62b3a113cacf069217648df870529922d3a097c5790366096c0048d730af206cc2ec90b5111a1e943e7888b209e1f5c4448875105217fc5c08acf03360f3c113884d039204bc211819b079e1cdc90b906f0392160c3a983e5005e39043b0422783360f3c113425b9a6a2d3c2ec90b51116413c3eb8b81159e2a0c0cd83cf2aca089a11fc2e72a922ee2113cf5b1e96112c7a440a383e6267c31f80a2835310bc2fb878b0b921dbc2db867d0f01005e09980e9000a005c113823f0352096c23081bd2a45096e20f83f1216a224c4228379159e2ee418d825a847f06a455389c2844f005c0998579044d06a63ee8008802f04cc0748005002e08fc0d4425d9982147c66a41a9835217642ed83f1154e2b843188427288252da0d4c461035108fe11f8d35084e23c4825888910761184a4e85d919b62184601423f835234d411f41a9862e42d4449884516362e3200bc005035204cc2bc80e905460b241a48435002e0cfc1ed825d05cd005e1648427002e23c4825888911a6193c58942c98af206cc164833f05ce154409084270bfe15e430b800908c2065c47884dd0b561f942d290bd094a11d404c857d1e9a3994176c05f0aa90b9e2bc92e0859315e40d98461032e176c7a4864f05ea2bf2151c005035204cc2bc80e9062e0ffc1a48435002e0cfc1ed82a304bb17cc5c8872323b614541c2825d279e0ee410a86350cfa0bb416490d6854717fc1d386191116224c3eb884512862d145c492311585005e21a83490af2185c2d08dab0be62e4486b86b31bc20a8c77b8017003e06c450d86350cfa0b9c1d582c887ff03a400283170c2e04cc2bc81b308ae048400483ff09ba3d242d085a50aa21c8c252847501323d5c7a68e650cb600946e98f4504ba3d1a22bc57903660c5c19f8f4907ff17fc0cd84df1b6a2b021b0c15f084e17fc2bc8461032e16ac70288fb07861cc499694b5221906a609985791081006e26e801a826700140748133176a00240d485db084e25740808d12835306a41b08052835306a41b0d41f167506a64f28510826704cc0d4836101d2009ca0f83ff084e11b408085d92392063c22b8a7288db17645a843ff804e184433483ff0bb62d0a1ffc0270c2219a421391c912ba53540c7810108ae32c21b0c13301d200141b0431f863e47421b0cb7d06c2009c308866907fd0d862ec842706c225721ffc4270c060ffc0fe904b1112467c68f41a982660014927846d035229545dc8acf1c722ebc2cd852b172511b60668b4f17be34d45dc8ba9082e18044748bae84b7103444588931316096a1ffc10101ee2ac21f8c5d90bb62b421d7c147279a052a1d3c5db0baa2b221bcc41f088a44246af436190320cee0808aae847f17642ea8bb0833f037416d413381d208fc0998379074e0cec2138603075e176c1b089c1063a040468c819f17f50ebe2b28b42867703a467185d906750e9e11f80e902660de41d381bd1662) (ReplayFast.packedGroup 6 0x57c00d8357170e0a5c44687cf038e063ca7482e702a208cc181c35f04b740340e9830302aa0d448858ba70dae539a119c01b19b2096c3f0919e82a3006c66f412b813e05440958233080e180c21081bd121a1524a66412b825608cc00d8775060f2df43e2412ba88e057c119840707aa180c210832f121a1f442ea812b1565054600d815105db0bb45618b87139d0bb600d8603139e2c4a0a8c01b02a22e3212ac4df0f89054604f801b288e057c00490b303a617dc1ea825502a21f142a1952b1b1e407a0a8c603164a065c3e587cf209621d44468d4b216a16ac0a8857d0a1e2a5212ac09f0036511c0af860329d200243ee81d30bee0f541ab8af70de2055412a87c50c221e8c26a82ed06be0c0e21c8743060e2c32176c2fb067e0bb47cb843507c109561e08a970a46333a11ec79304aa426c4a8823c85a72c4c0b88cd8813f027c00d8617133a1cc490f809f0bb250c446788390c3218044b48ba8813f027c1ea8357003628a204fc00905a6027c22486170fd61682169c2d317721dd469142d38036338a04fc4610bb22d34a1888cf1072142430c401b85a6006c004955f283e0c0c06e80272ace0cd404f85c516e65354631409f86060b4c00d80092ace027a19ac42f07310c0e00d82d3066a50bc012801b0012507c18182d32abe2dcc5e68c91082e180c30b8af9190a5604474851f11163224639859b13490c0e00d800905a6027ea0f955f0756006c23680088037006c0c980251779006e169801b0606006c04f844b1ec217e442d920c8897112c24a84608897006c16983030036185404f844b00a60b841e28aba889723fc22b401b8036112a1ccca6f07310eae5a684f487330a64196953328ee1622169c2d30037027c334878b22421b44308801b285650bc85292e1094a11d41cc827f04fa3f1433a8fd91d0600cc85842d3802e1154169800501d2027ca0f85c516e6109c1d542d389fa11547b0920d09c6125c22c809f283e2cec598899d05a6068c28f8731163a368c07082fc89fb138c24b809f08aa507c27ac969159d138e5a68497813e1154236d41f08c32d0c48d8d1888b323fc22a809f283e118222ac09f085e115430a800508b224d42368495969a1522236c50708b11186a768b4288b32aec22a8005013e23fc02982e10789115ea7683c11482246455a4455889603a400b8c910bb22a14a5c8b72889711242259431119e20e4ac09512889725a452a44498a0e2aea1e2cb4d147d0ece1e283b287ff01bc0d843b3880e522a13ac42d26e9080e1ea81ac83f343c4734807904050606316926e80b305a40b78b0e80ab0014a7685ff00122bb402a8b43166207e45898f61020e48340c0851f160e2c740d0805883f30f4420f86ba80ab0014a768aed0bfe15e400481f916260f44203841f15ba380c41d883f0b562c5443a87cf08aa2cc428f8833163a082423a883308763d849068107031e06841b481c7097a06340af83b308ee09d402a4059831a01621f8d18f0a9d0f2606e86dd09c50f062ff919f0baa1c4c93f909c8767052c89e80950b8e1e8218ac34106290eae4ae810119090cbe3018421065d0e9e634801d18c50cbe1e98bb2843f0cbc21c812f246e087c17f86bd0db21124015906886bb17c41ae438b8be21bba1bec60527490de6210843e86ef177c2ad434d8bbe4ff218bc5e127710c2e30784fc86070c0c7b0412f81aa04ba00bc357002d0c1621c896e85eb075c4fd42ed83ae277a160c3c9068637f497642b982be4b8a14fc7131a3d0a5630182950c31098e3628ce284b735fc617423f862e2d7a11ec4350781089e0b88ba2843b1a5c93741a9977a2a120d2c9291801064e0128a8483030f2445d41798bfe0ae2099c64f15d9045e2e78622819b1af401584f6817302e48c58b46807b157427b4027887248dc19780dd007a51dc1cf402586ae005c30b802703521e440128439246e002426e82a51b9a0e7c01e80cd162e4b8423a8551043900f614c832f01ba042409782d70df604cc0144027804a0d5c00b80090c2e23941bc4025801200941ab801706660d5c00b8193030242942bc8dcd004a507c08480270c2e169c2a885f12286150c0d28d4d022e3d7c0bc80eb0b2616342c891ff1e5e01147e884d50d0600f44ac82271fb20a0c13d948307161b842b58502844f12b464e8b1f187100f66e68f07028e143c032923309ea12547e28fe110aa195c253803d256506960c98181214a185c0128357002e169c2a185511b9a048426e8e83029204340a584bd1ebe16342c892331fa23f1425782ec830300941ab80170666009404c8357002e009408481810032064c09080271d0605241138431049203f41ed81a5238a08fa113c0270c2e089c2d081b31ebd089e74184a506ae005c2bc823d044e131c2608fc51fa200cc2b488531fca0c347ca423d9eb6164c2c69542844f3f641a58dcd031e50b41138289051e0c2c1829240844f0dec1c08fb70e9a3fa20c9c02506ae005c30b82272a3e064c3c8422786fa0d5c00b80250c2e096c3c8823d0666009c0d98f5f06ae005c0848617044d096e1be8357002e009408480270c2e0cd41d381b31ebe089e0c085a482130a7c08484d7019602b20c0c18d0292052c08684bc826704341d94117897a00a423f818101264fc2012c22702660d5c00b8b1708ea3f142528dcd2286))) (q (ReplayFast.packedGroup 6 0x2ee07b8427289e460418f4005800a02ea009c0050025112e0028994889300146954363800a0d8a003c005000d1006002898087db001486543e9800a431a1f3c0050a5d0f260028536878b001429a43c1800a34821d5c0050a650e66002852c871f001468b4389800a342a1b4c0051a390d460028cf4866b0014647878d190a0014647860d0a3a44cc63e4305800a323c2f7860d060a1e24a248335191a42ccacb8d8f1631033e1e5819508420c8407b80ce866b0014647889d18d20c144258c630796230c60a842111e21f9c3f2904b102220b441d892d179a4f9c542832101ee0e3c90b4305800a323c44e8c69192210841eb8c1306d232220c9c335032631a418280050f12323a19ac00518d2323c57c840b066a0d446444335800a323c3c48c911c722be2182c005191e108464885ef271e2f341b48c891826225c70e83c3079a231418d831d18c6412c60a833506090da60028c8f192210341a8d1450b3232320c9c00518d2323c542878919220f5c0c988a08677166464443358c123212197cd7720ad0cae0888368862b0bec26740c5818a3e8c19582ec81d7061c07585a285f7167c9a9424f9d0608b60dd8f2e818b0bec218829903a6444406c832b1f461edc1b3845f234208b40628661049d0c1e2d2821b8c1a086c30f4303878a2a1217dc32b1f461edc124829905f604344dc42fb81424fbc71091a7177e1314115928b0cc20a22176c2991af6424a173c3390da50b4e083807d03aa0dac0d083690a9e063417e84770ba21ac415141e182d6178429d8607039e0fa427081e0852f181c0cb92a9253a1d2470242958cc24a2a12ec40b24fa511212dc005167d08fe03c92a2847b2cdc1b78b06846717ac4f14227844e2db43868b74844f1c3c5ad42219866303c60b834d186d03d607a8a78837b06a403f40c1800a03020d4c005125d045e08b880a832720ec82592af190906262f1954682f300146044151800a349209bc005176d045e8b883768203001464740e98ba21bfc09b854e814f001428d409f800a32ea03fc00515710166190841f1be6361202ac00518ad00960028ce0803701ec8bb4017880e2f6a002c025000900261148a6f0daa5202002c05500360014004955f16e5002602a8c850c02005c00489d71921002600b800500aa006c0048c8507ae180402c8af90bb606f46d4861914622dcc0bd888b06361f5c1249045288a1a6c0af80a71911016600d8009000a01546428601002e0f245e6840907ae076c42c8b73228a27dc11a8c8d031e2c1c28f825b0b3631ca00dc0550351005e02a801b18d1001602a8017000a2dcc02a80e900b2005c03f8603083e1594648407f80fe016400b805501d22f341eb82a7190901fe02c81bd00fe00242fb801700aa03a457c8c8511be04044e085d50aea322203fc055000a00945b986030012016402a80e9003601fc17d809f01ee0f5cab5409f80aa064a03fc05500fe176c01287dd15f101fe02a80e900b2107ca5c833b12b9016602a801b002e31a202ac09f00b2045c03f885902a201540bc8d2902f6166c56e883d0fae1534598851f163905e659d83e7139d015604f8059022e01fc0a883d3080e002442c94ed00aa05e40bd8b07146e118a0bcc10f258e20cc24e817183420e2a0a8c11700b2027c42c801b04ba2c4c4e7859b02f101fe08b8059003601fc183817102a215e4110417182a22634a76854882a348340c783d5299a008c51f411780b2027c42c811702a22cdc4e786011a1d054642c83d502e205bc38985090465045e42c8116828b055c0c4412b95660c8c600411780360b4a03fc05910b2027a02cc05900fe045c0958acf1b0e273a095c775037a2cc428f8b3b0b362c7208bc07f00360bb203fc05900fe045c1c4859b1769045e04f812b00b20024806814502a201fc0bb945301b6045c084856700520e2419984ee822f17fc00480db07aa006c11f844714620e245af883b107a16bc2d585b1227a107c43a8ad9169e0d7c21a8ec70682045a0a8c575001101fe0a2840700b2027c004812b201a05dc0af947328a60f5430187752ade108419789f729d220fc3e880f3031e1f3c041807f021200a411e835e80ff0d5c04f8009201a15d42fd817702be51cca2981d300360544308910109aa135c31d80290b361de42b7849900fe019c354828b25ba0f820a8cd130202314a0a2c01b171a027c095800900b2006c5c3900d02be51cc06d94e9028a51cca2981d30036337c30885432202135426b863b0ade528456b835f161a28ac96e863d18990516a7483d50012006c5928197058e1f2c3e687cf07c60fb4213904b10ea208c446836d1a9642d438285ab04ba15f42bf913d0a1e1cc42e38c951852100488c4059828a01640a882950c02089c563429587aa273c564816f0e2608ca0a8c4070c0610840de8b03121901660a2801b151e01640a8841102e20a545c4415180362c4c0a2c12b00120f54806815f02a205145d78713046616cc4d88873108a1eaca0e42338baa101c8cf8e0311160fb44119264828b054420383570012027c09580db201a057c1ea86030eea55bc210832f13ee53a441d883d121a1f44079818f209620342ea8083028a346c181831b0baa16bc21081cf067230041199135189d08ce3088c4319520a4c76387430629054600d8b8d07aa027c004812b201a) (q (ReplayFast.packedGroup 6 0x37c52a80b3157616642298a9907ae17b43c4916f228629943208100817b1cdc811931f204102ce0bf8a9901be29547b0843b241a063c0f98a9105a22aa41818101063e2adc39b836f156634d451f85e302fe2a641e6841d081a037c52a81d50cba1ee485092db210a20ec385870714ca02f405986bf10520e741cd8341068a41a41078a76863f05fc54c83cd083a01fc609845886072aa42f1818f02fe2a6406f8a5503aa01fc4f78847156623142f4882927fe21ac55b87310a86155ca9542d182fe2a640f98a91079a037c52a920d031e0b44080870f06062adc39b82d90b525342181c07f03e62a44168810113de1162168c17f153207cc54883cd083a0e9c06f8a5502fe48347b08075064a28fc54c81f31522063c03f859f15422abc00e883b10ea166455b873706f907ce06f8a5502fe48340c78f61153201fc1eb81f30e0a1c3c38681011566258c51f85e7245e057c4648a6521422aa416886bd229e4a4484288cb015e107c3e78a7703920cac041847f27e10b4603f80df14aa48340d0860f03aa0b444b09159009a038a168c0df14aa48347b0807506b907ce0f98a3f01be29547b0920d10ba01fa0f9c17f15320f5c0ed942306062944398841f16ae29da0bfc07f0f1a1184080870f07aa037c52a801b147e05a42f3817f27e62a420bfc0df14aa10b403f94eb27be0eb422840df82fe07cc55d82d1156e065c18f8a9907a2037a18fc2d1156e065c303817f00fe22749ef8a3f0e62080a168c07f05a22a6418f889d147d0c7e22b8a91032a10941688a9903e62aec0bf807f0bce0c7c3f8445780fe0b4454c84498f1a44ea168c07f03e62aec0bf87fd08b10b3e0ca80df8e1e037a0f9c17f03e62a641e88421080e01fc1678ab302de230c425844914ee2a447028331068616d40fb42cf859e2adc2cc807e859f07cc54c817f00fe52dc3f2882d20b6212c54841f3823201fa0bfc4630e0a040403f817f147e17bc44e8a9907ae112406f8abb0f12230ca2487230e36212c53b8ab31522521c22b8ab70fca412c3e7883b038e0724496815f010629940f982cf05a225eca7b862481bf103445089f701be20f2224c3d7084201fc0ca819715222adc425859915760e9e6098ab282ff01fc0bf8449032a2a4489d8789074d11260bf810108ea01fc1a68458874f0e9c55d417f88c61c140808ab7032e112454883cf0e6e521c0bf8461156616ac54c872329a22aea224c4490201118e080846308eb118454c446380fe11b42318aba88db17b49fa4463884201fc20683d7228a304c22c8ab6889301fc21a86211576118454c840d07ae11244fb446180fe117e3c693ac88b316645594457a26e11263048aae874f01fc3c68a99074e20f41d9c3d722cd0e9e03f878d1532106482793b5156616648a28ab685cf269c179421984320b9a110c50b0af9068e0ea860f273e10eca30833b1ec2041c29e920d034623dc9b885ef124612fc50e83e103e6057c028804304423a4c65986a90c5e198450a88d6869b102ca0442d3886644e4307912b28c24e7c16985a2867717b43c4853e8543484415088b6866306541d98b55107616d472242e187b6272215fc15f0699079e20a81e7057d044e0ea82f7229a044a0bac33102ea0152103c78b0181069e31693b282eb0cc408c8c5906620cf453b833717821e3444e93ad15da0404387895e826329645cf410f95be4ec459340df8b524fa200dc01b085a184c89581a326e24d6c27d810f1246248425f800501be052a087c10f09f601fa087c01b09f60b8419a40df808601040f5401b885a043c0d3801b241a23ac5f7401b834e10b4098829902ea037c103891113a2044c00d4131834e10b40988175954a4322098c13100920cec0ba855286770cec098c1a7021e07bc09885f913990cee02487d3238248320d3d20d034e3d82155cfaf1cfa070479341a7834e0aac27d85a0821f13ec08783eb0b41043e7b0833b1596043c06980c7124217d4103433b885a07ac86485bd1db644ac08395750029081e21681d3040e10b42de87f703dd0cd61c7851d07110c2e1eb802480b71014705805b01aa4d7a182c0dd0a064d040cf4193896a1122080c19316e604041158c91058710ec310422b860a3234080819316e608ac57c84fb18d20b0c644836f12c6318a161c19316e604041158af908760c2a115c1db0eb204041158c690586322437481870e1a05ac3c68f42863f1cc49ef42c3919a0402115c5e708320c14646875903262dcc0ea843d07ae38e421d8c890456318c1f083a7083a1ee40cd8737107620fca5e90850e0a48bc69e88bf10521f3c05786bd02be08ec34f921703920d04041828d05160b0c53a8dd5126108ae71c8c8903262dcc21d81010c1e48349b8818f034208ac41e883f209e1f3c63586bd063e2a141c5929318f90c7e1eb81011c66167c639422b83262dcc90681a1031e38e464483d70bce10640808443088e107c18d8c15273e154c5429261179a08ac2cf82e918e61f34719430582020cec2a883050eb20c7c57c818702d61ba43868f42863f064c5b994610aa20c143ac810109f61ba450e83e10e1a4082182c19316e604043c68c69060a3224a30917d18c50c162cc810083270c7c0c9831f18d20c1419a8c8d060a2be422ac40b22890cd657c81010b3232240c392d8863f0cd4542939d0201) (ReplayFast.packedGroup 6 0x4092088cd2d2536030a076c5c125a903260928022815b0a6c06480ad09b2289205dcb13041a2cea02ccb370e1a2d0a011c05900460402043c8db20e5016602c8ccb07da4eb2011c05919960e2405d94eb031e227459381191a1a179c01180871949008e02c8ccb071202eca75818f113a2c9c9ef87310892341c1ea802281770e2402c8ccb113a2c9c9ef8731023234345cf80bb02021f243ea88291c2a32942248d070c0e065c10140bb8712016466580bb273a01fa05dc05919960fb405d8af5187d02ee5cf80ed01ee0e2402c8ccb27be1cc430683ed224a1bac05d8937194903b602c8ccb085e0fb418d862881770e2402c8ccb113a2c9c08c8d0d0bce18341f691250dd602ec5f8833725f101661c481a300fe03b4593820b1a0e044461f841f07ae21b45cf94b700b21f941f28409081a20b490b8bf11a1a085c6524111871203b459384390c423434206820b1a0e17bc0d1807f13d20f5c8a28b9f0c6648347b0934917e2063c0888cfd064611c4302844702020b6441e883f0e1e1ccc39a904f0f4a1d548b185210c9a1a8c360879484170e242cc820b194a0f5c681913b07d21ff4609810108420eec5cf420b9a0603b459381a300fe0e248be8d0d07d2230c1fa8c3f019e2e7a076c20b1a1a03b4205838907d244ec65285991a06078c1618b9e841703b41c48e390b32340a076cd0707120f5c22a8b9f0876082c90d80ed0e62340cac786211a19082e6838455173e10ec1c4860d07ae068c03f83e90f122d342f3810124c22fc410587870e62508c3828219194a51fc707841d03361b7ca5e922f015e057c706421983aa102c0d1807f20da232461f815f29ba2f6a105cd0707d22d340808455173e1dcc105818f033632941ed8d6884170f5c68381a300fe0fa42f3926117e22d340808455173e0754917815f008a1cdc65288c920da1c1461f841f14a103b66838455173e10ec0ea83d7034601fc078921b0d221cc407680230202450c68685e7245e508c930815f0e0a2fc44c9822920b903b622a8b9f243603c4348838908760754306818f0336082c65280ed042e34345a68719020103b60ed81a300fe10f45f880ed101202d450641a38712068c205829d1a06166468382d107120a7468183d70b3e33942cc8d070346102c9cf82c3241a30fc67e8d0d031e107c2468b4d0886040441d887506fa1cdc10c8ca4853b154414e81a3288a1f7c468840b0712225c68683e9058644ec5cf81e31949068e090843d07122c9c9f38bf101be0f5c683859d0b32340c15a889711a2211449681a311422e7a15ac38927ce17bc3068d0d07d20e8c37182b50efd0b468a28b9e853b06b4683423d8c1a0fec14c829d14ba4db2111c1371c722d345d781010b32167c5da8ba917260f5c2bc8605091a08645c08257003a1cdc499421987b63eaca7e8a9d279d083609080de835b048406f8455017b08340d680bd175e2b3c1a6944502d6095c3ec843510e218841bb8bb8817b06b4090939f017a2cdc62783d70816107ca1c920d1a1e347c0c78605165e2944917908508860404382870b02be059c41d883f105221d43e781c9043232d439b839d117e0df44f9858284332324a6d85eb05a502f609080bd11ea0d32106c1ad04b6004c1b4840b02a207ce9db870d119621c418b41ad824206960ed80df80fe02f406f8013026e4c1c0a840df817a15e421e80df160e06cc12b83cb0e6e069456781ad1a6a04041f08f691c1e565c5dc91cb0e1e3d9a0d6c73707962ebcac794391771069639b83cb296e412c106883b07ca4cda06fc0bd00fe037c1eb93e70bde10d4310941f03de437c0af80c70b762d3c5dc8b9f125222145af88cb10e20ddc5d78d4d044504cea3884da81bf2b3c1eb94b7209620ec42580de820704040b78b3681bf22845a140bd80fe02f416180bd01be15e40818d1f16860fac0d6410387ae02f49cf80df1ec24834083810303421ecc09985ef27ce0fac1698c4f034a340a099d20d031e183c21d9371273e07545768b37166204cc2f486050432174429c81f30af908665988605273e2bb4906818f1ec203cc307843b26e213440f9857d0b0616ac3988da30dd62bc428b838b1aea217a0f9c87f108a24b410c8ade820702f4906818f1ec203cc21d840d07ae183c9cf80df0af22c1c39b81ad047a2bb459881330bd218142c18e8910f621fc26887a7108a20bc28b916b05ca040a0d6d20d2aea191c7b081070876183c2f7900d141104ce5988b37091a167c58e40bd81be15e421e825b06d2004c18587911a6a0fac0a88101160e0f8438780bc81bf10f406f801306161e440a8921b0e62563a06fd39f01be0b0c09984a302020f440d6413395da107c1eb8b430bbe1c3444b891d2102232c080813310e232b20d6c4332b2206842a885790c1e4e7c1b5854f2272248441981d50bde4f9c42c84a3097e0b4c2e881010dd244c43728af10e2601446d183ad123a3f74773901309da343206fc579160e0dbc307939f0aa2075421d8f61241a4dc419d81072aea2d0c62c86270bde4f9c0a7863122620404374811502de1c4c79840b38026054203fc0b31576037c52a82c300fd05fe03f80df14aa183c2cc8ab702fe063c0cd8905152105fe03f80df14aa02cc55d817f152210cc3104023835a16a4011417f81662aec06f8a5502fe216451f417f80fe))))) (q (q (q (ReplayFast.packedGroup 6 0x16a021d20d00ea3d82012d55f1de1005e05584048023184c0859334800f076c0b48890800b004400281510166029a002c757000e00940bc840f000a027c00b8137032a0f1c1a18043058a0362021c757000e00940bc840f000a027c00b813700220f1c1a1805502ea10ac02180d9802e04dc00387d50f92096c0128179118a2214011941f000a027c15c82c0808710940e7883105222f92012c005013e005c09b8195084a073c0088007078e0d0c021842f0f1605443ab8413004a20c4162829100aa05d45f24025800e010c002809f00221e2c0a884130e1e009412d83c706862084462836d108e0ae40de40258086004401280068087001404f8017026e06542128007078e030403f838f016618246d28042802f004406c80c1002e01fc6aa817881b3001c008801b04b600960b48005013e0f1c1a1878b0246054200bc0110036096c0e68005013e001c1e380c1243601fc39880b3034a557c3ab82f900a900460088055002e01fcaaf801700fe02cc0038025000a027c1e382cf026d005e0038025000a027c20e8add1076412c00b81df026d005e0128007000a027c20e8add107a208c41d8829078e0d0c00b8179064618ac12d81a9242e203c1e08369038a0cd200bc1a9002201540128007000a027c20e8add107a208c00b825b08b60cd200bc41d078e02dc4a288e7004500460128017002204da00bc007080e001404f841d078e0d0c198832103ee01fc3ab80b2802303640128011064201fc0598005013e107400383c7165e010a008c0d9000a027c012841d000e0f1c008807f01660bbc0214011804a0364078838f0876075416e8005013e001c1a183570242030407d8011002e20ec41e880d104607946d187910e7e1cec97d887912f60da493a85f30f79079616e8005013e107400383570dd64d84179835505221012078c007000a027c1e087370d9503660128005013e001c0bc83c7125a20ec406883d004a001404f800702f20c74198813708761854203841d078e0d0c1ab80d91b02474206cc2dd1de21bac07883e10f22004c19f8df905d5001e080800701b10696002809f031e06540cd813704ea0f02003c007249e01fa06cc101034a0f04003807f016600942068005013e0f2c20e87570026036412d81cd0bce1e4499b908514a252f441e86bd0e0a02bc3eb8a0520ce05e40af82b3055a1eec1a085151f4d0366002809f004a0f2c20e800700fe02cc0f280d91b42304c1b441e5800e01fc4918137016600942068013000a027c8be9337046a0da441e85a92a96413c1b1914e834b04040038025034a0404003807f002602cc012840d000a027c0cd85790796107412d85e729e20da43358791210a2944a5e8137245e1af438280af03aa256c30a921b02be3834348874506c615142f881e48087010c12d418388720d9c16540438166001404f80d910ce07ac15f8368800b08ac0808043026e0014012818300fe0e3c957904b107655ba0efd2af071d06f62f18022814f081c03f4043800a029c02a822b0202009420f804301661ff4597836907d6096a021c0a700aa08ac0808025100620fc3d287cf107a208c1e8843303be010c1b4887927a605bc1a08731250e071a021c07f037a34a442c80428357073420382a8814f077c0d58615014e251c03f41ab83562e3c1ad40a78616029c021430b979e006c03f946100850bae6fb82ea8457001c03f8183802608aa021c3c104b6077c003810102d2010c02781830616065c90681368617077c7a54183800e2242027c3d50201010e00381010782077c02181370a4a065c1ea8f4a8087010c12d80070202077c90683d5031e02241a88007020205a420894f106d211e478f804f00923ea47ba8ecb016a350a021c00702020f5412d8007020205a41e081df1e3e39d4021872b03063d2c00f8019069e065c4c281370242461a0efc1df004a0016185807f00260012185c0c10f1600120efc3c3061601fc0038101080e077c09b84211c8620ec82583a083bf077c90642a9816a0aa21d0cddf071d077e1d0818f061601fc1e180070202101c0ef81ab07da04da0efc07f087a001c0808407031e1f143ba813707ea096c0b488e30f9a1f3c3eb883f03be200c05a8055298205e21fac43d014d0fb64fb8609071d0c2e185813701661034009843d0f2245141f6430ba41a004c21e83ad243d08ae0a88005004a10343c8830b1f6e08ac09b955b07db44ec1e0422b94a6486a002c151000a08ac0039389067a01fa002c42902a20d5c1ea8b4d04b6006c09b83dd089a05d400282dd07da01fa160c07f0e1e104c160838e87db03dc8f6437386e6127a1f4c78d274d0eee0499368821304246a684bd0da600a21d3c56d0a050e8e147925d05090e267a781bb1e450df60cb819b16f50a7e387829e86a71c0c1a981b086df13a47ae92c50791040e080816902050d762058a1117b5094e20f829304a624b21a6d01d09d63b8a1a2cf6f1d6206ec79f432b863e2cc2166c2cd07710c7e132840b087e20ec41e904b0fae51145d78c4f226a343a181c4c325810af684382bc828315b40a042fb886a134a0d1c1a3096636ca15acf53056a39f2168c56b29750ad60dd8f26853b3d440dd8f2485373d540dd8f28843338e46714217a02213a4772420b85f643ea101c1ad1a35068e0d184b5094e3a9a0d1ce9f095e) (q (ReplayFast.packedGroup 6 0x79e0b581e686b3102418843559b2e1e121a8c60d00090d0e3868ce2866b1774a9d408b894a022a198c4a50d450c9e25283e6863312941e4430f894a0f12185c4a508d50c16252846e85ff129424942f9894a124217bc4a5091d0bce2528398804f12dc01342ef8a4e009a175c521004d0b3e28c8026859b12d401342cb8966009a042c085004d0b1e2588026858b12bc01342c3895a009a160c4ab004d0afe25480268573129c01342b38972009a154c6a1004d0a8619c8304853f10d4166410987be042214dc4b306dd064e0198192852304e4201419f8672067a13ac46d00090976310800484b705fc3b8424b879618aa11acb3b20ce348a115c5250e5504663e2811900a5003e00781df030906e6992838325e252c40dc421f856219641718327102e2054452811d0a81086e61d85d081130224013420f8bd60012103c093011a00a2101c06f1a02460c0d841f7853639fa009d439002507ae054814683d3517c87741e5a96e1f943e783d70391077e00f8019023d07161018cd8834b2e3466f83e3058d068e7d58ef908023e5a0bfc5ed000905d6246802682a713dc8f940fb842e139c77040e3899e068c01340d988d2009a05ac5830b66160202ec9032865009e013805d1981029e2ae80e280bb00140ba8599000a05d42f480a717c253ac307842d01b2017458e817f016a419c0af81a5038a054c89180fb2731054e21681d50abe054a0e2c10100ba2c7406c87c9016905fe00280a7015a33dc0ba80d9034a017458e817f1c1233920d2d39d000905d606c805d163a02d44c88cec816b001405380ad19ed029e002811901b2017458e80a70f9233da053c1a5000a029c9ce8a7c814f00143c681a500ba2c7406c8c75000a029c2cc8c7118da05d40cb81a500ba2c7406c884d016a2f141fb87e50f9e10bc19b844f078646620dec90f000906960028119034a05d402e8b1d01b233dc833815f000a06f464e834907b226fc9ef41bd884a017458e80d919ee419c0af8005132206541e793df0e6206f489b87e5105a0e6c1a083df137d06f63048ce6834b06940d5c0c118bd069600281a50f1a046464e81750b320d6402941a58f1a4e9c9294175800a036402e8b1d02e62e543e4845f16cd036606c81738232001206cc0050f1a048c5c981730faa412c0ba80d9274e014c1fb807e81b31f548258609226e327489a80d918be303a0bac0d90faa412c6368ce90632317c64e4173800a166409180d90fb21f3c217817518ea317c2288c9d078605ca0bacced00ba4ca458e417380ba2c745ca8cef032a50d2091c00529d64f7c2c9878d0435042619b822929ad036606c87d90f9e00140848119000a017458e8cf31a76063c0cb94eb17290366002878d06ae04dc02e8187000a036479741098fbe234402e9089163903063c6800480bb009c6608035913a0012013c027186a048c21e8005006a042406080270f8601740e9860d0bd610ec9d19123238e1402091c005006a2a8467b86210f1210d421d8c9d019e2e4a084c027186a107c0848b1d006a009c21e87c3154205d467b85e71b364a9465b93fb06ba20f45f387050d7a057c3eb884d015e3832084cb1d006a009c002843d02121f140b987c31542048c3f18d8505862e4a084c027186a03040028789106e00d408480050f1244ec64e83cd004e417c58e840b006a10fc41e8aa1024703040028789106e2f9c3eb81ab12ca04048a18cec818303040918b1d000a21b45c940c1834a009c0608022834b00d403f4123806a048c03f4173804e30d2091c0270046252428e8c308227212c0024035800a50e4091907d0226009c0d28cf7088a20f441f87cf186a27545f38173004600d402ecb9303d233aa01ac3d7000a0a4c82787d70eae10ecac8941f2272063c58e80f3245e238c0e481cd109a31ac82c91a5006a05843dd80b10d821b0c383805d041e15620d4c3d704b90696013841f1869048e00293e720d62c7419c8113004e30d467b841f02ea111439c883c8227009c002831b02f230d467b841f063a10345f393e7163a05d409782290d563272013c0052872048c0138409228a33dc1eb800502461084609811282f350e400241239726048c58e815190da0012091c123000a009c9cf807f19ee179c1eb92608247001401382a5273e42440a84027804e048c00284390c422e4c67b83d7114220ec82592af19d505d667b8b2f18e504de2cc8004804f009c5f3800527ce01fa013c439000a1884013883d02462e4c1d98b1c804f2c7409180050fae04dc5518be9172a009c63a86c719de1dd42cc8cf2826f048c2f3807f17ce2e4c013954718e5048e0ea82dd026e2c745f3817502462c7464e801d107a413c41d8829083a001421b862119ee4ed4a6081130682485a0bac005086e18845a68cf682a31e245b84137800a18cc5f3412f87b62502091cbe7020241b461a411399e2166467640d982be4e8c34c40c1884204840898b1d018200143c48cf707ae304c9838ced0b321172060c0c107ae30d421e812112aa036430387c48227102c2108eef129230c2084c321293d03ee08982f7166a55d2078c3cf0e1a0a843a740d9a276033c64e40b386660422056c60f0b7102ae2cc8482814f076c34c906718e9027e21c941880b70a7c0804027825e10e491b82ff05320ce4187821f004e02b412580558cee) (ReplayFast.packedGroup 6 0x19e003833d01c22e34070817900ce001c5dc8223159d03860338339063603841eb83eb062103860bc8067067a0ce4671835b01c22d345ee810106661d5c0cb8607039e30bc21382930d9a488c3f1815f209e1eec82c83410e0a1452070c067067a15e405d40bf8e4609d2033c005287204f41ea831b01c2045409d81970c0e02fc00285ef03a615e419e833919c61c3c48e82d919b21cdc306835f0b3e10d40c580db201a14049c3817702fa15b466a80a309ae00a4033817500de3daa0c5c33d19c61c3c1fa9151118a412c1998c2f029b0b5466a413d817e040209dc3d706b1045607080bf067a0ce418d811517860f5c08bc6cf296d0456070833d06720c6c1ea8bdd080e0c42070c1db041a0382088c6bd01b60e9c80640e1867a001c5c640bf800a50e400380051a6a02fc5d793a302be06b4003833d06722d1408b8ce2817f02fc00293a302be34d419e85bb02f2338c070870d06ee177c3ad40e1867a336205fc005283e001c19c80bf287204c205fc0052746057ca0f85bb28720fd2033c503104e069c34084d509360f1c03340bd817a0ae41628ea4817b3ab41669028816b0b3475740a3a5364f1c3c3408582220012028c7890009005e0118d190d8a2fea00ac0170ba100460089027058a3a8a008c2cd0765001e002800728c2004405183390636062c08a94390b32008c372801502f604940288085017e28cc72681c11d7d02160d48c00802b0014003859928720cf419c80b4800f004405181db000a183caaf8339000e167c00a8433227204ec08387b328721b941b58084816b02d45ee4085804604949a9805108f61c9c232810300b63caa00ac0110046557c00280070b3e183c19c843b241a0454a1c82372aea049415e8488800f004405180050672008c08a8007086620cc8789139027a021405f82cf17f5001e90680a32aea02f400a8101009e001a05ec8eb2aea045400880050c1e09fc13e814323fa080407185a3090a17a42018e88802b23acaba81150022001430785a30bd202f40a191fd0402005474494b30ad61c9448380e2817b0014307813d04e6023433c81b8816b028c0088023017e1794aaf833d063630bc66c83f50526079a042cecf058a3932008c299000a183c051955f067a0ce418d81f9010a1674008859903163d8421d920d022a50e445980f3031e164c3c386eb210e0384483850326820a2c1e180b519c632646178cd91016108c46340b5882a557c0bd84452aae20ec4de8c4e810b0014a1c80bd03f2028c14c8415000a183caaf833d06720c6c021818b1ec210ec906811500fa03cc11b818f0a0624242d1838b029a07cc1e1827105a605ec222883f0f9e071c0e483990162077420a8445107e1f3c0e48085038e059c41d8875055202d461182b3042d0aa620a8445107620346298a131a26348c10b91d10f3a32dc385870705521bb441a40b58e6e22fc16380b485a7338c64c8cdf19aa05d439b80b510ee21d482788b718d61d4c1598e85056e39420f9c0050c1e02f419e920d03f2557c21d8339046e04542818909031e01f40518299082a0c6c0f98c9919be33541e7839a83e705ec222883f0f9e0f5c7d682b3039102f60fc80a30532105400281f5067a0c6c2cf817903e605ec222883d0fae511405e8d1a83e7338c66c81f319bd08de34081a70e8a08da0fcc0050bd651842198171227204f408387b303f2167c16941f98c1e07e42d1847f136e038a0b8c2fd02e10a6600280a303b6557c19e833906362f745e083eb083e4834a1c8bfb031e30340d4836918021af42cc859f180a05c40ba829917a9028e19c80a302a22b7a0b8c60f086620cc89581710b4503ee475957501dd028e00282df0b3e167419e80051ec2041ca1c8115241a062c021833900fa02ec2f780a3226225ac027910501c60b4c13f86e501f6008a16fc115241a062c00282df081a1bac7b080f32abe0cf418d8b1307ae10245768293083e0b9a206c00528720454906818b067a368c39882df01762c4c5a183d70b32563c59b42df91ee3d84083843b0086183c051891f226225ac2d180e30b26235c65987870d6a537a10bc40b083e0f5c22088bf10761cc440682df0f0d03ee10b84eb01f50bf63078433227244ac0d082fc880718bc23e84da80a3014432343f5867a0ce4131cbdd04c6008a1aac3550f050fb625d80ab09410fae205840915bd0f9e0b5816f157d0f4659c816906c7322c0b58afa868f0d8c75740d981b23ef2134c3d906925154853826929190ab67e282b91fa108467e282cb1fb107469ab893f029507361db8595291901860308fbb05723f1a030c2cb05863ee201dd18522cd002e03081dd088620f441d81cd0eae421452882110caa1c1c01d879d0016228c0e883471062207c35682ad09ca1b221e6c17501690f2e04481c88413135c1d7407d80fa255c10443c98482052214cc3cd0e6e45ac43e80b480130a647098008878f198407143c5a50a0eba1e0c6670cca3b6209ac13503250c3e33f850d061d0ece15c8eaa875322541d443a185723bea1cdc1751f550e6676782c71da10c3e18782f8864f167400242f780ca143c19382f6871f182c880430fa2fe0c3a1c1c12108950c9e8bf832686df0034243436da58247f40a443698bce4fea1b3cfb11cfe06fc7aa436389d6394a1aec16b06ed0d6e20c841715bd))) (q (ReplayFast.packedGroup 6 0x56c58985ef201a04cc3cc41cd800a557c21d8ef10c1e075464c81cd19c6166400283cf1ec2041c906825f0086001c66c89ef020204ec58989670d3e08bc6ce41cd86760012043d20d0086326466f81b519aa18147b080f3241a063c21d873703923364043835c83930014302860f0bd2167c83d8175079a134447c40c98a0603220a2c5d10ac205120e3d3a3000906e64618004835b167c00241a98ae6038a0d3d45102fb001c049817c81eb03d41908c58833f02fc03f419983b2075c01441898006429a0bec04d029505de001890682cf10ec12e4165832a25b20b0c07901c5053e9628304829b1e349d741438bd2167c2b6855d0ad6506a09fca9d0399005600a821a827b2364002412d848a480c17c41258d12044600186a881cb13e437940e1800e052a06cc031011502fe1778022816714948a9403f80d6316a008c62d06e9000e33086a70c5a004401182ef00fe001c00184e705720dd47e440038d4e199401f800305060102001c6a70cca00fc001826f0081000e353801100460bbc03f86670cc2199401f82cf0006001c33286610166401c2758edc8167001c47086670cca198405984eb07820ac45fd40b39fde3ba41578bfa80073ef47c5807f000e0a1409c8f991f723ddc77d868705c6059400184ca807f1a9c316801100460bbc03f800706e9004633286a70c5a02cc03f8011007e127c0448e76807f004433286a7007e3e6414080419cee0b147dc403f80221a9c059807f05d6198433286671f7a00fc5fd82b11eed00fe059807f0636198433280050d4e0bac28180af0cce198c072908d1662346420c884d05d21f7c3e688d1276e422468781010b3229341ed8053078632bc0cd83ca8023198433286a7016601fc17585030cce198c316864b059a0ae4008812d008200fc05f849f1f9102fe1668e7c80833de424f91dd1cb100fe05784dd007e0ac4a988bfb0fea0394846884f1662346423992892769004635382b9059a198433280b300fe0bac28184dd0cce198c316864b008200447b982811d09010616682eb000a127c24d90e526721664687804104fe39ca020c04102021c4c1ea8e9a8083096ca5780fd1a3232bc3868e9b1d1a0e447364011807e010413f82811d2a004499987f504b6213c68c870d08e501068048e91050609bc020915320063fe47b283650722040465794af01f902ce33286610a06137433386a70c5a048400394e7033e02cc1ba80bf1eee3e647dc82b1058a2fec73b850f05223bea05fc193057239e47bc8f9b04de0a447c6821f1df902ce33086650d4e18b4003837501633ef415c8fc880cf040c02d8f4080b3001c1d7400b90da2274a1c85ef271e001c66f8c051a46002c080941f0276008c37286c51f3e0c746a68c528017227466f8bb52872348c00580590312008a02cc00701b640345f580b302ee168a005c3d30bde4e3c602800718a60c7412989290d7a008c06d83c4800f036407083d7024a001c03380590222001418d8b3b176a1084519802300161e2405f81011a26092c1538cb90332314a005c33901b204441f580e107ae0c6c0338059000e2ed41bc883d0fae20ec8258b3b024a10842a88d23046a2cbc426816102ce02c4689860903f644dc00581fc824b0ce402c80671809044606c83d706360364223883d209e05e40708d3500b2019c00383391a462ed40808a3908422eec088802281c3019c02c833d19be038402c80671a36108402c80670672001418d83d71c3a0494a1c8c06824b0ccc02c8067063610241bc883b20962712070c05900ce001c5da40d980b2019c19e8cde80b3038402c800501b20494a0f833d0b32001c19c831b06660f6c09e813f028504f65c68bdd19b22c4c09e8c9882870cac66a413f863e2b7c56782a715d9016600283332872001406c941f0b320c6c2ce8007067a01647d9832f1aee3eb416182b31f56127c73a405980b20c7c1a18cd8824b001406c8599024a50ec06d81f1201a1ba402d89e11f66001c13e83332205049600285990b3a061c0818f1f04fe09f40be40d981c2053c13e80050b3a0ce406c93bf029a045608a8e77059639ea06cc14f029a008c09f80d902f200142ce860b0bde074c2cc833d0636049486f81ef018e0dc413f80e30b0a086c20d82cf19aa343c19a8d18824b00142ce80d90bde074c09f814d029e0cf41f0827f161a038c9b5858b223a050a08ac2b30229036609f8023029e0364002827f0b32167419e812504b645ec0be82cf059104961ed8187020605f206cc14d004600142cc859d000e0cf419c831b024a02bc19981a719b20fd406c41a787d6099421f883d0fae413c1f98adf110a2d0a09fc023029a04fc092414d804600142ce859924024cf49ab893f222e00142ce814d05660b0c0d385911c9a13ac15a41a79ca213ac754414d800a16740a683468317398c1618e6082fb3c941598e5e829f00142cc859d029e445c49f920126ae008c1a682b31c9e13ac74c414f800a16740a78fa905960ae47d693051f55053e002859d1cea0b347d4414d853a0b142c88fc6827b10540f140e187aa04041eb8067067a337c1e783d7067a326421a80e0822b0b347dd40e186920ccc1eb83c30e862c341dc932d0476038408a413b8bde053a08ac33d06722f72070c18f07ae0cf4375800706362e34617842705260bc440987e90299) (q (ReplayFast.packedGroup 6 0x346412b8b310832092c5d48275026e32bc0f18d0e84c7008c11d8d1904ae2cc420c807f10361f7c46887d52096092c5d48299296e014c09b88971a1d095e1258023047601fc5d480350532108412b805307ae04dc1494257804608ec1258ba9006a0a649838d188497054403f824b0532008c11d8b3120a61f5c41e8d1912920fbc00e8c4917f60314657424b804608ec0cf801b035a0c9c02982419a32343c1648b3113224fac1bb423b8a3a01fa114d033059640a20aac155058a0acc7e342259d4a0acc816421b9fb20b0c7e8421787ce2eba0f4c257197206545da41a18866068489541bb808a06742bd8fc7053a0acc73c8047013601c41de837c833b3d3c1618f5083170d8c1ab816f07a106060c58181058a3cda0c0c2b30315055e2ab8f6081cb13cc00381f9029201d407241559cf60b0c73c414586a20d52093c2c7024e0b14758412785860b1a082d029058640b2070cf8b05723e3206fc0071f360ae47cc40d9826e0db2020c04105720b3473c40d39f520ae47d540b582fa121a055c1c903b9019e04c802981c2034c01481ad038e040c72f402980520c9c0d6800701560eec06c80b500ce131ca1f8013042e037a033c1ad064e02ac00383bb01b202d40e3810500ce038a082c029035a12ec00980df82061ba402d81351e690366003814901c2061c10b80db287e08e40c08270816b06b400380d8815706b400380ab016a03660e381031e3902d606980e0815702ac07080b501a706b40c380db042e0c9c00581db0052048406f814504b600d413140b5805206b405a8179035a04843748f81032600c479a805f09763ce205ac101020605bca238217201a0ca2055c327035a016c10d81010e260712018c03122b61fbc06c409d89ce0aa2033c27127ee29d2027c12109820272014cfe1005206b44f081870132038425f815502ae036c0e48dbf03e6030402783e1086a0052027c04f1f5d00a604c80e100ce02ac0d681790dd202646df8327000e052415582b501420f849d080751a7e00a41d2824b06a6056c7f081cd03e617443c386b525462bc4151923301c502ae04c8327035a001c06080ab056a1c440d9406781a606b40bc86e900cd02ae10d86e90476006c03340a780be0c3a04ecfc9013a057c05382790555029e05384dd0f62430401084c71f7a37ac7be40a780be00bc0458020813b3f2402f802f0042022c01084c7064e017c0af80070f621ebc87c811d01c205247de82b5055609b41878f8f1fb634dc578921d05ba0e3412081ef04023a240e481cd01f60a946aa810507c208a47be402180420b1473e402180423f22039c04d259e51440539232806f07cc0d380e102fa157491992ce805b00840168ea905863aba016c2b3058a40c2010c2a700420b2c05a4021815600dc04e8127033a43947ff8dbf29fa34b47b68fdf00421fec87c807303f2161409b81bb24664d0479e8eeb1fe634cc016864b0c5a0894877835713c101cea7e8f6d00e615b40dd8f3c833b049ca6790f3001a04dca284127806e0a9c81540ab9f7a2124055800d21de18b409b8480813b00dc7508eaf0cca1a3404e85310909027634686651b7e533c87990e523ba00347458e5b090e0a142798e55024e354c04e819d1d6500de1598ea105ce164417482e7026e4d0474386530b2239ac2c78fdf0b0a07e46df92331caa439401b8e8b00421fec87c822506ae1d1c75a920903d10b9e039856b05ce3ad2174d33d05690b9e696950280e743c424d862d06dd0016039804700090b8e0f982de858f40cc1598eac853f0d3c14f42c183ae151c919408182fe020215fcfd905c63a0a013c2bf206640a40138eac857f0b0415f82c71d490b8e0138fc485833ac4160902c85bf06b409b830685b3020c1598344828b15bc9a386e9030e32f40bf944903a607cca3584db02890016480800485ab3f4c1618fc885a7151c2d141a1886606844a942b185623f0215ecfad05963ea2158c2cb1fa907ae0038d8f03d65132157c5cb27160fc2145c17d23e5000e118800305150aa618c92c51bd50a9e3468110853b0bac03f41d9841e07648474299804601fc28e8cd48527147466a86fd1a31028e1a880a2800b0fb4002414d829a00120b8c17100090a4686180048017002c002413b827600120a1c14300090a161c780048407080c0024281904e001208cc119000902ae055800484ff0fa400240ad815a0012105c20b000909d6224800481db03b4002423d847a0012067c0cf000909c618a8004846708cc002425f8b720012129d3c50009092e4b080048187030c00242459336001211fd3df000908ee2d68004846f48e40024235a2660012117d39b0009088ea758004843f534c00241b7836e001210dd4250009085e9f38004841b481400241fda36200120fdd127000907e6305800483e7186c00241f18bd200120f7c60f0009079e3c7800483bb187c00241cd8c3a00120e4c5ef000905d60098a6a8267001c181823f0291027e04f800481e70014306843902ed00f601e940081e306240928da2810f00142cc85eb0b3a209c282817d280101f60b38ce3039a001466a8cdf00fa3d84079920d031e010c21d955f193230bc2118007010e368c39881b501e20f3c66c859f039205d41e6887f105e0e741728f9a810f00143758f61020e010c906860f03aa55d410a81b5010e) (ReplayFast.packedGroup 6 0x50da014c68700d604b2012c0990009005e02f80050242005a010c005035a37c4014832703fa013200bd35d243900468af811d0d0e02aa002c017007e07340468093002201cc003836d06ea161491f85d1000a081c0548020800b001c00b803f00220dd431b836d011a4a3c0e6928d00e6007c17a800501ba285c04f8058800b005c003801106da0dd400f862d0b0a023487294fd21e6024c0028025050e08e4832815d07020af400b808d002243cc9468005008a1d241584025802e00fc0e6800700220db403983750c6e0bd404680930b0a0f0c01283df29fa007c832815d07b645ec0af80370c5a05e43704037a83e005c0468011251e4394003836d251a020c002850304b604e413a837328de106c49e87d1185d009600b803f039a001c008836d00e60dd431b82f5283e04dc04690f3000a03aca2f83e104be016c1584017800a0454008800726560522008c01104c60044088802502ea01cc01b804104f600f400b88f302ed01060028040807b00941678022806f0044088802502ea00140584025802204940c48005004a03cc6d18208804b0044088800504a21a3c07081390286018c0928007127a0a0c06f86750242034c1eb9178804302940a3401180c200160108011267a071c002402180220a2a002c01121f6039c99e8037000e00f409b800505120a3c0108a9d2776094c16d83e114d2031a002c03d0aba04dc0f88011006e01cc01f8047000a0234060848504d6031c31785d115d23d82010c03d026e0044073825b21f64cf401b800705120a3c0108a9d021e06040b4893107be0f6c01280c6807b004400381d0802301cc0be808700221734072803d06c2032c103401180e605f40ec80b50b462f8c107801101b64322008c03700e6004400380cd016a4d040de82a103760b549198ec518022f745a78adf08424ad205ac00700e607640438207058215b409b80cd002200dc05a955f04fe031a05ac007028e40340418073046a077c0b880c1241a063c03e80bb2032102c0bd94a4810f004401b815480e707e417185a28023001c06c8007002202d201bc1a7006e05f4967403785c600dc1fe8176806f0b8c2ae81d90222021c03980c3024a06240038037028e02346d180f3023d021e00380cd02e901962058276807f00fc2668065010e04e47ec83831e0d021e01f84c9099a021c76b40ab82c2091a043cfd91f8a048414d4065807e130c7e8403f860e00b42c980ed007e0ae4233822904f63fc409b81f9015640dc00382b92016119c114802d02220a0c09286750d1e049c04990351ffa4504172839304860ea479d403f805a03b401f80bd020900fe05e802d01da00fc043812120523c44032850f0756218c08e8111050606243478127205e46747fd403f805a03b426e82cf153e40a416f85a30af2164c8178283024e09bc7fd8393007d03b62c88306810f0b7c4ac85a301da021c49f82ac82c3066c17f4127a0360ae480a402d824e00b41538210824f0ab4016c02d017b0c1c0fc8137046a24fa042c24f1eb500b60168085056602f2073c56b0cdd02f61658ea50d3e049c07385a30b1e3aec87792090179039e09b849a810b00b4159869f024e1a5c6a08ebb05963a9404280bd8e8e3ae2042c62d0c7215ac39385a3090205fc14884f10b1500b67ad802d1d62021401681111d61021634786890d1a1a2c7478eb71d5a078c1cb850d0af600fa016c02d010a0a9c05e40859eb64864116402d859a0894016933d05b100b61668225024e3d6c0428e3f024e07e409b858f0b0a48cc9a0903b09ee3bb47fa90e5005a400432c82b70d09012602494c701cd01b6036816083bb004c14a419f86a217420cec0470729054e47e831682870e8477e40c7818e067c030817d0b460b8c0f8856d0aba05540dd85d102a602ec0ce8143020205a479282c31e45050e046856d0ad60f6c232814304c219cc1c584d5053d06760d981e90339031e0cf806102fa168c17181f10ada15740e9900d03da174424280c70805067e0dd821b03e6067a0ddcdb7058636ea0cfc5a303e2077403087c502aa02cc02394e5033e11f40ce856d0ad615742e8915909aa092c0dd827d1c3201fa125c773053a0bec125420d8df20832142c7c5043e014a01fd21d240600fa140c30d1a4d06860f781a0834b071405d955729e205ac0d242778832338a104c00704120a0213ac35b23f6338a117c337045d09c60b38bae84c70144061c189024a030a12bc20f06a20772128c041054e0452125c37d1955002e005845c84170fec22742038392190c864409b83de539404d82050032080a072c54b05a501360268327026e0392026c23b009a082c0d99219098e168c2b58464847737c40d6923484170134003922d036503be07794c3220d0136003804d03aa07bc0a480a100ea190c490813b02b648cc07782d1277507f60d9800703fa06b417183db051a2a7403d8251076a038c0d8871d04160b0413b41fd800e052c11d81fd01c508ee0d980070ae608c61ed828c83fb08ec19380670462001c026848903fa13cc12581b307b60a3412483c88497001c0f78171029208047444231800e18b41188d7105120f6c03d81b32abe438a11dc5a30b22038c072c0e526ad078e81b82c51d7507860bc82570496008c11d819f1a322ea4598875703c6014c0f081ad1a1d078e13180230476)))) (q (q (ReplayFast.packedGroup 6 0x1ae05c800680d30fdc003406781a2001a031c8ef000d017e00081ae80bb0004710405b9516001a02cc00113c9015e00087c480a7000402940559032001a027d261000d013605b800680970644003404787de001a022c81b000d010e6b7800680830d44892403f8646001a01ec0f7000d00e607c8006806f04a4003403380020cfa018c321000d00be00081b304aa3d6a015c7012611009621e824500a206e408983d7004900861a880208053014489d4025800251248599447239e45ec8024021a3fa39a410240198f724214a5e883d0e0a1af405787d713ce383200bc5930059002621c8008802b03049d6401380162cb2008c01306ae00440c586e9030e1c4c79540139a3e00465a68b370e2a05bc1ab86e9030e03047a1400f83663d6c01681ad032e2eba006c0010235001e000807e800b181c0cb816b0bc20a5c1f1815329e21d2402e40018002005400882dd001e00340098005000e048404c81491cfe39eca9f8e790a1a0c3c01480691ce24a5c7324001801e00040028133013200c400b40158002001434f80150132005e003814b0476038a00ac00f026600440078573000e0c4c10e809e802300940068001000a001c09081490296004403c80571cf20c3c73f92e5047601b2008c013000e05242c3814a801f0c9c002400d800a0c9c0008021000e020c0a48037021a4b940068019002254fc330814b1b1e1af40158005024206b411d803f0066003c1a88179005e18fc2a785d1039215a40c28388801f00840038083029254fc0008037021a4b940a5823b007e00cc00281ad002a00440098fcb03ee3d547c8800f002e066c0054031800e052c11d86611b1e1abc01840378002001c04181490026052c050811f0476000400380150042198401b863f0c6e060a01bc021000e020c00086610296363c018c179005f1b7c11986e08043001c04181490026052c0508001047601b408f8005064e038c09990d5013d00560038083029600040028015064e08ec0d440158002001c041814b02920284009828100220014090823b098209b401f8367006615a47a781bf1f5500460038083029605240508013000a122c19381b30492020c00080050022083c003814b1b1e052403a8013064e06c40ad86bd0056067a008c007029608ec002832702920284009848b0c86004409981dd01c5004600981b30862149400390a9038e03ba000c005000e0484000802f002239cc7ce84c909863e647cd829b08963b2409c8ef6802300bc000800500ce06b40908031002239ec04784c9098604ec7dd8fc7013a139c32b8f7b063221948608305061605b401c8f251da20e0409c825b1dfe143c12082f6802300c43268007000200bc0028013008205240a58037002a00f425d802126f639e47328e671ce2356c008889a808300c43268007000a019c09084c9098601047dc809d0536139c7bc8ecf063204e443290c1060a0c2c0b68f2307020dec7e6874d0345010600284c90062010409c80c8808319ec200864d000a048477d84e7063221a444f8330806300040178005024239f47e984c909863ef47e4829b08023b4c09c8f00805f001404180370976001c0a58001002600840a480a1002a0a04733817d035a0c9c090803d03d23d3c7a98d951ea23d241a880311c823d1401793531e32507c180403d8002001c0a4814b0142004c00a8281000a00f40334015800e052c0028001002600dc01084bb0292028403383270082349c03b813b049200140d68327002607ec00a4041802600140908e67007a07a47a7830f1ea900f60038230806f001c0a4814b0142000400283270026038c036813321aa027c08f4001800a048426684c1098e00f4000803f006e3f6c0538fc8807f00140908fb9014e3efa01bc1210325000600281211cfa39e473b80371cfe0c3c32b850d05e600040a7403d800e001426681490296028426084c700260484140803d007e39f473c8e771ce2195c18c82a910ca218c73790c1023a0c14185816d1cbe190c13c8e65111e39d201fc007000a13340a4814b0142004c140803d0982131c1938121007e01047dc8f8b00be0c64431811d0022487484c8f4c8083001c0a4814b0142004c1408121026a195c6e98f86807f001c00284cd0296052426384c1024200fa01ec0050982001c266814b0292131c1938121006e00f401fcfbd1f1e3f24027803300d63c9c04586430f5e00447a9403d800a001c09084e71f723e6402f80311eee012c13c8fa9037e07047a682151e4100de73e84e71ced005680c81e90349004e0098015034208dc060807d000a004c19382370182054405d8013046e0304002801503420c9c0d681c520320c2200ac005000e025406b814a8027004c0bf8007039a00fc0a580150342035437280070026073401f814b002a06840258149241a190c002806708ca001400a8013035a05fc00381cd007e05240d0817d064e35dc93780e31b3e06da00ac0070026073401f814902964834100810b020e001419381512abe075407d81b502b20054033823d00a9005697e84048027001400a801300cd005601b918f006e0d2c0f781d50b9610ec00a4037800a0c9c0d68007006e05e4021920d1ec2055c0da810712422ba41d6873d031a18bc393929f029500de00283272abe06b40f781d501d1004e0028327035a07ac00981d5055e) (q (ReplayFast.packedGroup 5 0x34003813d03aa2cdc5a188870ffa45f420f8101160e41b45764013800e04f4589400d800a00340b381b90026016c0124013800a2e32006c167000a001c5674009810e2cc2003c007001a004c1eb80090032347c60085e7009d00661eb85e1288a1f7c4688897009e3032009c00d000e086466c40098026003400381db07ae00240808103169a018c68f8213009900261eb800d000e006400294450fbe234444b8bb903aa1f5c41e89db003a01cc65f8009018900660328d1f0bce04bc65a841d00321972009c005001a019400387cd0f9e1f5c41f9433008a2ebc66c8d1f004607548b68b4d1286313c080800900d90036002800d02ce2e32006c007001a4ad420d825c801b00141384007835a001c0058137004203c4030847f01160552005c005010e2ea2002c02f0026003400281ad19b10016009800b005600141938058801b002c00680390c120f5c01d402f818200ae12b8082805301fc0518060801700a40054013810e0032005c07700160034034904b1076004c06080511626229c5a14013801a065c01c81f51eb601f4783400b806a00a4005802b001a01a43f290bd0fc6065c30481cf00264c1c66c853b04424cba015c00d035a021a014c00d064e021a009c1f50af2004c0178ce28027074c1eb91450eea045c289801307ca040401b81ff06be044c039906d1819004e0cb81e4801b00ac598803519aa108400688871a1e4c1c09b8056801b34640158041037200ac00680130c0e07d466a805500523122006c1b9001900a61eb80312ad500360068cd518920144014807506bd003601581f503722b9c006803d00a23c1a017c051022600ba020c03502e62cca015c0531a320174020802b169a2fec08080430fb21f3c0d6807902ca06ac657405d80a600ac687805f00ba48c2031c0790395017e71c8bfc80bb1f7c4688d1908324edc687405382e60102026c32700ad010604d809500ad00ae047802b07ae102c210804d228a4ad467d813719f100ae0fa802b02e601440dc80628057023c66a81db018200ac0fa808f03b608f4031823f00821a449128053195e06547ad805f066e0b5a029d13b00a6065c02e8f5a80c700340338f0680bb06dc1d6814c8057010411f81c3065a0bb4031805d00560e7a047c08f0126026402c809b826e335421092b51a1d0266049809588aa3352049c0c1011f20dc047822f19a9023e68c8e39260e343c09b805280030004142404980020122046c0010339022e000809a81130004059408780020a72041c00103c1001e05f800680ff0d440bb407d80023c2a03cc089000d01de000811880eb033c0034073800203d2036c0010255) (ReplayFast.packedGroup 4 0x661c383df172e0fe40608144802b000c01a8013002200540c3875d06960e14060842f04e6113a00ac01300060f7c01a8186802706b40064011801a0c9c00681ad0006004c1068429002200541db83d90182099c22740158006004c008820d08521be400383ff0a4a01bc1d892c3075a007c0eb80ff1c16267c13981e704150046a2f8010802708fc00140118dd24d1c0f38080801b001c001800d026e0224060802c801b000c01a800302e600140038baf000a001c5678e391771001e0018223015a006c11f8593000e002600880150201001e0d680128007000c0068973000606b40038008802710ec03f808d1bc6018495683bf1b45003600181ad0015000e0028007001a004c5d78003004200745678bb9004600640e98887008e0d24132839f169d00860028013175e00340108b8c80070014006801300062ebc00e8021800a2ee43fe8100803b00140098b8c800700140098007159e1f740028013000e2b3c192800300de01c400e843501f900760028013175e00340038019800a0062001c005001a004c5d78007000600665dc8b8d22fa2c1a001c1c7064a074c00c820300f6012c0198b5702c60f6c0014019803210d4192804b07b629c200cc2e10065004e0a88013000e2b7c006800716262cdc5a183d7007e377440540138026))) (q (ReplayFast.packedGroup 3 0x1200ac00315ea001c4d088bd066e0aea009c00327060034007821f021206b4a3c8049238a095c002c005000e01ac09886e51d8639540df8ee4801f168c2b6856f0002030c00183df2706168c2a88061027e003a006c00d06fe0c9c82a8381026e001c00987210746000c006837f27060c9c82a8137000e00b460f859104d2009a009c0071aee044415f400d864e04dc001800d2706004c0c481110d1e523460f802c8027005c3a5400d87be000a003c00d064e001a008c0c10005001e00280070026003404880970332000c008821f002a00641138f2b000a000c0038011001a024404b8199002a006401a8013042d) (q (ReplayFast.packedGroup 2 0x932000c0030182000c0008005030e0034111842d035a04dc0a08028801b00040028187035a0004002800d045600b2006c001000a04dc0c34005806a000a000c003006a003400781ad001a00141bf800100060f64a3c910504460962002c00d001e06b4009838100064e0c0069479238a0054024825702e6) (ReplayFast.packedGroup 1 0xe06b40018005015a00040e38008800f000c0918005800a0c9c0054005800a000400380030366030404240058002001c00183dd0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39571 : (runProg 6 (evenMask 217) (s39571,get4 s39571 0) p39571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h56 h60 h64 h76 h80 h84 h94 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7622 u64 64),(R u1 Z3 1)⟩,⟨Z767,(R Z4643 u103 103),Z767,Z767⟩,⟨(R u93 Z1494 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z6474,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z139,Z3733,Z139,Z139⟩,⟨(R u84 Z1034 84),(R Z4830 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1759,(R Z5625 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,(R (R Z4036 u56 56) u120 120),Z320,Z320⟩,⟨Z1183,(R Z5130 u103 103),Z1183,Z1183⟩,⟨(R Z1972 u104 104),Z5797,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4382,Z505,Z505⟩,⟨Z1353,(R (R Z5254 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2213 u44 44),(R (R Z6174 u16 16) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7408 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R Z7731 u64 64),(R u65 Z29 65)⟩,⟨(R Z905 u20 20),(R (R Z4694 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6562,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),(R (R Z4864 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5674,Z1815,Z1815⟩,⟨(R u60 Z2636 60),Z6843,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z353,(R Z4160 u103 103),Z353,Z353⟩,⟨Z1209,(R Z5157 u103 103),Z1209,Z1209⟩,⟨(R u40 Z2037 40),(R (R Z5853 u56 56) u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2990,(R (R Z7192 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z550,(R (R Z4454 u56 56) u120 120),Z550,Z550⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6270,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3328,(R (R Z7430 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z4766,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1628 u64 64),Z5557,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨Z1121,Z5061,Z1121,Z1121⟩,⟨(R u108 Z1852 108),(R (R Z5713 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2743,(R Z6916 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R Z400 u80 80),Z4219,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z5185,Z1254,Z1254⟩,⟨Z2107,(R Z6026 u64 64),Z2107,Z2107⟩,⟨(R u127 Z3043 127),Z7284,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4536,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1412,(R (R Z5427 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,(R (R Z7450 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),(R Z4805 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6755,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3992,Z291,Z291⟩,⟨Z1151,Z5100,Z1151,Z1151⟩,⟨(R u40 Z1928 40),(R (R Z5743 u56 56) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2782 u120 120),Z6982,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4327,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1317,Z5233,Z1317,Z1317⟩,⟨(R u108 Z2166 108),Z6094,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3182 u64 64),Z7314,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4595,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5466,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),Z6394,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z7657,(R u1 Z11 1)⟩,⟨(R Z774 u80 80),(R (R Z4659 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),(R Z6489 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3758,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z1038 84),Z4838,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1763,(R (R Z5634 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6809,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z4124,Z329,Z329⟩,⟨Z1190,Z5136,Z1190,Z1190⟩,⟨(R Z1976 u104 104),Z5805,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2950 60),Z7082,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4399,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1358 u94 94),Z5261,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2219 108),Z6194,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3293 127),(R (R Z7412 u16 16) u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7740 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z920 84),(R (R Z4715 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),(R Z5534 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6578,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,(R (R Z4872 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1821,(R Z5680 u103 103),Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),Z6851,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z359,Z4167,Z359,Z359⟩,⟨(R (R Z1226 u20 20) u56 56),Z5163,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u40 Z2045 40),Z5958,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2994 u124 124),(R (R Z7198 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z556,Z4487,Z556,Z556⟩,⟨Z1394,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R Z6301 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R Z7434 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4772,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1128,Z5066,Z1128,Z1128⟩,⟨(R u108 Z1859 108),Z5720,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2757 u56 56),(R (R Z6934 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4227,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1281 93),(R Z5214 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),(R (R Z7295 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4553,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u60 Z1417 60),(R Z5435 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R (R Z7456 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z4813,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1723,(R (R Z5604 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,Z4012,Z295,Z295⟩,⟨Z1160,Z5109,Z1160,Z1160⟩,⟨(R u40 Z1937 40),(R Z5762 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2786 u120 120),Z6996,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4336,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨(R u108 Z2175 108),Z6114,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3205 u125 125),Z7351,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z715,(R (R Z4605 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1471 29),Z5471,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),Z6414,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7692,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4668,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),Z5512,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6514,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3763,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1042,(R (R Z4845 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1788,(R (R Z5648 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z6820,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4136,Z340,Z340⟩,⟨Z1196,Z5143,Z1196,Z1196⟩,⟨(R u40 Z1987 40),(R Z5821 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u60 Z2961 60),(R Z7136 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4408 u56 56) u120 120),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R u108 Z2224 108),(R Z6229 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7419 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7782,(R u1 Z38 1)⟩,⟨(R u84 Z924 84),Z4754,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),(R Z5543 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3847,Z255,Z255⟩,⟨Z1108,(R Z4881 u103 103),Z1108,Z1108⟩,⟨Z1828,(R Z5685 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z6873 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4176 u56 56) u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u84 Z1232 84),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u40 Z2053 40) u56 56),Z5978,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z2999,Z7235,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u76 76),Z4506,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1402,Z5296,Z1402,Z1402⟩,⟨(R u45 Z2301 45),(R (R Z6307 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,(R (R Z7440 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),(R Z4776 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5570,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),Z6722,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1140,Z5071,Z1140,Z1140⟩,⟨Z1871,(R Z5726 u103 103),Z1871,Z1871⟩,⟨Z2768,(R (R Z6940 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4239 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1293 93),Z5220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6055,Z2136,Z2136⟩,⟨(R u60 (R Z3076 u44 44) 60),(R (R Z7301 u16 16) u80 80),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4559 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1425 12),Z5445,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6354,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3437,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),Z4817,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,(R Z4018 u103 103),Z299,Z299⟩,⟨Z1170,Z5117,Z1170,Z1170⟩,⟨Z1956,(R (R Z5775 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2810 u56 56),Z7054,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z478,Z4350,Z478,Z478⟩,⟨Z1336,Z5242,Z1336,Z1336⟩,⟨Z2179,Z6130,Z2179,Z2179⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7398 u16 16) u80 80),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4615,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u29 Z1475 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),Z6438,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,(R Z7538 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,Z7703,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4680 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),Z5523,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6546,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3774,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1070 93),(R (R Z4855 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,(R (R Z5659 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6834,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4151,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1200,Z5150,Z1200,Z1200⟩,⟨(R u40 Z2031 40),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2978,(R (R Z7173 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z521 12),(R Z4438 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1381,Z5278,Z1381,Z1381⟩,⟨(R u108 Z2269 108),Z6242,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3320,(R (R Z7424 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7841 u64 64),(R u1 Z42 1)⟩,⟨Z934,Z4759,Z934,Z934⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5551 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3859,Z263,Z263⟩,⟨Z1116,(R (R Z4894 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u40 Z1837 40),(R (R Z5694 u56 56) u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2726 113),(R Z6882 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,Z4195,Z380,Z380⟩,⟨(R u84 Z1239 84),Z5176,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R Z3025 u63 63),Z7262,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z564,Z4527,Z564,Z564⟩,⟨Z1408,(R (R Z5308 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,(R (R Z7444 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z982,Z4799,Z982,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5582 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6734,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,⟨(R Z1146 u94 94),Z5093,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1917 109),(R (R Z5734 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6949,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z5228,Z1309,Z1309⟩,⟨(R Z2158 u44 44),Z6078,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3158,(R (R Z7305 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4576 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R Z5456 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z6378,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z4824,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1753,Z5618,Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z309,Z4028,Z309,Z309⟩,⟨Z1178,(R (R Z5123 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1968,(R Z5789 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2921 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,(R (R Z4356 u56 56) u120 120),Z495,Z495⟩,⟨Z1343,Z5249,Z1343,Z1343⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R u127 Z3245 127),(R (R Z7402 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4628 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5483 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6451,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,Z7569,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7634,(R u1 Z4 1)⟩,⟨(R Z771 u80 80),Z4651,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5492,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6478,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u84 Z1035 84),Z4831,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1760,(R Z5626 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,Z4043,Z321,Z321⟩,⟨Z1184,Z5132,Z1184,Z1184⟩,⟨(R Z1973 u104 104),(R (R Z5798 u56 56) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2942 u125 125),(R (R Z7078 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z506 u76 76),Z4386,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1354 u94 94),Z5256,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2214 u44 44),Z6178,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7409 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7732 u64 64),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z4695 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),(R Z6565 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1091,Z4866,Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5675,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6845,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z354,Z4162,Z354,Z354⟩,⟨Z1215,Z5159,Z1215,Z1215⟩,⟨(R u40 Z2039 40),(R (R Z5858 u56 56) u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2991,(R (R Z7193 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z551,(R (R Z4455 u56 56) u120 120),Z551,Z551⟩,⟨Z1390,(R Z5285 u103 103),Z1390,Z1390⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6286,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3331,(R (R Z7431 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4769,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5559 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6682,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1122,Z5062,Z1122,Z1122⟩,⟨(R u108 Z1853 108),(R Z5717 u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2752,Z6927,Z2752,Z2752⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4222 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1255 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3044 127),(R Z7291 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4538 u56 56) u120 120),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R (R Z7451 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),Z4806,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5594 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3994,Z292,Z292⟩,⟨Z1154,Z5104,Z1154,Z1154⟩,⟨Z1931,(R (R Z5748 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2783 u120 120),Z6986,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z462 12),Z4330,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1321,Z5235,Z1321,Z1321⟩,⟨Z2170,Z6102,Z2170,Z2170⟩,⟨Z3195,Z7323,Z3195,Z3195⟩⟩,⟨⟨(R Z694 u16 16),Z4596,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),Z5467,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6402,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R Z7484 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R Z7659 u64 64),(R u1 Z18 1)⟩,⟨Z776,(R (R Z4660 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1503 29),Z5501,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6490 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3759,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1039 84),Z4839,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6813,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z4131,Z331,Z331⟩,⟨Z1191,Z5139,Z1191,Z1191⟩,⟨(R u40 Z1978 40),(R (R Z5807 u56 56) u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u60 Z2957 60),Z7091,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z510,Z4402,Z510,Z510⟩,⟨(R Z1359 u94 94),Z5263,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u108 Z2220 108),Z6198,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3294 127),(R (R Z7413 u16 16) u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7754,Z35⟩,⟨(R u84 Z921 84),(R (R Z4716 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z5535,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6582,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3821,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,Z4874,Z1102,Z1102⟩,⟨Z1822,(R Z5681 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6853,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u40 Z360 40),Z4172,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u84 Z1228 84),(R Z5165 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 Z2048 40),Z5962,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2995 u124 124),(R (R Z7199 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z557,Z4491,Z557,Z557⟩,⟨Z1395,(R Z5290 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R Z7435 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z4773,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1650,(R Z5564 u103 103),Z1650,Z1650⟩,⟨Z2522,Z6702,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨Z1131,Z5067,Z1131,Z1131⟩,⟨Z1860,(R (R Z5721 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2758 u56 56),(R (R Z6935 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4231,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z5216,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3061 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4555,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),Z5438,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,(R (R Z7457 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),Z4814,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1733,Z5608,Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6774,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z4013,Z296,Z296⟩,⟨Z1161,Z5110,Z1161,Z1161⟩,⟨(R u40 Z1940 40),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2787,Z7022,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z472 12),(R Z4338 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1328,(R Z5239 u103 103),Z1328,Z1328⟩,⟨(R u108 Z2176 108),Z6118,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3206 u94 94) u125 125),Z7367,(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R Z4606 u56 56) u120 120),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1472 29),(R Z5473 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),Z6426,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z7694,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4677 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z5516,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z6518,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3764,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1044 29),Z4850,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6829,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4138,Z343,Z343⟩,⟨Z1197,(R (R Z5144 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1990,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1990,Z1990⟩,⟨(R u60 Z2962 60),(R Z7162 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z516 12),Z4415,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1369,(R (R Z5273 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u108 Z2225 108),(R Z6231 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3317,(R (R Z7421 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7786 u64 64),(R u1 Z39 1)⟩,⟨Z926,Z4755,Z926,Z926⟩,⟨(R u93 Z1591 93),Z5544,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z6598 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨Z1111,(R (R Z4885 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u40 Z1830 40),Z5688,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2714 113),Z6874,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 Z369 40),Z4183,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u84 Z1233 84),(R Z5170 u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u40 Z2054 40) u56 56),Z5982,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u60 Z3002 60),(R Z7237 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4517,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R u45 Z2302 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3353,(R (R Z7441 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z972 84),Z4777,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5573 u56 56) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨(R Z1142 u94 94),Z5089,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1873 45),(R Z5727 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,(R (R Z6941 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4240 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2144,Z6058,Z2144,Z2144⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7302 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4560 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),Z5449,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,⟨Z3439,(R (R Z7474 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),(R Z4818 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1737,(R (R Z5613 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,(R Z4020 u103 103),Z300,Z300⟩,⟨Z1172,Z5118,Z1172,Z1172⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u127 Z2828 127),(R (R Z7068 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z484,Z4352,Z484,Z484⟩,⟨Z1337,(R (R Z5243 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨(R u127 Z3242 127),(R (R Z7399 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4623 u103 103),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1476 29),Z5479,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),Z6442,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3493,Z7552,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7704 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4687,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5524 u103 103),Z1553,Z1553⟩,⟨(R u108 Z2467 108),Z6550,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z189 u76 76),Z3793,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1076 93),Z4857,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),(R Z5664 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6836,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4152,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1201,Z5152,Z1201,Z1201⟩,⟨(R u40 Z2032 40),(R (R Z5839 u56 56) u120 120),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2979,(R (R Z7188 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z522 12),Z4442,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1383,Z5279,Z1383,Z1383⟩,⟨(R u108 Z2270 108),Z6246,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3323,(R (R Z7425 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7842 u64 64),(R u1 Z43 1)⟩,⟨Z936,(R Z4760 u103 103),Z936,Z936⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5552,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2513 113),Z6662,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z264,Z3860,Z264,Z264⟩,⟨Z1117,(R (R Z4899 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u108 Z1846 108),(R (R Z5698 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2731 u125 125),(R Z6883 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z382,Z4196,Z382,Z382⟩,⟨Z1241,(R (R Z5179 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3037 127),(R Z7264 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4531,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1409,(R Z5423 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3370,(R (R Z7447 u16 16) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z4800,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6743,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,Z3984,Z288,Z288⟩,⟨(R Z1147 u94 94),(R Z5094 u103 103),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1920 u103 103),Z5736,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6959,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1310,Z5229,Z1310,Z1310⟩,⟨(R Z2159 u44 44),Z6082,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3179 u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u84 Z1441 84),Z5459,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2333 45),Z6382,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R (R Z7479 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z4827,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1754,Z5619,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z310,(R (R Z4033 u56 56) u120 120),Z310,Z310⟩,⟨Z1179,Z5125,Z1179,Z1179⟩,⟨Z1969,(R Z5790 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z502,Z4363,Z502,Z502⟩,⟨Z1347,(R Z5250 u103 103),Z1347,Z1347⟩,⟨Z2209,Z6158,Z2209,Z2209⟩,⟨(R u127 Z3246 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6454,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,(R Z7596 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R Z7642 u64 64),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),Z4656,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5495 u56 56) u120 120),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2393 45),Z6482,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u12 Z150 12),Z3737,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u84 Z1036 84),(R (R Z4834 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1761,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2590 49),Z6797,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z323,Z4044,Z323,Z323⟩,⟨Z1186,Z5133,Z1186,Z1186⟩,⟨(R Z1974 u104 104),Z5800,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2946,(R (R Z7080 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u76 76),Z4388,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1355 u94 94),Z5259,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2217 108),Z6182,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7735,(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R (R Z4696 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5530,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),(R Z6566 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R Z4868 u103 103),Z1095,Z1095⟩,⟨Z1818,(R (R Z5676 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u84 Z2664 84),(R Z6847 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z356,Z4163,Z356,Z356⟩,⟨(R Z1222 u20 20),Z5160,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2041 40),(R (R Z5864 u56 56) u120 120),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2992,(R (R Z7196 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z554,Z4462,Z554,Z554⟩,⟨Z1392,(R Z5286 u103 103),Z1392,Z1392⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R Z6294 u16 16) u80 80),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3333,(R (R Z7432 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4770,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5560 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6686 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z273,Z3873,Z273,Z273⟩,⟨Z1124,Z5064,Z1124,Z1124⟩,⟨Z1854,Z5718,Z1854,Z1854⟩,⟨Z2754,(R (R Z6932 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z402 u104 104),(R Z4223 u103 103),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u29 Z1266 29),Z5211,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z6034,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3049 u124 124),(R (R Z7293 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4539 u56 56) u120 120),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1414,Z5433,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R Z6339 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),(R (R Z4809 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z4007,Z293,Z293⟩,⟨Z1155,Z5106,Z1155,Z1155⟩,⟨Z1934,(R (R Z5757 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2784 u120 120),Z6987,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z466,Z4332,Z466,Z466⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨Z3196,Z7334,Z3196,Z3196⟩⟩,⟨⟨(R Z695 u16 16),Z4599,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),Z5468,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),Z6406,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7688,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4666,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6494,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u84 Z173 84),Z3760,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1040 84),Z4840,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1770,(R (R Z5639 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6815,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,⟨Z1193,(R Z5140 u103 103),Z1193,Z1193⟩,⟨(R u40 Z1983 40),(R (R Z5812 u56 56) u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u60 Z2958 60),(R Z7094 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4406 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1360,(R (R Z5264 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u108 Z2222 108),Z6210,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3300 127),(R (R Z7414 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7758 u64 64),(R u1 Z36 1)⟩,⟨(R u84 Z922 84),Z4751,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6586,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1105,(R Z4876 u103 103),Z1105,Z1105⟩,⟨(R u40 Z1824 40),(R Z5682 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2688 49),(R Z6855 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4174 u56 56) u120 120),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1229,(R Z5166 u103 103),Z1229,Z1229⟩,⟨(R (R u40 Z2051 40) u56 56),(R (R Z5970 u16 16) u80 80),(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨(R Z2996 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z558,(R (R Z4498 u56 56) u120 120),Z558,Z558⟩,⟨Z1396,Z5293,Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R (R Z6303 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3341,(R (R Z7438 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z969 84),Z4774,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5567,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1133,Z5068,Z1133,Z1133⟩,⟨(R u108 Z1864 108),Z5723,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2759,(R (R Z6936 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z406,Z4235,Z406,Z406⟩,⟨(R u93 Z1287 93),Z5217,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6050,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3067 60),(R (R Z7297 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4556,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1420 60),(R (R Z5439 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,(R (R Z7458 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),Z4815,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1734,(R Z5609 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6776,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,Z4015,Z297,Z297⟩,⟨Z1167,(R (R Z5111 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1943,(R (R Z5770 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2803,(R Z7026 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R u12 Z474 12),(R Z4340 u103 103),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1330,Z5240,Z1330,Z1330⟩,⟨(R u108 Z2177 108),Z6122,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3207 u94 94) u125 125),Z7383,(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4607 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R Z7511 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R Z7696 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4678 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6526,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z180,Z3765,Z180,Z180⟩,⟨(R u29 Z1050 29),(R Z4851 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1791,(R Z5655 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z4141,Z347,Z347⟩,⟨Z1198,Z5146,Z1198,Z1198⟩,⟨Z1996,(R Z5826 u103 103),Z1996,Z1996⟩,⟨Z2965,(R Z7171 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z518 12),Z4428,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1374,Z5275,Z1374,Z1374⟩,⟨Z2235,(R (R Z6234 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3318,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R Z7793 u64 64),(R u1 Z40 1)⟩,⟨Z927,Z4757,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5547 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2510 113),(R Z6599 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3856,Z261,Z261⟩,⟨Z1113,Z4887,Z1113,Z1113⟩,⟨(R u40 Z1831 40),(R (R Z5689 u56 56) u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2719 113),Z6875,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 Z372 40),Z4184,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1235,Z5173,Z1235,Z1235⟩,⟨(R (R u40 Z2055 40) u56 56),Z5986,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u60 Z3007 60),Z7254,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4519,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1406,(R (R Z5299 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2304 45),(R (R Z6311 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3355,(R (R Z7442 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,⟨Z979,(R (R Z4780 u56 56) u120 120),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u94 94),Z5575,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u49 Z2527 49),Z6726,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3979,Z285,Z285⟩,⟨(R Z1143 u94 94),Z5090,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1905 109),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R Z6944 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4246,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7303 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4573 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5450 u56 56) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R Z7476 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),Z4820,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1749,Z5615,Z1749,Z1749⟩,⟨Z2575,(R (R Z6782 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z303,Z4023,Z303,Z303⟩,⟨Z1175,Z5121,Z1175,Z1175⟩,⟨Z1960,(R (R Z5779 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u127 Z2831 127),(R (R Z7069 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z491,(R (R Z4354 u56 56) u120 120),Z491,Z491⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2182,Z6146,Z2182,Z2182⟩,⟨(R u127 Z3243 127),(R (R Z7400 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z724,(R Z4624 u103 103),Z724,Z724⟩,⟨(R u29 Z1477 29),(R Z5481 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R Z6446 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,(R Z7556 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,Z7718,(R u65 Z27 65)⟩,⟨Z883,Z4688,Z883,Z883⟩,⟨(R u29 Z1554 29),Z5525,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2473 108),Z6554,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z4859,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),(R (R Z5668 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z6839,Z2626,Z2626⟩⟩,⟨⟨(R Z351 u103 103),Z4156,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1203,(R (R Z5153 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u40 Z2034 40),(R (R Z5843 u56 56) u120 120),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2982,(R (R Z7190 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z524,Z4443,Z524,Z524⟩,⟨Z1384,Z5280,Z1384,Z1384⟩,⟨(R u108 Z2273 108),Z6254,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3325,(R (R Z7428 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7852 u64 64),(R u1 Z44 1)⟩,⟨Z953,Z4761,Z953,Z953⟩,⟨Z1606,Z5554,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6666,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z3861,Z265,Z265⟩,⟨Z1118,Z5058,Z1118,Z1118⟩,⟨Z1847,Z5700,Z1847,Z1847⟩,⟨Z2734,(R (R Z6886 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z385,Z4198,Z385,Z385⟩,⟨(R u84 Z1244 84),Z5181,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2095 45),Z6010,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 Z3038 127),Z7278,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u12 Z568 12),Z4532,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1410,Z5425,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R Z6327 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R (R Z7448 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),Z4803,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5589,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6747 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3990,Z289,Z289⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨Z2780,Z6972,Z2780,Z2780⟩⟩,⟨⟨Z455,Z4316,Z455,Z455⟩,⟨Z1315,Z5230,Z1315,Z1315⟩,⟨(R u108 Z2164 108),Z6086,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3180 u64 64),Z7308,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z689,(R Z4590 u103 103),Z689,Z689⟩,⟨(R u84 Z1444 84),(R (R Z5460 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R (R Z7480 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),Z4828,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1755,(R (R Z5621 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,(R (R Z4034 u56 56) u120 120),Z315,Z315⟩,⟨Z1180,Z5127,Z1180,Z1180⟩,⟨Z1970,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2928 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z503,Z4374,Z503,Z503⟩,⟨Z1348,Z5252,Z1348,Z1348⟩,⟨(R Z2211 u44 44),Z6162,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3247 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5486 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6458,Z2382,Z2382⟩,⟨Z3501,(R Z7604 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3530,Z7647,(R u1 Z10 1)⟩,⟨(R Z773 u80 80),(R (R Z4658 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z5497,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6486,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u12 Z152 12),Z3756,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u84 Z1037 84),Z4836,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1762,(R Z5630 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2591 49),Z6801,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,Z4123,Z328,Z328⟩,⟨Z1187,(R (R Z5134 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1975,(R (R Z5803 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u60 Z2947 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4390 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1356 u94 94),(R Z5260 u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2218 108),Z6186,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7411 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7738,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4714 u56 56) u120 120),Z908,Z908⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),(R Z6567 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z4869,Z1096,Z1096⟩,⟨(R u40 Z1819 40),Z5678,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u84 Z2670 84),Z6850,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u40 Z357 40),Z4164,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5161 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u40 Z2043 40),Z5954,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2993 u124 124),(R (R Z7197 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,Z4472,Z555,Z555⟩,⟨Z1393,(R Z5287 u103 103),Z1393,Z1393⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R Z6298 u16 16) u80 80),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3335,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4771,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5561 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6690,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z275,Z3874,Z275,Z275⟩,⟨Z1125,(R Z5065 u103 103),Z1125,Z1125⟩,⟨(R u108 Z1858 108),Z5719,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2755 u56 56),(R (R Z6933 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4224 u103 103),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1278,Z5213,Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z6038,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3054 60),(R (R Z7294 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4547,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1416 12),Z5434,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,(R (R Z7455 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z4811,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6766,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,Z4008,Z294,Z294⟩,⟨Z1158,(R Z5107 u103 103),Z1158,Z1158⟩,⟨(R u40 Z1936 40),(R Z5761 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2785,Z6989,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z470 12),Z4334,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1323,Z5237,Z1323,Z1323⟩,⟨(R u108 Z2174 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3198,Z7350,Z3198,Z3198⟩⟩,⟨⟨Z696,Z4604,Z696,Z696⟩,⟨(R u29 Z1470 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),Z6410,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,(R (R Z7486 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7691,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4667,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5511,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z174,Z3762,Z174,Z174⟩,⟨(R u84 Z1041 84),(R Z4841 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1787,(R (R Z5643 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2605 113),(R Z6817 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨Z1195,Z5141,Z1195,Z1195⟩,⟨(R u40 Z1984 40),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u60 Z2959 60),(R Z7106 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,(R (R Z4407 u56 56) u120 120),Z512,Z512⟩,⟨Z1362,(R Z5269 u103 103),Z1362,Z1362⟩,⟨(R u108 Z2223 108),Z6218,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3306,(R (R Z7418 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R Z7768 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z923 84),Z4753,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5538 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2507 113),Z6590,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1107,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1107,Z1107⟩,⟨(R u40 Z1825 40),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2708 113),Z6869,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,(R (R Z4175 u56 56) u120 120),Z365,Z365⟩,⟨Z1230,(R Z5167 u103 103),Z1230,Z1230⟩,⟨(R u40 Z2052 40),Z5974,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2998 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4499 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1400,(R (R Z5294 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,(R (R Z7439 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4775,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1654 u94 94),(R (R Z5568 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1137,(R (R Z5069 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z1867 u104 104),(R Z5725 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2760 u56 56),(R (R Z6937 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4238 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z6054,Z2133,Z2133⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4558 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5441,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R (R Z7459 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z4816,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1735,Z5610,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z4016,Z298,Z298⟩,⟨Z1169,Z5115,Z1169,Z1169⟩,⟨Z1949,Z5772,Z1949,Z1949⟩,⟨Z2806,(R (R Z7038 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u12 Z475 12),Z4347,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1335,Z5241,Z1335,Z1335⟩,⟨(R u108 Z2178 108),Z6126,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3208 u94 94) u125 125),(R Z7387 u64 64),(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z4608 u56 56) u120 120),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1474 29),Z5476,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,Z7526,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,Z7699,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4679 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6534,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z183 84),Z3773,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1056 29),Z4852,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1800,Z5658,Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z6833,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4147,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1199,Z5148,Z1199,Z1199⟩,⟨Z2003,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2003,Z2003⟩,⟨Z2971,(R Z7172 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z519 12),Z4436,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1380,(R Z5277 u103 103),Z1380,Z1380⟩,⟨Z2241,Z6238,Z2241,Z2241⟩,⟨Z3319,(R (R Z7423 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R Z7796 u64 64),(R u1 Z41 1)⟩,⟨Z928,Z4758,Z928,Z928⟩,⟨(R u93 Z1593 93),Z5549,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,⟨Z1114,(R (R Z4890 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6880 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4194,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1238 84),(R (R Z5174 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u40 Z2056 40) u56 56),Z5990,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u60 Z3009 60),Z7259,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4524 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1407,(R (R Z5303 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u45 Z2305 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z980,Z4782,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5577 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3980,Z286,Z286⟩,⟨(R Z1145 u94 94),Z5092,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1906 109),Z5733,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R Z5227 u103 103),Z1307,Z1307⟩,⟨(R Z2157 u44 44),Z6066,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7304 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4575 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5455,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2331 45),Z6366,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R (R Z7477 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R (R Z4822 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1751,(R Z5617 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z4027,Z308,Z308⟩,⟨Z1177,Z5122,Z1177,Z1177⟩,⟨Z1967,(R (R Z5784 u56 56) u120 120),Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7070 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z492,(R (R Z4355 u56 56) u120 120),Z492,Z492⟩,⟨Z1342,Z5247,Z1342,Z1342⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨(R u127 Z3244 127),(R (R Z7401 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4627 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5482 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z6449,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,Z7567,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R Z7722 u64 64),(R u65 Z28 65)⟩,⟨(R Z904 u20 20),(R (R Z4693 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6558,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z218,Z3799,Z218,Z218⟩,⟨(R u93 Z1082 93),(R Z4860 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),(R Z5672 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6842,Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),(R Z4159 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1204,Z5155,Z1204,Z1204⟩,⟨(R u40 Z2035 40),(R (R Z5848 u56 56) u120 120),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2989,(R (R Z7191 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z531,Z4452,Z531,Z531⟩,⟨Z1385,(R (R Z5281 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u108 Z2279 108),Z6258,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3327,(R (R Z7429 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z4764 u56 56) u120 120),Z954,Z954⟩,⟨(R Z1627 u16 16),(R (R Z5555 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R Z6670 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z1119,Z5060,Z1119,Z1119⟩,⟨Z1848,(R (R Z5703 u56 56) u120 120),Z1848,Z1848⟩,⟨Z2742,(R (R Z6902 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z391,Z4212,Z391,Z391⟩,⟨(R Z1251 u120 120),(R (R Z5183 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2096 45),Z6014,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 Z3042 127),(R Z7282 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4534,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1411,Z5426,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z7449 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),Z4804,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5592,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3991,Z290,Z290⟩,⟨Z1149,(R (R Z5098 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u40 Z1925 40),(R (R Z5739 u56 56) u120 120),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2781 u120 120),(R Z6981 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1316,(R (R Z5231 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u108 Z2165 108),Z6090,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3181 u64 64),Z7311,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4591 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u84 Z1450 84),Z5464,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),Z6390,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R (R Z7481 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1033 84),Z4829,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z318,(R (R Z4035 u56 56) u120 120),Z318,Z318⟩,⟨Z1181,Z5129,Z1181,Z1181⟩,⟨(R Z1971 u104 104),(R Z5794 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z4378,Z504,Z504⟩,⟨Z1349,Z5253,Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z6170,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7407 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z750,(R (R (R Z4636 u56 56) u103 103) u120 120),Z750,Z750⟩,⟨(R u93 Z1493 93),Z5488,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6470,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7618,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39571 ok39571)
