import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s18140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527091329569755938856) (lf 57349) (lf 57349)) (node (lf 12416524453) (lf 6789149499130388987926) (lf 12416524453) (lf 12416524453)) (lf 59928551661581) (lf 3473693)) (node (node (lf 110511187370119) (lf 14362869824) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 9076689887159191650340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101321375) (lf 3309929)) (node (node (lf 10182836931262867980292) (lf 16845946950) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3825655849) (lf 7315742763) (lf 864783498371137576)) (node (node (lf 999903581552459926) (lf 91268592222216) (lf 999903581552459926) (lf 999903581552459926)) (lf 532543) (lf 2023543) (lf 1134992878205894684))) (node (node (node (lf 7158066364012550996100) (lf 1008905284120641580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 17181229094) (lf 11745452171) (lf 11745452171)) (lf 15101206733) (lf 3457321)) (node (node (lf 13624254603) (lf 138553499238524) (lf 13624254603) (lf 13624254603)) (lf 134702322573461) (lf 1892515) (lf 3219847)) (node (node (lf 100615582834835) (lf 1130533259848810532) (lf 100615582834835) (lf 100615582834835)) (lf 864792845495894168) (lf 16980484301) (lf 864786796906020910)) (node (node (lf 88255274414894044026257412) (lf 107761535320076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175926223028284) (lf 7852597305) (lf 15034024088))) (node (node (node (lf 11074117765) (lf 105564793733166) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 127557308317776) (lf 130303739076749) (lf 130303739076749)) (lf 1108007568553853078) (lf 3391803)) (node (node (lf 918820095354028164) (lf 1130537656016338952) (lf 918820095354028164) (lf 918820095354028164)) (lf 1499191) (lf 16443613413) (lf 94568939978796)) (node (node (lf 84122774184073) (lf 1130534360702631992) (lf 84122774184073) (lf 84122774184073)) (lf 2056383) (lf 17248919785) (lf 16912769148)) (node (node (lf 100617059377319) (lf 90169483231246) (lf 100617059377319) (lf 100617059377319)) (lf 1026930679425286276) (lf 9445872513899808129212) (lf 1008905283046899740))) (node (node (node (lf 10134560903) (lf 15033860148) (lf 10134560903) (lf 10134560903)) (node (lf 12953444521) (lf 17181884534) (lf 12953444521) (lf 12953444521)) (lf 9224371956932425629850) (lf 3342661)) (node (node (lf 95668115988618) (lf 1130531059349127182) (lf 95668115988618) (lf 95668115988618)) (lf 101717107859607) (lf 15638257863) (lf 918820090991370268)) (node (node (lf 10478020865789331144716) (lf 1130537660848177232) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8389107757) (lf 2007157) (lf 11543085072)) (node (node (lf 31338833158153) (lf 9002758783581515202574) (lf 31338833158153) (lf 31338833158153)) (lf 128106595147913) (lf 3547567) (lf 1008901984646184990)))) (node (node (node (node (lf 1138821) (lf 918844286421270568) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 108862657576996) (lf 128105521160357) (lf 128105521160357)) (lf 114912724033677) (lf 3473695)) (node (node (lf 110512261243017) (lf 13691846732) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140480991253) (lf 9076843020541638803512) (lf 29140480991253) (lf 29140480991253)) (lf 140752589668572) (lf 3309933)) (node (node (lf 99516339658901) (lf 16846274670) (lf 99516339658901) (lf 99516339658901)) (lf 4362543145) (lf 1941613) (lf 123156577935400)) (node (node (lf 319523) (lf 129751499767816) (lf 319523) (lf 319523)) (lf 516143) (lf 135805995245751) (lf 123156577845288))) (node (node (node (lf 4630585349) (lf 13423181868) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 127555697705016) (lf 33538124849165) (lf 33538124849165)) (lf 958533) (lf 3440941)) (node (node (lf 1155085) (lf 1130484879457419272) (lf 1155085) (lf 1155085)) (lf 101716973625493) (lf 8929278100447367282850) (lf 3473789)) (node (node (lf 118208171548823) (lf 1130504672680280102) (lf 118208171548823) (lf 118208171548823)) (lf 499755) (lf 1957999) (lf 864790095440904244)) (node (node (lf 125906229502117) (lf 129751768203276) (lf 125906229502117) (lf 125906229502117)) (lf 17248559295) (lf 2072827) (lf 1753240))) (node (node (node (lf 13221798021) (lf 1008918478394589230) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 129757942218856) (lf 61026049777679) (lf 61026049777679)) (lf 1827037) (lf 3350935)) (node (node (lf 1171471) (lf 1130494775330652172) (lf 1171471) (lf 1171471)) (lf 65424767508503) (lf 16443547813) (lf 15033720984)) (node (node (lf 84122707067016) (lf 1130531062973005892) (lf 84122707067016) (lf 84122707067016)) (lf 2056363) (lf 17248886993) (lf 14362542096)) (node (node (lf 6715398561535624495238) (lf 114358739402766) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1468229558381068294) (lf 210014640521278) (lf 1008911880116764700))) (node (node (node (lf 11208351879) (lf 1008911881861595190) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 8560036937906308562980) (lf 1581229) (lf 1581229)) (lf 8389369933) (lf 3260743)) (node (node (lf 44531361898505) (lf 1130504671472320532) (lf 44531361898505) (lf 44531361898505)) (lf 7010591510958326464662) (lf 16577781959) (lf 774708756708950046)) (node (node (lf 103914386137229) (lf 1130537662458789992) (lf 103914386137229) (lf 103914386137229)) (lf 16980123837) (lf 1024117) (lf 1135006070465789968)) (node (node (lf 10920724715757726105608) (lf 107762072190996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1044949476249747652) (lf 3326217) (lf 1008911880250982430)))) (node (node (node (node (lf 1138823) (lf 112161460944936) (lf 1138823) (lf 1138823)) (node (lf 15637749897) (lf 135250937036836) (lf 15637749897) (lf 15637749897)) (lf 8707800064226900869260) (lf 3227941)) (node (node (lf 7379454317793297612932) (lf 16913072252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93089501971846011145191444) (lf 1153055660595642472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 876645) (lf 3285391)) (node (node (lf 702645114753925252) (lf 16510050422) (lf 702645114753925252) (lf 702645114753925252)) (lf 106115288719513) (lf 13429788191944845590604) (lf 819749701120606252)) (node (node (lf 1368227) (lf 78074720927756) (lf 1368227) (lf 1368227)) (lf 12819292335) (lf 135805928128694) (lf 1135001674298916908))) (node (node (node (lf 2483200005) (lf 963882481986666540) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 135252279214136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 118211661586583) (lf 3408175)) (node (node (lf 42334217707533) (lf 1130494775062216712) (lf 42334217707533) (lf 42334217707533)) (lf 134702859460757) (lf 7852630117) (lf 3383707)) (node (node (lf 100615985488019) (lf 1130534359494672422) (lf 100615985488019) (lf 100615985488019)) (lf 11584834534455200006170) (lf 16040943791) (lf 918839888039215168)) (node (node (lf 8412526037914533249156) (lf 17181016076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1153027620231151800) (lf 1711436585662906428) (lf 138553498730620))) (node (node (node (lf 2617319431) (lf 1008906384169156660) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 17181769832) (lf 16040452267) (lf 16040452267)) (lf 1810587) (lf 3473729)) (node (node (lf 25840603766799) (lf 1130533258238197772) (lf 25840603766799) (lf 25840603766799)) (lf 65424633159703) (lf 7047274567) (lf 756694358065217564)) (node (node (lf 101165338624136) (lf 1130538759554515012) (lf 101165338624136) (lf 101165338624136)) (lf 4362575925) (lf 1153052362330144976) (lf 109961631989776)) (node (node (lf 8486322024707295297670) (lf 134149948997646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1035937878814244998) (lf 17248821441) (lf 963882480912924700))) (node (node (node (lf 13356032135) (lf 1008918478931460150) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 7305739405685070168100) (lf 3691421747) (lf 3691421747)) (lf 16980386013) (lf 3244369)) (node (node (lf 1204243) (lf 11007123492) (lf 1204243) (lf 1204243)) (lf 9076653869361651826838) (lf 1908841) (lf 864780749256523806)) (node (node (lf 990895282651873428) (lf 1130537662727225452) (lf 990895282651873428) (lf 990895282651873428)) (lf 12684992669) (lf 139104664576181) (lf 15034023952)) (node (node (lf 92919941079177) (lf 6125057704176870785044) (lf 92919941079177) (lf 92919941079177)) (lf 1044949476249747592) (lf 3457297) (lf 1008918477320847390)))) (node (node (node (node (lf 1204363) (lf 138549740404776) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 114360350015526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 22549241932) (lf 3227943)) (node (node (lf 1006739467) (lf 123159665279052) (lf 1006739467) (lf 1006739467)) (lf 101716973740197) (lf 1990885) (lf 3252619)) (node (node (lf 810733705035423876) (lf 2097403) (lf 810733705035423876) (lf 810733705035423876)) (lf 101716973658265) (lf 13429788191944442740780) (lf 123156846370860)) (node (node (lf 29140078370853) (lf 9002677717688710758412) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 974953) (lf 123157517369398))) (node (node (node (lf 10000343173) (lf 123159665016876) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 135253084520516) (lf 11611185293) (lf 11611185293)) (lf 1108007568553951430) (lf 3424565)) (node (node (lf 95118293049477) (lf 1130517864806744072) (lf 95118293049477) (lf 95118293049477)) (lf 9002857885867424759956) (lf 7852564517) (lf 10939990032)) (node (node (lf 7895918115861830975622) (lf 1130512370469748792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2056381) (lf 1958125) (lf 13691805772)) (node (node (lf 88859811120685952419553314) (lf 9002839847275296391180) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1630403) (lf 141304224719037) (lf 94568469331996))) (node (node (node (lf 2617434119) (lf 123158725558324) (lf 2617434119) (lf 2617434119)) (node (lf 16040452239) (lf 135255903092846) (lf 16040452239) (lf 16040452239)) (lf 1826971) (lf 3178821)) (node (node (lf 96217938911367) (lf 10403037198) (lf 96217938911367) (lf 96217938911367)) (lf 93696104730989123407757334) (lf 7986798663) (lf 819744752848519196)) (node (node (lf 1302683) (lf 1130534361642156102) (lf 1302683) (lf 1302683)) (lf 4094074925) (lf 16577896691) (lf 819747494782369808)) (node (node (lf 57727112241189) (lf 6789140487533087719438) (lf 57727112241189) (lf 57727112241189)) (lf 128106595147973) (lf 3195139) (lf 123159664885788))) (node (node (node (lf 9740061023700435124228) (lf 13423345728) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12148170899) (lf 7305793448880598712356) (lf 12148170899) (lf 12148170899)) (lf 16980353181) (lf 3162467)) (node (node (lf 12013707411) (lf 16845684774) (lf 12013707411) (lf 12013707411)) (lf 31339772813353) (lf 15638257865) (lf 774711505823563816)) (node (node (lf 10551960982613777399830) (lf 140754334679156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1564735) (lf 138554908754100) (lf 1835024)) (node (node (lf 15637749927) (lf 108861718052886) (lf 15637749927) (lf 15637749927)) (lf 1679437) (lf 3277079) (lf 1135030262003892254))))) (node (node (node (node (node (lf 548871) (lf 1008906383363850280) (lf 548871) (lf 548871)) (node (lf 11342749833) (lf 91270471270436) (lf 11342749833) (lf 11342749833)) (lf 100344827939109294114947084) (lf 3490077)) (node (node (lf 110512261111943) (lf 15033958464) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 9076843009546522525732) (lf 1482805) (lf 1482805)) (lf 14967038111) (lf 3342697)) (node (node (lf 86321931657363) (lf 16846028880) (lf 86321931657363) (lf 86321931657363)) (lf 35737953542185) (lf 7449960491) (lf 918826693899681832)) (node (node (lf 999903581552459918) (lf 101164197019656) (lf 999903581552459918) (lf 999903581552459918)) (lf 4228309039) (lf 974963) (lf 123155906756638))) (node (node (node (lf 872488965) (lf 1008906383632285740) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 107764488110136) (lf 15772016811) (lf 15772016811)) (lf 15101206729) (lf 3326251)) (node (node (lf 11476787339) (lf 137997836312584) (lf 11476787339) (lf 11476787339)) (lf 103916265447589) (lf 1990891) (lf 3375485)) (node (node (lf 118207768879251) (lf 1130534359360454692) (lf 118207768879251) (lf 118207768879251)) (lf 864792845361676440) (lf 16980484269) (lf 918829992434565166)) (node (node (lf 99517413531813) (lf 108861046964236) (lf 99517413531813) (lf 99517413531813)) (lf 175926223028280) (lf 958521) (lf 138551888117884))) (node (node (node (lf 13221601413) (lf 1008911881324724270) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 134154378182736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778333) (lf 3440955)) (node (node (lf 918828891447050372) (lf 1130538755527983112) (lf 918828891447050372) (lf 918828891447050372)) (lf 31339772796967) (lf 15906676933) (lf 98966986489908)) (node (node (lf 101715094462613) (lf 1130537659237564472) (lf 101715094462613) (lf 101715094462613)) (lf 1466539) (lf 1941737) (lf 85772107743248)) (node (node (lf 100616656707719) (lf 91268994875406) (lf 100616656707719) (lf 100616656707719)) (lf 1026932878448541828) (lf 9335178535360133824700) (lf 963870386284838940))) (node (node (node (lf 11208302727) (lf 1135030263480287284) (lf 11208302727) (lf 11208302727)) (node (lf 1433769) (lf 6789149506826970382372) (lf 1433769) (lf 1433769)) (lf 1810525) (lf 3162439)) (node (node (lf 95668115988614) (lf 1130533258372415502) (lf 95668115988614) (lf 95668115988614)) (lf 135802102669479) (lf 15638257831) (lf 10940022812)) (node (node (lf 10478164998020038606868) (lf 1130538760359821392) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8389107741) (lf 8389566579) (lf 123156845395984)) (node (node (lf 57728185999397) (lf 1153055654555844622) (lf 57728185999397) (lf 57728185999397)) (lf 114912455598217) (lf 3178761) (lf 1008905283181117470)))) (node (node (node (node (lf 1204357) (lf 13423149096) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 114360215797796) (lf 128104447385737) (lf 128104447385737)) (lf 130305886822541) (lf 3490079)) (node (node (lf 756688309476966532) (lf 123158994157644) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339638464533) (lf 9076897063737167347768) (lf 31339638464533) (lf 31339638464533)) (lf 1153045214564942032) (lf 3342701)) (node (node (lf 99516071190661) (lf 16375832692) (lf 99516071190661) (lf 99516071190661)) (lf 106115288719541) (lf 59930564993069) (lf 1134999476013858856)) (node (node (lf 352291) (lf 134149546344456) (lf 352291) (lf 352291)) (lf 516127) (lf 135805189939383) (lf 109962706747436))) (node (node (node (lf 1409392645) (lf 123158725492780) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723173) (lf 129754720993336) (lf 59927477723173) (lf 59927477723173)) (lf 565269) (lf 3457325)) (node (node (lf 24740957888523) (lf 1130485978969063432) (lf 24740957888523) (lf 24740957888523)) (lf 134702591025317) (lf 7315726437) (lf 3506557)) (node (node (lf 100615582834823) (lf 1130511269750145062) (lf 100615582834823) (lf 100615582834823)) (lf 516147) (lf 7449960495) (lf 117659825102900)) (node (node (lf 6641602578041397330052) (lf 130851279847436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953559225) (lf 2056435) (lf 1835160))) (node (node (node (lf 1105927) (lf 14362722350) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 130857453863016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1810643) (lf 3375425)) (node (node (lf 25839664226315) (lf 1130511268005314572) (lf 25839664226315) (lf 25839664226315)) (lf 65424633258023) (lf 15369543845) (lf 15033983128)) (node (node (lf 101165338640532) (lf 1130533261996294212) (lf 101165338640532) (lf 101165338640532)) (lf 2056347) (lf 2105577) (lf 15033630736)) (node (node (lf 8486322024707362447522) (lf 127552879132686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1468229558381068294) (lf 17249050849) (lf 918844285615964188))) (node (node (node (lf 13355835527) (lf 13423263798) (lf 13355835527) (lf 13355835527)) (node (lf 1581225) (lf 9076545771971115532324) (lf 1581225) (lf 1581225)) (lf 6241755165) (lf 3293511)) (node (node (lf 44531361882121) (lf 1130533258775068692) (lf 44531361882121) (lf 44531361882121)) (lf 9076653869361651925158) (lf 16577781927) (lf 783715955963707422)) (node (node (lf 121506572181645) (lf 1130538761970434152) (lf 121506572181645) (lf 121506572181645)) (lf 12685058221) (lf 8389566517) (lf 123158187737104)) (node (node (lf 10920940896786378440740) (lf 134150351650836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 936859236700815496) (lf 3244303) (lf 13423067166)))) (node (node (node (node (lf 1204359) (lf 1008918477991936040) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 17181212708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8707854109071898132620) (lf 3309861)) (node (node (lf 900812294652502150) (lf 138553499123836) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93091568025198314593337380) (lf 1153056760107286632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 106994141370981130044981282) (lf 3342703)) (node (node (lf 810733705035423890) (lf 16846340214) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717107875993) (lf 13429788191944845590572) (lf 864785697394393132)) (node (node (lf 1400995) (lf 6789041407241773760524) (lf 1400995) (lf 1400995)) (lf 12819292319) (lf 135805122822326) (lf 11678187566))) (node (node (node (lf 4630683653) (lf 1008918478260371500) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 17181376568) (lf 11611234469) (lf 11611234469)) (lf 135804116164759) (lf 3457327)) (node (node (lf 42334217805837) (lf 1130504670667014152) (lf 42334217805837) (lf 42334217805837)) (lf 134702322458773) (lf 7315693637) (lf 3408255)) (node (node (lf 100615985488007) (lf 1130537658029604902) (lf 100615985488007) (lf 100615985488007)) (lf 1564861) (lf 16040911023) (lf 12886237248)) (node (node (lf 8412526040113556504708) (lf 6789140486433576091660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 1711436585126035516) (lf 1008893188418813980))) (node (node (node (lf 4764803079) (lf 1008911881727377460) (lf 4764803079) (lf 4764803079)) (node (lf 12819226791) (lf 134156257230956) (lf 12819226791) (lf 12819226791)) (lf 1827027) (lf 3506497)) (node (node (lf 9961376916589078724614) (lf 1130537656284774412) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 93696104730989123407855654) (lf 7047274535) (lf 774708756574732316)) (node (node (lf 237595) (lf 1130517868967493702) (lf 237595) (lf 237595)) (lf 4362575917) (lf 7986913395) (lf 10469212176)) (node (node (lf 1384489) (lf 135249460641806) (lf 1384489) (lf 1384489)) (lf 8486466154191170060422) (lf 141304157438144) (lf 1008918477186629660))) (node (node (node (lf 1122313) (lf 15033876534) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 8560118002699601379364) (lf 7717953587) (lf 7717953587)) (lf 15101304989) (lf 3293521)) (node (node (lf 1543675923) (lf 16845668388) (lf 1543675923) (lf 1543675923)) (lf 9076653868811560468630) (lf 7047274537) (lf 918823944785068062)) (node (node (lf 990895282651873420) (lf 140754334613612) (lf 990895282651873420) (lf 990895282651873420)) (lf 16980091053) (lf 139104664461493) (lf 138551887888400)) (node (node (lf 128104447402149) (lf 8560027921910960783380) (lf 128104447402149) (lf 128104447402149)) (lf 1044949476249731208) (lf 3522833) (lf 9298077834343338311710)))) (node (node (node (node (lf 1335435) (lf 123159664984104) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 127554489745446) (lf 11745468587) (lf 11745468587)) (lf 184723389906960) (lf 3309863)) (node (node (lf 2885787659) (lf 1835222) (lf 2885787659) (lf 2885787659)) (lf 101716973740181) (lf 1876131) (lf 3424633)) (node (node (lf 1237015) (lf 1130494776941264932) (lf 1237015) (lf 1237015)) (lf 864792845495992488) (lf 16980484331) (lf 123158389948460)) (node (node (lf 55528894341157) (lf 90169349013516) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047702584) (lf 7986815033) (lf 12886147136))) (node (node (node (lf 11074084997) (lf 1135030262943416364) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 17181474884) (lf 15906218149) (lf 15906218149)) (lf 999917328870719638) (lf 3359031)) (node (node (lf 112710479093893) (lf 1130531058946473992) (lf 112710479093893) (lf 112710479093893)) (lf 9002839869819446395028) (lf 6778560549) (lf 10201096208)) (node (node (lf 7896026205551489900690) (lf 1130517868027969592) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1564851) (lf 1958121) (lf 123158993141827)) (node (node (lf 88859811084653856798556166) (lf 1153022669072302092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 9445872513900345131228) (lf 963864888726618140))) (node (node (node (lf 4764917767) (lf 112162266251316) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 17181818990) (lf 96218744414351) (lf 96218744414351)) (lf 2056403) (lf 3195205)) (node (node (lf 783713206178758790) (lf 16845488142) (lf 783713206178758790) (lf 783713206178758790)) (lf 101717107957927) (lf 7986798631) (lf 864780749122306076)) (node (node (lf 1269907) (lf 1130537660177088582) (lf 1269907) (lf 1269907)) (lf 4094074909) (lf 16443662515) (lf 864783491727163408)) (node (node (lf 31338833174537) (lf 8560027918612425900046) (lf 31338833174537) (lf 31338833174537)) (lf 110514274869385) (lf 3219847) (lf 1135030261869674524))) (node (node (node (lf 1188972292462395396) (lf 123158725656640) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16308936883) (lf 8560172045895129923620) (lf 16308936883) (lf 16308936883)) (lf 1826911) (lf 3195235)) (node (node (lf 7748434236364146507923) (lf 12349300792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655861) (lf 15638012073) (lf 783718705078321192)) (node (node (lf 10551960982613777399822) (lf 76974940848136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4362592311) (lf 134706416615604) (lf 16912449552)) (node (node (lf 101716168335497) (lf 135249997512726) (lf 101716168335497) (lf 101716168335497)) (lf 59928820162629) (lf 3375389) (lf 1008900885805629480))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564391079976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 101166076067876) (lf 15637749925) (lf 15637749925)) (lf 121510062301381) (lf 3359007)) (node (node (lf 110511187370117) (lf 138551351017536) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638579237) (lf 9076626837863919976486) (lf 31339638579237) (lf 31339638579237)) (lf 1153045214564942032) (lf 3195245)) (node (node (lf 99516071190675) (lf 16846225512) (lf 99516071190675) (lf 99516071190675)) (lf 4362543157) (lf 15906726059) (lf 11275624488)) (node (node (lf 8191210140077751713934) (lf 114358336749576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 516151) (lf 974903) (lf 109962438311976))) (node (node (node (lf 1409359877) (lf 1008911881190506540) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 108863999754296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 942163) (lf 3375405)) (node (node (lf 13624270987) (lf 1130480481410842632) (lf 13624270987) (lf 13624270987)) (lf 103916265447573) (lf 1925283) (lf 3391869)) (node (node (lf 87421443301511) (lf 1098968476816801819) (lf 87421443301511) (lf 87421443301511)) (lf 516157) (lf 139104127393965) (lf 11678277678)) (node (node (lf 125906229469349) (lf 114358605185036) (lf 125906229469349) (lf 125906229469349)) (lf 175926223011896) (lf 860217) (lf 13691453516))) (node (node (node (lf 11074183301) (lf 13423198254) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 135253889826896) (lf 1433647) (lf 1433647)) (lf 778315) (lf 3473723)) (node (node (lf 918828892453707914) (lf 10403020812) (lf 918828892453707914) (lf 918828892453707914)) (lf 31339772698647) (lf 15906676901) (lf 112161126023244)) (node (node (lf 101715094462601) (lf 140754334187576) (lf 101715094462601) (lf 101715094462601)) (lf 1466523) (lf 2105581) (lf 94568200896528)) (node (node (lf 100617059360903) (lf 101164599672846) (lf 100617059360903) (lf 100617059360903)) (lf 1630279) (lf 7986864191) (lf 1008906382558543900))) (node (node (node (lf 13355786375) (lf 900825490804703286) (lf 13355786375) (lf 13355786375)) (node (lf 1581231) (lf 7231871364596804927524) (lf 1581231) (lf 1581231)) (lf 1024093) (lf 3211591)) (node (node (lf 9346855575561) (lf 1130537656418992142) (lf 9346855575561) (lf 9346855575561)) (lf 135802102669463) (lf 16040911047) (lf 123155771842588)) (node (node (lf 10478164998020038606860) (lf 1130533264412213352) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953559221) (lf 958579) (lf 11677319184)) (node (node (lf 57727112224777) (lf 90169885884436) (lf 57727112224777) (lf 57727112224777)) (lf 128106595131529) (lf 3211529) (lf 1008906382692761630)))) (node (node (node (node (lf 1335429) (lf 117661167321128) (lf 1335429) (lf 1335429)) (node (lf 12416524425) (lf 127554355527716) (lf 12416524425) (lf 12416524425)) (lf 8707854109071898132676) (lf 3178789)) (node (node (lf 900803497552822404) (lf 1753288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864357) (lf 1153051260938453072) (lf 64325255864357) (lf 64325255864357)) (lf 140752589668560) (lf 3211631)) (node (node (lf 99516339626117) (lf 16846323828) (lf 99516339626117) (lf 99516339626117)) (lf 101717107974313) (lf 59930162339885) (lf 783720904101576748)) (node (node (lf 417827) (lf 135249057988616) (lf 417827) (lf 417827)) (lf 12953575607) (lf 135805928259798) (lf 11543969836))) (node (node (node (lf 2483134469) (lf 1135017068803883052) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 130854232637496) (lf 59926403915789) (lf 59926403915789)) (lf 958485) (lf 3506477)) (node (node (lf 24740957921293) (lf 16845438984) (lf 24740957921293) (lf 24740957921293)) (lf 134702591025301) (lf 7047258181) (lf 3539325)) (node (node (lf 118207768879239) (lf 1130531060959739942) (lf 118207768879239) (lf 118207768879239)) (lf 516139) (lf 7449927727) (lf 1135006073083625524)) (node (node (lf 8412526040113757855906) (lf 134149814779916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 17248559293) (lf 2056427) (lf 16912679036))) (node (node (node (lf 1006706695) (lf 15033810990) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 134155988795496) (lf 11745452199) (lf 11745452199)) (lf 1810635) (lf 3408193)) (node (node (lf 17043571204103) (lf 1130512367516958732) (lf 17043571204103) (lf 17043571204103)) (lf 65424633258007) (lf 9003074085041038983332) (lf 138549405089916)) (node (node (lf 828746454143238280) (lf 1130534361507938372) (lf 828746454143238280) (lf 828746454143238280)) (lf 9224227824150015983770) (lf 1908945) (lf 756690501989793808)) (node (node (lf 8486285992611741450374) (lf 129751902421006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023060679) (lf 17249050817) (lf 13423050780))) (node (node (node (lf 11208417415) (lf 117661167435830) (lf 11208417415) (lf 11208417415)) (node (lf 105564794618024) (lf 1153012775078117412) (lf 105564794618024) (lf 105564794618024)) (lf 8389369885) (lf 3342663)) (node (node (lf 1224988445433233416) (lf 1130537656821645332) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 9076653869361651925142) (lf 15503777959) (lf 810737553727979550)) (node (node (lf 846763051944411276) (lf 140754334580840) (lf 846763051944411276) (lf 846763051944411276)) (lf 12685058205) (lf 958517) (lf 112163608428560)) (node (node (lf 11342766245) (lf 135249863294996) (lf 11342766245) (lf 11342766245)) (lf 8560226109437932765320) (lf 3375377) (lf 123158725378078)))) (node (node (node (node (lf 1335431) (lf 9298077839840896450600) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 101166210285606) (lf 1400875) (lf 1400875)) (lf 8707854109071898083468) (lf 3162407)) (node (node (lf 900812294652502148) (lf 15034056780) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93091568025198314593337364) (lf 1153056760912593012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1892581) (lf 3482023)) (node (node (lf 810731505810817156) (lf 2097179) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115288703145) (lf 13429720636300764741676) (lf 11544059948)) (node (node (lf 1466531) (lf 81373255860236) (lf 1466531) (lf 1466531)) (lf 12819226783) (lf 7986913385) (lf 123156980498478))) (node (node (node (lf 4630814725) (lf 14362705964) (lf 4630814725) (lf 4630814725)) (node (lf 11611234445) (lf 127556503011396) (lf 11611234445) (lf 11611234445)) (lf 122609976533143) (lf 3506479)) (node (node (lf 95118293049483) (lf 1130511267736879112) (lf 95118293049483) (lf 95118293049483)) (lf 6936804533563976614036) (lf 7315693605) (lf 3506559)) (node (node (lf 118209782210711) (lf 1130538757541249062) (lf 118209782210711) (lf 118209782210711)) (lf 1548467) (lf 131407344877742) (lf 1638435)) (node (node (lf 1368103) (lf 8560027917512914272268) (lf 1368103) (lf 1368103)) (lf 581699) (lf 14020088509751603462204) (lf 1008898685977034780))) (node (node (node (lf 2617368583) (lf 13423247412) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 135255768875116) (lf 11745419407) (lf 11745419407)) (lf 1827019) (lf 3522881)) (node (node (lf 9961448974183116652550) (lf 1130538755796418572) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 93696104730989123407855638) (lf 7449927751) (lf 783715955829489692)) (node (node (lf 253979) (lf 1130531063107223622) (lf 253979) (lf 253979)) (lf 4362575901) (lf 7986896947) (lf 1134992876326060048)) (node (node (lf 31338833174565) (lf 17181032462) (lf 31338833174565) (lf 31338833174565)) (lf 1035945575395639430) (lf 3162371) (lf 14362574876))) (node (node (node (lf 22541129293831) (lf 123159665098806) (lf 22541129293831) (lf 22541129293831)) (node (lf 7717969971) (lf 8707691955289546227748) (lf 7717969971) (lf 7717969971)) (lf 16980353229) (lf 3318163)) (node (node (lf 3422740499) (lf 11140382747) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 7047258153) (lf 10940039198)) (node (node (lf 8117414155484147122316) (lf 1130537662861443182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16980091037) (lf 138554908754148) (lf 13690830864)) (node (node (lf 12416524455) (lf 90170020102166) (lf 12416524455) (lf 12416524455)) (lf 15772262603) (lf 3195157) (lf 14362591262)))) (node (node (node (node (lf 1597579) (lf 1135030262674980904) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 134151559610406) (lf 11611234443) (lf 11611234443)) (lf 123709085556937) (lf 3326247)) (node (node (lf 9597722763) (lf 16913186940) (lf 9597722763) (lf 9597722763)) (lf 134702591025331) (lf 1925351) (lf 3449251)) (node (node (lf 1252017190627065862) (lf 891802896575283236) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 864792845495992472) (lf 15906726061) (lf 1135001675037114412)) (node (node (lf 88255274378863047984037892) (lf 91268860657676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441187619047702584) (lf 974905) (lf 123158188458048))) (node (node (node (lf 13221568645) (lf 1008905284254859310) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 127556637229126) (lf 12684992653) (lf 12684992653)) (lf 1108007568553951382) (lf 3408183)) (node (node (lf 112711552966797) (lf 1130533257969762312) (lf 112711552966797) (lf 112711552966797)) (lf 9002857884217955877012) (lf 15638241477) (lf 1335312)) (node (node (lf 7896026202252887867526) (lf 1130531062167699512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564843) (lf 2105583) (lf 1835171)) (node (node (lf 88859811120682653817520134) (lf 1153055654421626892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 11953940561512599404548) (lf 9445872513900345131196) (lf 1008900885000323100))) (node (node (node (lf 4765048839) (lf 1008918478797242420) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 135256305746036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056395) (lf 3227973)) (node (node (lf 86871016292486) (lf 1130494775464869902) (lf 86871016292486) (lf 86871016292486)) (lf 101717107957911) (lf 6912794663) (lf 109962102800412)) (node (node (lf 1269899) (lf 140754334302278) (lf 1269899) (lf 1269899)) (lf 8389107765) (lf 16577880275) (lf 123156576927760)) (node (node (lf 57728185999399) (lf 9002749776382260445198) (lf 57728185999399) (lf 57728185999399)) (lf 128107132035271) (lf 3449251) (lf 1008898686111252510))) (node (node (node (lf 1188972292932182022) (lf 112163071557696) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12282388627) (lf 9076680879959936892964) (lf 12282388627) (lf 12282388627)) (lf 778271) (lf 3178857)) (node (node (lf 1220629) (lf 16845832248) (lf 1220629) (lf 1220629)) (lf 35737953558569) (lf 1049465172316979368) (lf 810740302842593320)) (node (node (lf 855771350710796430) (lf 78074452492296) (lf 855771350710796430) (lf 855771350710796430)) (lf 4362592303) (lf 1135041812513980596) (lf 774704908015599644)) (node (node (lf 128105521160359) (lf 6789140491931134230550) (lf 128105521160359) (lf 128105521160359)) (lf 44535388872717) (lf 3391773) (lf 1008901985317273640))))) (node (node (node (node (node (lf 1106053) (lf 1008911880922071080) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 107763145932836) (lf 101716168319113) (lf 101716168319113)) (lf 130306155323589) (lf 3408159)) (node (node (lf 110512261111941) (lf 1135030264285593664) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638579221) (lf 9003056044246666379320) (lf 31339638579221) (lf 31339638579221)) (lf 123709958095056) (lf 3244397)) (node (node (lf 99516339626131) (lf 16846258284) (lf 99516339626131) (lf 99516339626131)) (lf 3825639465) (lf 9224444023324234301610) (lf 117659019796520)) (node (node (lf 303139) (lf 127552476479496) (lf 303139) (lf 303139)) (lf 4228243487) (lf 7986896951) (lf 11275534376))) (node (node (node (lf 2483101701) (lf 918844286689706028) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 114361557975096) (lf 1417261) (lf 1417261)) (lf 16309215443) (lf 3391789)) (node (node (lf 7453250302387237781643) (lf 1130481580922486792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702859493557) (lf 1990819) (lf 3416479)) (node (node (lf 100615985504407) (lf 1130538757407031332) (lf 100615985504407) (lf 100615985504407)) (lf 499763) (lf 9298226494919463764140) (lf 123158389964846)) (node (node (lf 99517413499013) (lf 127552744914956) (lf 99517413499013) (lf 99517413499013)) (lf 12953575609) (lf 1693418338862825528) (lf 123158993764428))) (node (node (node (lf 13221666949) (lf 112161863598126) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 17181573200) (lf 61026049810471) (lf 61026049810471)) (lf 778267) (lf 3506491)) (node (node (lf 918828892453707908) (lf 16845471756) (lf 918828892453707908) (lf 918828892453707908)) (lf 65424767508519) (lf 16443547845) (lf 14362632344)) (node (node (lf 101715094446217) (lf 1130512371275055172) (lf 101715094446217) (lf 101715094446217)) (lf 1400987) (lf 1941713) (lf 1245200)) (node (node (lf 127005875298439) (lf 108861181181966) (lf 127005875298439) (lf 127005875298439)) (lf 179225160597510) (lf 210014640652350) (lf 105563585773596))) (node (node (node (lf 10134610055) (lf 963875885587890230) (lf 10134610055) (lf 10134610055)) (node (lf 1417385) (lf 7305658340891777351716) (lf 1417385) (lf 1417385)) (lf 761885) (lf 3227975)) (node (node (lf 44531361898509) (lf 1130494775867523092) (lf 44531361898509) (lf 44531361898509)) (lf 135801968320663) (lf 16040911015) (lf 756694358199435294)) (node (node (lf 85837127663780156267462668) (lf 1130534363923857512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12953559197) (lf 7852679221) (lf 123157382332432)) (node (node (lf 57728185999369) (lf 101165002326036) (lf 57728185999369) (lf 57728185999369)) (lf 128107132035209) (lf 3293449) (lf 105563719991326)))) (node (node (node (node (lf 1597573) (lf 123158725460008) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 134151425392676) (lf 15637881001) (lf 15637881001)) (lf 8117504253868195217548) (lf 3195173)) (node (node (lf 900812293645844612) (lf 1835208) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 9076897090125446414440) (lf 64324987297813) (lf 64324987297813)) (lf 140752589652176) (lf 3244399)) (node (node (lf 6641530511650192507012) (lf 16509747227) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 68726792233005) (lf 810742501865848876)) (node (node (lf 1351843) (lf 17180983304) (lf 1351843) (lf 1351843)) (lf 12953575583) (lf 135805928259766) (lf 123156846280748))) (node (node (node (lf 4630618117) (lf 112161729380396) (lf 4630618117) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 134152767569976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 7852302357) (lf 3359023)) (node (node (lf 42333143965709) (lf 1130493675550572552) (lf 42333143965709) (lf 42333143965709)) (lf 134702859460773) (lf 7047258149) (lf 3359103)) (node (node (lf 118209782161559) (lf 1130533259983028262) (lf 118209782161559) (lf 118209782161559)) (lf 417835) (lf 1648378493627318318) (lf 117659959320630)) (node (node (lf 8412490009117514285188) (lf 135249326424076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248559289) (lf 2072701) (lf 15034138776))) (node (node (node (lf 1543577607) (lf 1135030263077634094) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 135255500439656) (lf 11745452175) (lf 11745452175)) (lf 2056413) (lf 3440961)) (node (node (lf 25839664226311) (lf 1130531059214909452) (lf 25839664226311) (lf 25839664226311)) (lf 65425170161703) (lf 7449944167) (lf 734173611149213724)) (node (node (lf 101165338640520) (lf 1130537660042870852) (lf 101165338640520) (lf 101165338640520)) (lf 1548349) (lf 2105553) (lf 864776894657298448)) (node (node (lf 8486322021408760414342) (lf 130851414065166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 118210990497927) (lf 141304224555201) (lf 112160655638556))) (node (node (node (lf 13355901063) (lf 112162400469046) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 7231952429390097743908) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3391821)) (node (node (lf 1225023080250834952) (lf 10403102742) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 9076626847213796245654) (lf 9076870068535266164902) (lf 819744752982736926)) (node (node (lf 990878240020267148) (lf 1130534364192292972) (lf 990878240020267148) (lf 990878240020267148)) (lf 16980091061) (lf 8389566517) (lf 1638416)) (node (node (lf 101716168335525) (lf 17181081620) (lf 101716168335525) (lf 101716168335525)) (lf 1044945627757707400) (lf 3408145) (lf 112160789856286)))) (node (node (node (node (lf 1597575) (lf 15033761832) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 108862791794726) (lf 3154485291) (lf 3154485291)) (lf 1712209) (lf 3211559)) (node (node (lf 1138699) (lf 138552156323916) (lf 1138699) (lf 1138699)) (lf 93091568025198314593222676) (lf 1925349) (lf 3539315)) (node (node (lf 810733704834072708) (lf 2097307) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115288703129) (lf 13429788191944845393964) (lf 117659288231980)) (node (node (lf 1351717) (lf 6051198665889813790732) (lf 1351717) (lf 1351717)) (lf 864796144030826654) (lf 974965) (lf 123157383151668))) (node (node (node (lf 9463472261) (lf 15033794604) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 134153572876356) (lf 12684992677) (lf 12684992677)) (lf 135804116066455) (lf 3391797)) (node (node (lf 112710479093899) (lf 1130512367248523272) (lf 112710479093899) (lf 112710479093899)) (lf 9002857885867424759972) (lf 7852564549) (lf 10200834064)) (node (node (lf 6715326495144419672198) (lf 1130511270958104632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548459) (lf 17248936173) (lf 1638595)) (node (node (lf 30239724216359) (lf 7674674273965792755724) (lf 30239724216359) (lf 30239724216359)) (lf 1614019) (lf 141304224719085) (lf 900814493943431196))) (node (node (node (lf 4764852231) (lf 117661167419444) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 17181802604) (lf 16040452263) (lf 16040452263)) (lf 2056415) (lf 3547567)) (node (node (lf 96217938911371) (lf 140754333827084) (lf 96217938911371) (lf 96217938911371)) (lf 93696104703966975552176150) (lf 7449927719) (lf 810737553593761820)) (node (node (lf 1286299) (lf 1130533262130511942) (lf 1286299) (lf 1286299)) (lf 8389140541) (lf 13651122103080490516530) (lf 756691601501437968)) (node (node (lf 22542605918217) (lf 6125057700878335901710) (lf 22542605918217) (lf 22542605918217)) (lf 114912455614661) (lf 3187075) (lf 15033663516))) (node (node (node (lf 1188959098322862084) (lf 1135030263614505014) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282405043) (lf 9076626836764408348708) (lf 12282405043) (lf 12282405043)) (lf 14832738461) (lf 3514795)) (node (node (lf 10134659219) (lf 11141341222) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 1621353597059760168) (lf 117658684211230)) (node (node (lf 1302559) (lf 1130538762775740532) (lf 1302559) (lf 1302559)) (lf 9298023808193998979228) (lf 1135041812513980596) (lf 1753104)) (node (node (lf 11342766217) (lf 91269531746326) (lf 11342766217) (lf 11342766217)) (lf 13758980235) (lf 3211543) (lf 15033679902)))) (node (node (node (node (lf 1335443) (lf 1008901985585709100) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 135251071254566) (lf 15772000427) (lf 15772000427)) (lf 14027432137) (lf 3375401)) (node (node (lf 11476770955) (lf 16913268860) (lf 11476770955) (lf 11476770955)) (lf 134702322573477) (lf 1990887) (lf 3187075)) (node (node (lf 1252030384766599174) (lf 1130512369127571492) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 833265998702641304) (lf 15906676909) (lf 810743601377476654)) (node (node (lf 88255274414891845003001860) (lf 101164465455116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1441187619047702584) (lf 958569) (lf 1638552))) (node (node (node (lf 10000375941) (lf 1008906383766503470) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 135253218738246) (lf 15906218125) (lf 15906218125)) (lf 1108003719927611542) (lf 3359035)) (node (node (lf 774704907278172292) (lf 1130534357481406472) (lf 774704907278172292) (lf 774704907278172292)) (lf 9002857885867424645268) (lf 15638241445) (lf 89620667891740)) (node (node (lf 7896026205551489900678) (lf 1130533261190987832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1564827) (lf 1958097) (lf 1835203)) (node (node (lf 88859811120685952352403462) (lf 82472901722126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 9445872513900345000124) (lf 1008901984511967260))) (node (node (node (lf 9597689991) (lf 14362771508) (lf 9597689991) (lf 9597689991)) (node (lf 1433773) (lf 17181868148) (lf 1433773) (lf 1433773)) (lf 1663131) (lf 3293509)) (node (node (lf 95667109314694) (lf 1130511268139532302) (lf 95667109314694) (lf 95667109314694)) (lf 105015777091751) (lf 16577798375) (lf 918823944650850332)) (node (node (lf 1286173) (lf 1130531063778312272) (lf 1286173) (lf 1286173)) (lf 4094009373) (lf 9224480056519836713138) (lf 109962705862672)) (node (node (lf 57727112241161) (lf 6789149494732342476814) (lf 57727112241161) (lf 57727112241161)) (lf 114912455614601) (lf 3514795) (lf 1008900885134540830))) (node (node (node (lf 1188972292932182020) (lf 1008918479602548800) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16308953267) (lf 8560181053094384680996) (lf 16308953267) (lf 16308953267)) (lf 15101321431) (lf 3211625)) (node (node (lf 3557007381) (lf 16845930564) (lf 3557007381) (lf 3557007381)) (lf 4362543159) (lf 7449976939) (lf 819747502097350696)) (node (node (lf 999886538786652302) (lf 90169080578056) (lf 999886538786652302) (lf 999886538786652302)) (lf 4362592287) (lf 138554908639412) (lf 123155772538908)) (node (node (lf 128104447402121) (lf 8560027923010472411158) (lf 128104447402121) (lf 128104447402121)) (lf 59928820162573) (lf 3440925) (lf 1008905283852206120))))))
set_option maxRecDepth 524288 in
private def p18140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c1a64b4d8a8a090a5a5c3af06412d2625384a10b1927e64fc84f695b7022c00480de85cf06441738ada968f07f43324b4583220b8c27581ca839f06440e781cd05b60932588c47716212ca60c88b28968707d45654b41955e0e6a569c07115a506f60c481bc965b06242698b2c967f0dbc1a64b3d83ea0b841904b3b848a2bfa565c19115952ce6012807a95970b8456544db8ab2131c26d4b3785821642594c4eb16511a0e2f4868309ed047e079811e8123051c04846a1877201bc21b83d287a30ee403283d08d0b1a84342468f8d321a3a048c03901211a4e30e86490d2518fe358863f06612cd6122826c81ab035433d4b3380ee0f1e2f486490cda0ed41e343cb876a076c26e83cb058a2c82598c5590b1d2cbe0c88aca89fb050404843c1876e0f021e5cb1b0795035606a85eb0ccd07fe27181ff07ca13f2596c2c5037901fe0c4807e95df13fc28a44d984aa2bba168c3b505a213645908b1b963619aa33dc4d515c1124e350867b09252cae0c881ce89fb12f427e44db855a15ea163c18900a201fe26d82c680fb01f4000807e96530b8c0e74ae982862ba221ac43508c12c9e2fe8606964b088c1a64b238ab21632590c18909ba06f203ac4e300e92c7e12b8aee847b08f411a834c963b196c3324b1b8cea186a251c23f0816030a220c4a30ae910fe21f845308812b760388adc8cab0edc32a44d989b20f2a2f3c6750bcd0bc6274806507a50bbe177833b05e11a4601b8afa84f715d413d85788bd71a642f545f9942e01ea15fc6910bf10aee15f833505752c6623f8486959701c45654b178252120c21e413f806e022c00880c2827704fc009813a962b2c5458b8a0d03c228a258bc1e503ce281258ac9871306078c4bf4b1394be284c14789ee8aff063c02081aa8af315fc24c85789623006405b8aa2961f11c421185cb09152c3623480b1040e143c1188b0b8d5218ae34a862a9613132c0d94b07813a02fa582c5590aed2c0e1c882e88cc703dc09c43c9876a13dc33e869f0cc60f22580c0b10fa51a0e3248682833b061c016822d03392bfe04e80de95fb027406d4afb813a030a2c9c5a90ba516462c8849f0b252be606f821d013a090a247c3b708de0f0a246c48f0892123257bc3b7098e0f0a57ac58f0b1a0b9c21d417382ae05ca579c481090d2bc60c9821d004127de02989f6858f0b1c0de4aed802a12a2575c4dd15c30ed41e44a8b8b3e16945454ad184ee0d3250bc6150bc51da62b685690ed127e630a867c8ce719d433949f7876a0f2403c88ef8cc61a7c2f1469b8026006406e455d895216ac2ae84608cf3061c01684af034117761be839c8bb7177434d43bd87660ef22ecc69f0cc517060c3819c88670ecc25683bc818f04a42418184818b031400480c687bb0e4c33c43d586fa2baa103c3610a1e16ca0c0c1590301046623a85c08227044c0058118812b063c01d84c90556081c0d84093812a001c04941fd800a176c2ec41f9886611820e8c06f077210dc27483d480eb064417081fd039d012e027805100a601340258075138e27e450b825503222bbc51e81d109d628fc2cd8a2503ea0b840e441d195de28f40c883dd03a22894173859b147d038e257819c80eb013c028804d00960ee403a88ef137e27dc12a84ed01c60f5456884830726060203ac0eb00a2013402580751392286412a84ed15de2b441ee8a4105ce289c2cd8a4480eb01d4028804d00962b8427683dd03f22bcc5778ae795ce272a0fcc4ed07ba09540fc8ae78b4a27121eec19115e107e60c884ed04aa272c1ee81f915ce2bb2579cad109da0ee4071813507a92bc60fa82e1039d2b9e57381ce95df064427181f903992bb61dc83dd09c20f4a575c35707412ba607b813c95cf04bc3c24ae180962b8450d83b915d20f542748ae695d3012c5708a1b086e2b9e2cc8a1e95cb0a7c157834c95c70f6412945f58d4217d232fc6750cbd183e350860e95c30f74129c4e115bd029e0ae80a6849b094c126834c814b029406e4adf87720f4256ec3b915b9096e12d834c95bb13b41e84adb89d6073a09bc0f7026d2b6620e848695af13a456ac3b907a92b4e1dc84ed07a92b1e0ab8ac695a3064427681d0958b055c56246878d321a1a567c5590ae92b362d485c08cb71a8432d4acb89da073a564c6870d321972313c6a70c4d2afe0ab8abe958f11dc562c36702e502f623b80bc958718e434e85fe957f11e455f4ac18cb61a8433f4abf86ea05ca55ec4950b1d2aee2cf85a314512ae651785a514991aae1d286aa95630d6c5584ab7817605ca55ac193032a0d32559c5a906e614942e14ab188da15ac2d84aaf8c9a17f635385fc955b2aa41ce482d86ae0d4c41646378d4e18da10dc27704360dac1a64aab82a611b40b14aa98d4a1932553c36d154b04240b84aa382e605bc1b68114954311b42d8467982b2049c0c04655898e0f02306c60d0c2b1a7c30a40e181c2004407145e18bc219522ebc5d70cf2124a54fc12b029d18ce34a86328c5f1ac43174a9d81ee00820c1c15903051a9635386a49537192c302c6b10c091ad635a860b8cee182a357c6b10d5d2a66249867d0d3e19e21b8c6af0d62192a05ec157017a0dc40b9465386fa177e1aa8153074202b43298165074b177c30143a38bfa1a9c2f7417182ae05c2192c3a5064a0e8a54bc08902a1) (ReplayFast.packedGroup 6 0x118254ec06715392b5e2bd857504ee2cfa025c07b009601f2051c00901462b940d84acb8c7e18941184ac1808206ba541c3a9069929ce2658a7284130114104455b8906060a140c55b050127c6265804913e1086e0e6821b16552a0600381ae94ff011426482b3036129f62658049078529ee326839e94f300a403d4a7783de2b2a53ac201055606c2539c04907811a0e341807894e3095457f4a6f84920b521e4c4cf07911956023865493e707cc4f94209841212fc536c2a9036129ae0388ae294d312ec1de43f587ea141a533c06715f1299603881ce942f135c02880e9049201e450b81ba94c701b44f94a09846e073c24a81b1035e0a64119824d069a0b7c0e44237846e0a8c0d54a0789da07324ffc233069919ee026867b11de01da4fec3bd158213da4fac4490879114e25f81ae886b114c2434431886210d24f9c4e3097e27c659581cd0362086c0d743e3807a0f8c04749db899606ba4dac239035d2236030814501151aee1da8b470bd51ae601d81aa8d6f183c17d819e8d2f018c0fb808a87c301941f0808e8d2700f41f2808e8cc704241b6847702e118f601a84af09ee19fc32d860f077a17041fc82270d210b5626981df03750a262f285e30c1e18540cf85c1037606f41ac8289042e0e0c2ea863d05a9105602881df16711046208844d08291916010813101b5188e54186988bd7016c57045058a0a0b9226dc62b0c450b4613b82b4844713ac0e640d3844612a2002c00501a60b42251cb1d0cf50eee2dc857885cb027c11242d1941a07442cc8b29142107f623b8b5481e319642ec8aea800b270400280d38a96284a03fc693037d00ae1fd8432800b0014078888d07760fa4506859f0b32284403f8a0e800b0014501888d078a0fa450681d10b32167c5088a0f09b62bac33482bf00ae28342cc89f513ca284459b811e800b00140fe802b14d216942cc8a6314d6034c536402b941601840418aa3076a2bac33286670bd600aa0fec14503a328342d28a0481e3223407883e914f601942cc8ad714f903c644683db1411034e1728b4a805701540c4899b0132034c0bb81390cc603c401589e4819701645964087875e284a041c03701150016108800480ff13a45914005911a020c0e9820d000a021c5348a73163601fc53f4087800a2234043820d0b4a298a043c20d03a616940438a7105a21a7459b8a76810f020c03fcad70d2d0016106800513b616944ec4005841a00144ff85a513f90016106888d010602240e981d1000a01fc53f8a6914f60ed402b8aeb03122d6434e86650cda0b0430e813d037603c407b89f3006607f4065874680ff074c03f8a6714ca015c26886b915c101fe0e98b5900fe29c435d8a6e80ff01540e98087037a01fc16084a315d6176433e869f0b2229f2251c5911501021e30d86150c8a19f4575869f14f100160e88005111a283410680830112021c0e985a514e2298c2688aeb0d3a1764160867d027a00642518a75095613da0e8c20d03a21a5a09dc46f08190016106888d0112074c50580050d6e04ea4cbc4d10d772bac35cc5d90cfa1a7a35bc1d30112169435b413b94e2298c09d89b28d6f29fc53489b50277015404c80e715d61a7433382c10bd604ec0bb80d2800b083444680830112021c50583db15460ee435c8005027204f4010839303a2060c5a88455014d001635b86bb01e203dc5038b5b13e2265c4f98055013200bc0024b5b8856281a34cc02f0d312d6626984dd14fd2d5e03181f7011d2d561b3817096a70e3c0be4b1b858a1a72586c27d01f505be23b816e800b001434c4af588aa121a55dc1f700c619d255cc6410cb92ade240817e8d2f1a5c53b859914e5247648e891f08c10016002865895472704073899a95072b0434f46b18c0a05e2353c4d115c11a7e25684f68d3b2bac58d8b208d330ff4219402b805607f234bc59d0b4a2a0a34ac481030519d612b84e7039919c62758af4839f07d40e7466f82ae2a8a26ac4d50a5d0f2e02e83ca8cd70d84586465795762ae2323c0370c8d0b4602e82d081c7061c071416382a6058a0bdc15502f5192623b8ab68343061c0d0419f830e067a0b2c15302c9059e0a9816682c3054c0b0417982aa05e20dfc189037d06ee0c481ba837306240dc45f38cae17ca10cc649043117a632485e88c8b19d433546218d2a18822f8c6950be118e634e86388bab1a9c2ea46438d4e19ba31dc6b10c75190634c8670800b1a7c00245578d2e155a198c6430661188e32283308bab190419842198c460862002c5d5000919ee02b867a9643017459042f187720bc2584c18f1611067625a819c95d7017457540c782b2031a08cc5a9023103ee0ad80fa8abf16ac2af4225832608920e6c1910399072e0c881ca82db055c0b6416f82ae05ba0bac15702e906ce0c781b28363063c0d841ad831e06b20d7c18f035d07260c881c887870edc1e145078b5a141a2dfc5a90b7d16f62d485bc8b7716a42dd43d387720f4a140c195050106ae0c781aa82ff05640bf418582b206120bec15902f9170e2d485c295430d8c55042e780da0b9a350c4e90d4101d6036807489b301a426c4ab388ea2aca5a8c343067a0baa3acc5850eb12d3e0fd8aca8cef0a841a64647841a022a10dc3910435180e30183310cee191a594c06303f62ca230ec6490c392cb60ee8b2c85b7)) (q (ReplayFast.packedGroup 6 0x1efa0d2c35706fa2e9c1ea87bd0c961934236862f0bfa1a945b78c190496058c2d885b3066e20cc07e85610a120fd415d81a50e3131665fe883898971f7c5fe87b29893207c5fe87be8d17312c4114515906e2ff43eb45018c7618bc0db82fd1891062e280818b0d16145262bc64d0c96054c5b7826f0c7d0b4e197824705a505ee1c3817a98ab060c0208afa98a7198c43f40d781b2035a628c9c517362852355c6ab1541313e3158600989b038460689c498972ff43e24c4996da0cbc1254c478f8a2fa44384c458f7e2fa4424472795fa001c57d47198e3212a410b87269887060c04e8c0a974f0df41ea8217174e192a564cac90a290436083810d0041310617f8798987f2abc1d04c3d95360e8261dc545082530e61848788986f0df41bf87e0986b0bfc51943f787ee302a619c87305fa205a1a3c343066e0d1c06940d781ae0082618c56914bd1c6e15b82b9008a06ba38cc7190e3612a2617c279004130b632685fd17f930ae05481749853041c010445f869a0854118445188a2117c5ee8412984f290450581d9143130964e189c103b2272a611c04307e5307e0b88c1f02e5034e55a80d30699114e020845298270df46094c218c9a1a945b04c1f807e030a60ecbfd18372abc1924c198d4a17f41038be90f79305e0db89c2982b27044e581e503b225f460389c298270dec41f4c1181a205ea4ffc0e1181a275233cc227139e272c4e489cd11b213fc25589ff1382079407683ff0cf21454343861094cf06045338182981b30344264c0f90262fa43da4c0d81a21fda605c1810306019c06f49ff86d60a644ff4c0980860f0a603c06303912dce2878b728c1b067c30681bc980b19342fe8be898070d5c103866b0d5a0cb4600c5e107412ffe10f8506936b01044da4bfd88da2ef25e7c34304852dce05882308a670db40b845318a6214cc25440a382ba028a504c1ef1411281e2698a0694cb01445e74827805a209a531c4ed14c9035602b80d483e707cc5314b1180122c424fcc4b913f12d8e23e8b6296e30db45b84a6f86e62dca025c023009508660288a6e8317062c10c4bc786be2f1a5fac47d17e92fb61b18bec94e301a45384a69806a29a25e4c4c9179104de0a181368b6b0d842da4237840208da5f3c38f0d292a2e2cc8a8a8c93055c32440f9854203e25ddc4c717cd276e02489da971f0da45c74ae588f22eea105c20b15c92c260248b0897f30e2c30286af17f12fee1c78bbe97f311f45fa81790b02046c21e4b8b971608ba5e3c46b178d2fde0b98bb301852fd61c585c896df0d8c23685fd0d4a058c5b78aa0890b11bc210848497e7119c5de4be988d62fa25f8c4810ba2122a5f7c12707260ba25b0c35716c12fb6236816497d711dc0b945258a4a04625f4c0af02c90b6601d820317210b5e01484d115f10a0616c832b05ad03e607c828085ab014416a4be7808e0f0a4fcc28f033d0f2602e83c88b8327e40dd44bb806a12ec2e04aed802e2bb2120c04104812f960248b9097c704bc0a54be18282022a120c4c5048206ba5c8c23b172129d62648a7497bf1b54056870c97bb117c0ab845102ba031405f8043081901f60f3807c97b7135c0ec862297b311f40bd4a078956077c27b476d8a8a245a3afc071140d1d463b6875101661d7a54cc04515312f5e0298ae097ab0acc08b4bd385c6163a5e8c1e100f52f3e0ed807a979b09244234827979a06723dbc75f0f6e02bc4134bcd8c26179c0254bcb86fe0e7a4f8c4ed00e227c25e4c2ab03592f1e059816497672afc01f8ba895330acc5d9450d8ae215cc254450b8a1a142c54c4bc58726120c09a81809787127c24a857a97830e4c093817c82ff120c094817e977f120c0948180977b0d7c05681648387070c1774a99953213da5ddc3750b7d2e1623c8b84975311e45d44b7f860a2dfa5dcc10905752ede23c83750b7e15142e14bb58c722e525d9c4c903652eae23c8baa97270db45c94bb1825a053a5d7c6a516bd2eb62398aa6975704245d4c37502e12e3e2388b8e974f18bc1254b83970608ba5d2c4eb03952e8e10b866a97430da42e78b1c973f0da45664b9d86ca0c5c1d84b9b80d207225ccc0b304612e5e31c8292972b0d640cc8307052d2e4e084816c972313140d74b6f81fa2dba5c7c5cf159904de170806d026d18d626281ac8c17182c31a4b8d836e092a5c5c32f05252e261b383b0970f132426285c28b6b143c23485b4970b0dd4566420788d2081a5bfc35316fe19341ce832d065608c414a8b838c7218a25bfc6270c6e2dfa5c0c47f09152dfe118832f052907160e28b028a3f0e041ce451d8a3e14742544b6986e62da25bec30307392dee55485b096f30d5c55685b096ef1a8c3578b5b88fa2d6a5b4c47116d12dd62a7848696d3172c5b44b73957e11e411f8acc96e3042415c4b6f8ac20ae25b6c1b705a521b62c2886c96d711fc2444b698a462b325b3c2ad0af12d9624083dc96c70e2c2e486b502f52d8623285690b612d7e2b48aa096bb11cc5aa4b5b870a16142e44b5984e218fa5a8c0ff02cd2d2e27181ca87a313a41e84b47899206b259fc04503552ce608d858105d92cde25f81ac965b11cc5624b29835a06ac24a800703992c8e2398172963b0e3418883b09637014426e8af980f623bc5704ae5897e118601d81ae82d700fc08b815702d6) (ReplayFast.packedGroup 6 0x30e41c9852306d60c9c23c8ba914de170c159854b162a28145148c0715550c9e24f82690a46299c10f8883187228ac1c985af044e28cc29e854f0a960c945168a271452192c32684ff095618ec2fe85130d1219cc193841917d21dfa555c1d91429087e1348a67043e1e72533c2690b4f005c44141c78a1a00840e381330e7504ae09581c4868730e43ce40c797d202bc19480c684eb0e3c1d841a78b4e09d403083430106022c0d38039183126fe1b5834d04660ad24dbc3010f3105e623e838b04ee0bac39d8581023605e23f8c36317d11f661b18aaa8f5f034460b473b84ee0ba2372c18100ce060a370c08b010600e40b6467995fe05f2327c575056d028e05180da8b8f200c55287dd0b0a2d8a09ec5a7111a0184004800b0b8e04f2321c4eb00d20732164c2c913a50e8e5f683a301d9188631081e103b6280a310c98103aa25fa2fbc5f703ba076c4c345f79436079c4c045db83c6286a24fc269093d171e2418c0a8b4f05f402f8ada84eb0dac03082750115164e0f18a0284eb069c13a452d80d201b44df449f893e220a28cc0610279088e03182228a2f018c59545018602285227acc010d59127e44f844786ae062e1c0818a888b16cc3fc44038f2a16cc3c18bc50f5d0a06057849084eb00e415a421f9872313210dc79905fa1e220f5cba710ed06a61ab85b083470a0c0708c0d0cf106362e98a32830b164c48c4017802e04245d48c56823b18ac30440f5888e1722067c7df0b66207a063c0ed03b6092a04dc64b0649005e00b809b07020e8432685fd0fae119c5de883681370d541a987bc802f005c62b809b018e097c187831905ea089c1b783810a020c94325864d0ca2193c30286af0c7617f432186210bb60c9c6238c0f188a16140db8c5b0b662db42e38281019e09bc0c680f504ea14ac296811d0bee061415e85610b4e13d4249873b17d21b920c2c685188e16142e48443088a0bd40cb81eb03d213d407280e90926144c35a84030dc1031e62b8523002e0c3c18c836f0a4a11d455982ab04be0bd4192864d0bfa192c31d8327102e031c05486b50fad031e063854b01c2303460a40c7969a0cf42a7841308aa299a00bc25f04ce315c0d1851704ee148c07e836f0b5226dc063851902b2049c5f7839305da06441a684eb043e086c00b80690a1a061422485c2818f09dc1c083250c96193430285fd018e0d543df85b30fb21ecc241812917de0e4c0c282ed00d2162c0e640c784ee0dbc2d48c450b66031c2b8857318221fc45f487b2818f09dc1b785a9056e170c0d4846302c61ecc3ec8bef072630440638069093e07324dbcc570346145c13b836f0b522acc2b88573182226dc626451784ce140661980fd07020c94325864d0d5e18ec2fe83270a0216142e4844302c61f5a280cc2b0f890c9e61983550f7e0c9c3e241a384be315c1b7850104ee0ad40d182b90ae615c42d4809b1822313429185190a2e149228cc3090a3126ee59385b28a330e043da87fd0fba204c1aa8c350b65145e11383f9181a03844e6854b0a7a12444e589cf0d0a12ac267867f061213da248c5190922145a4dbc309102d140612f82670a010b4e16985c68a032f3c6198c57064a19342fe85010f8a0d5435ac46702c9140661983250c9a17f432586af0a020e043df858506aa1ad2280cc33064a19342fe864b0c761abc1b78381064e317428082b504de317a193c381064d14060cb8c33064a192c35786510c4219342fe838118ba06dc0f4850101d208e44dd854f136d31763da85850d6b1ad40b24bcf98ae30cc0548523179e21cc62e884c864f0c9c1aa87b518bf16145b64c5d864a065c32886210a02039440b81b703d1140632583810a02205a62dc64d0bfa192c1c08501181d3166094814a979f0dac5e782b498af026c44f4c55987e2fca61acb2717d130ae233816298330dac60c4c05980a0c9260cc2430b6e0aea5a5cc151696270a609c33d048530460ac812717de0e4c1a682ed09d6087c57681cc8233148408c4bb986aa2fa25d3c81d036e213a04dc09b16df0bd41ab838118420e7a280c5850a012a963fe80d10fb91ad622185c881372a9404d835707020e8432686a5106e081c33188948a2b0d5c1bf851482f32fd435a817896732fd459c8178954b026c1c083570a2b0e8432685fd0a2921260cb82ba896331643ec43f586120c920d2c195185d026e12f83f501360d5c1c083a10c9a17f4258835707020e8432686a50c4e192c30282770b6606941b6810916e22a9415a85610fbe065c2d88217045e118c61541a587020d5c1d0864b0c0a16cc32685fd18960d5c1c083a10c961abc13b839317de049c0da819105da160427585c90b8e11ec2948185019201a45d381cd107216240d2409b87ea09dc04d8b710ac20d5c1c083a10c9a1a942d88463154d026e1ab88490f7e0e0404d83a090930fd41be836b04ee0d5c1d0864d16de1f5a258c81f18062ff442486630f7d0fd660983f506ae0e8432686a509622a946068c1306ae0e84325860517b21fda552c36d0cc62e4c552844908c616c42b08b7117720cec62a45b388fa3042258c3f518260d5c1d0864d0bfa1a2c2d785d31869062e61083a0813711b41b582270c9a315c2fe86a517da2fa455085b3013612c40c543f584ce0fd238cc05f011d0fd62d785d3186628ca19bc7b301a2))) (q (q (ReplayFast.packedGroup 6 0x2fec24186e50306072437080c90a261e22194c23d15820ad2165c15501a216cc5b186070c12175431982cb04950b0e0cb82c30ba50c9e61b83530742192c3ca836b0fed0b0e0cb802d05860ea41c2884d07120ca4193883a86530e240cb83a906520c9e10b83270fed0e161c2879486530e2413b802d0fbe0c9c28284650ad20ca435185b08a0b11f41c586050d5e2ce2161c19701460db401681090cc62e4c3938c0d189a152c4e585a10b3627444e985590aea125411e82770b1d08f615a84c90571065e0cb82c30bb6005c0518ae5170a16a4016836d02ae27fc5d48abf054214141a683930479176e0cb888285870b0c2f781970bb6005c3d88c2107a9176e0cb8c31110d0b0e2f7802d032e176c2b082c3113e15841b085ed0f39176e2b0882510760d5c2ed83d48bdf065c42180170f29033e412883b06ae0cdc54d80ce8bdb0cdc2edc46516f50b0e051802d002e221c4218825042e0b0c629433b856e131438d41978146065c3d58b7106762e720cbc0a3005a065c3d5432781a20c9a2dac21705850e163cc87830b0a09ee0688b62832f0db40848b93173a0cec13582b509922b02051c0a30fad058623a85210b85028e0a9827b06de028c426812506be02b410b81610bb6065a1b1c6af17e909ee3eb889f08da09ec1b1865302490d8e0168355109e31242fe864d066f0e041d0427b910621341b28153014600b41b1883b070a0d7c10b819704de058419b883b042e0e0c31f416186be17ec31281610b6a08ba0cbc35f056e0ae40cb80fd04f50d8e426836502a6028c1b18125015a085c5fe85fb0c0218ac1178197056e176e13783890c7d0b4e1c186af0c760b4c31f45c7842e08ba13dc27b02c116d607e88488147028c2d387aa8a5b00b441280170f1d1496421881f093f0d541c08c548923267c4e28afd088b001c583440395522a82051c0a30f550e8e1fd8a68866f09dc43b42c386c216d45858b72848713a42c74125805a20da051c365024a028c1c780c78b9a0ec2051c125018e090c2b98365005a0e2410b85a90b9a046406282c304d60e8c3d983370fa61ed42d980b10c1217c431980ed0496076c0eb899313662a0405143a38712085c1af80ad17e617ec30086050c5e17c4315822f0b661f74606824b03ae03b2161c0c5071a0b0c3e287d30162267c180826b0f690b0e1c680c50712085c0a9835f015a267c1d18bf30bf618bc125836b0fca0b0c31f43a381a21f94180826b1549090e06387bf17e617ec30287e10716090a063c02d0f7a0d942e68119018a00b41b285cd023220cc40f87df070e16cc13586070bfa182431985f1015e00b440f87df070e03443fd80c7133d04961358124864f05e42d981b508890b263558bfc84f7313c1174125893e0d942b0802d04f60b241c78bfb0762153c2a58125064e0e8c0938524874703245cd881b0762152c58a840300e607ac0db88230f8a02b41d14327909e1efc3558c48824b2f040be81250392213440b8c27184a21cc0db80e713390b2624f8365005a0b2413b838d056a0c9c06484910a4a05041d8854b162a171a292c2770e760bb632182ec89231f841c58524864f0b241c6849f06ca00b419384910a5a171e1c4881d0ff61ed43ee89bb17f914b61d889c1138a152c0f189ca892300b42b0833701a21fe43558c4a864f00b419344458c16092a201c3b118a2280c2a585da870b20ec05687da8593038413d802d181a0e14201844503922e944e282c90a5911164c889c3036e124213dc49f06ca00b4222838f0762153c2a5854504f609dc5e0812717de01a433c427b815209ec583810b006e0ad458a826f103a1fec3fe87b510062fb41b182170706054c301427b82b203140c1844908aa115c20684c7008602fc04f827b06991116016849f06ca19cc2228277056a042c58380bf02ba027c1a68c0d11b5111624f8c0d005a02a41c284030706111407685ed0012001c06d85c68bdb02a4016838508060e0c22280ed160e02fc00885c78392171c0db89df03c2275a222c5ed0c0a11142f785fd0bda18142d98c4a870b20fc1c285248ce700b424f836506760de41c682b502162c1c60685250806171c0db8b4a8a4b213c3f08c49164e2f62289c5f7145231440ef8982893f132401681af056600ec0a844918ff602b43da43278fc20e2c193440390ee1a2c3f285fb07120dae30285b2864f213c3f08c490bf61814121cc0d17b108f66208a32843f0ab45d441a386aa0e7c32685fd0d6900b6133849f005a087c29181a2843f0dac5d482ad034d068e12f802d05ea09a424f8a6703462acc10f879c8347299c3c48269005a127c533879d05ea0dac1938525064a19442f8864b0c0a152c2a7853d05560c8413b85a90806090c11e81590345090e24f836b0a4a152c2a7853d08ea00b42d48243082608740d184551815100e1bc8402864f09a40168a670f3a0bd410fc3250c9a17f410f877e847f11e45d482ad0b85087e1aa8be90f4d069e23c8abf047e170a016c25f04d2127c2d485af06d6089c1418523064e299c10f8159034e09dc1a6823d137e08cc15b8343145600b44cf41a794ce1e24134849f14ce086c10f83271466153c2a581a7144e260c58a80eb0472267a10dc21b136e201a016ca05005a12d40d086110d0e12441fc84011776288a193c817093e09a4533821f1106) (ReplayFast.packedGroup 6 0x55c23c8ba9069a08845fb8017055a058200bc0a304c600b4066836f001e11e405180d9072209dc2d48157069a08845fb8abf17562ea40c68a99002e0d0c50282150a9609340dd807f955628a200bcba904ee11e40c68a9906de0e442d48157069a08845fb810705362ad45d98abf175604f4126873b002e06ec5028a1503ae0b2c4c140178e7609dc17586cb0a1a00840e384df00c217dc0bc87dc801f028c06c839104ee0b04066836f0b5200b411f800f02fa0914462834d0a8a152c29e824d049e26a44d389ab133a264426984ff00aa01fc297400f805a028c06680d9047e0e4413b836f0b52031423a8521001e05641a68221017e010c2a7824f081a11540c1400f819a0dbc01680c502c208fc051801701b20944186822b0ae615c4290800f072209dc2d4854b0a7a153c5ee834d01a6093411080bf0016001c021825b05e613bc09c83cd0f41096e27483ed0f410946051826304a2033400b80a304ca03641c8827706de16a401683430f4223ec20f834d049e289c16489c484a300b4051801704ca086c1318342847f00b4066836f023209bc0e040178146033413280d9072209dc1b785a9005a005c18788250f922fcc2fd85050fd205645e0825b17dd070606289b0827b0dbc09e83b081b31eac2d387ab014603641ca8bbf062e09842c881c11462161443a41c1838221ca0ddc3f906de16a42d7824505422a642db824d069a28145158a15049e094425a89c5145a015427f84d70376185c342851081b303643d5423d86c6192a10acbb3170a04642a3813f15f6289c4c180e913890706180881681b300b40668bab106e21cc06c85fb0d5e2d6c3fb418d86de0cec2e141858022001c06140d981b2119c3eb417d847e20da007c01d001e02fa099c03716ad04961c58bd881b32ef43eb40cd913e028c15280cd02660c9c0c2802d061a0c3c5e28277024a0bd41ca81590ba605f41b680d9069a263c10a824f0cd627543d087a701d2107c523417d8f3a0c9432685fd096103661ca80d88267227c051818d04ee033409982bd024a08f40e086c9180605f211ec125057a0a9418a41c1854a220a0bec6cb05861e9a06cc6e101b201840be418b847a00ec15a40cd913e00b415283270382174c06687df0fd20d840c540cd922e0614186830f01460e4413b82c1048a00b4194836d069a0934128824f1442296c4ea84d7019a06fc30b86190cb61a3c29784ff14ae151c52380e701d226c44c7813f0482102c1fc8a1314d228ea194c02d061e0c5428a88248383070415283270f06028c13b8391005a0ca41b080a3072209dc282864b066e1e72194c82506ae0dfc1d085050c9507061528327002e1fa400b80a3072209dc01683850f920db419481c102f10e1600b802d104a028c1c8827717fa14142fd432982120ca45c94327831a0a942d380a304c60c8218ac3610f3a1dfc616833684370314137899e831b063413180a2831b0af4152821b03190b2607380e9133e08ac4c142bd8b4e0a9613280a2838b0dec1cd41338266071211ec2b5047a06ba14dc5ad164904c609981310041033e2c287c4814700b405180cf06160c34136421f930e26040ec897e8347001c06f4197888a2bfa067c0a30506033c152829b03a607d4107820d0402065c55f81a30a8a087c296823f815a1f5a10fc99d134e25ec4cd89a9004e12bc0cf860f0cfe281a0d1cabf06de00b408c826f1361065e01680cf06de028c10f8545047e0a9401680a30152065c17a82bd0efe0e240d1879c857b14943df421f86de04f410f429b85360a9605183170f5509be16487bd015e20ca10fc119018904f610f8ae4819f028c06782a306ca0a94153813d03a6174c50989ef14be00c44fc81f5041e08343098a2114a2263c0f5c5e7082904f605180cf06ca09ba067c0a30506033c09e81eb03a6174c4d881f5041e08341008a2114a2263c50984d3095e008c15e41eb814609bc09ec0cf005a028c18b8315070a0e3c0f5832708921b940e4813d0f1e03ac05680b1075e2884523877f0a9a11dc52881df102504f61c2838f01460c5c18a813c88332ae420c432783d605cc3c780ad0efd04f61d7813d131d07ae1d789b0819f028c14180cf03d6144c193829b0a2711241c78c4283d7028c14181eb05360c9e0e985d303ea083c1068201144229444c78a1309a612bc01382bd833e183c33f84f68537028c137c513064108ae0418037002202fa0f5c0cf01460e3c0f58533055a0ebc52f8c43090616442cb8a6083d7144c3cc802d019e144c0518315071e0ebc3c78159109a03140f5829b053a27bc52f822b081610bc51d422b81460a64509826f109a085c48a802d0712295c621822b090618fc2fd832683d72464016834d013e02fc003803f0082072415e81eb14410c9e25888a083d715840f542cb80c2020a067c02d070a065c1658c37064e033a165c843104a221c43487e90712085c1b082ca832f028c0168196870b028c18b8384859302b458041eb83d606dc16487b48bb7156455e85748a27028c0168317032f0c6413640a38146065c5d587aa86d70d4c1d042c386da055c23b86630c922c446148532832f227c0cb82c3109a04942e981970a9609ac05182170cd60dac5e2889a86d70db41b5838f0a26112455387aa8a271b940c180c903920db444c881b0cc61b84289436b871e)) (q (ReplayFast.packedGroup 6 0x13242ae42c7858e14cc16b82d512aa0b5c20742d5858e06ec482406180c22f82163c2c70a660b54155853f0b3e25d2171c1df00a2145216ac2c70a6614fc2d28940858f14cc16a84ed087a133c2f682e30a4a196c2a485ed09560b5c0c7859b03ce13dc33e86810c2a179c2ea894f0992102c2de82c712551756255802f005210cc1fc81e70856299453c804d0baa234c2e088e48bab08140c784c914fe185a2cdc205126e250c2158a7f11d1152629982d50c75149626784ab031e19fc27b8a0703ce24a420584c90c110b8e45985a10b62230216ac4ed087a17b425582050b3619fc33e865b0c2a0aac17182d5116a2304017842f114a149445442d58556196c2f684ab040a0b5410c892b126600bc21788c911ce149611c852485ab17b4294865b05aa133c27f84ab0baa06240ef8051037a0b042a445d592562374017806b15fe232216ac4ab06920d04122825d05aa24ac0178029119217542194565848a0b522a4c5ed09561524155824312a225dc1d985650925166e15585ed0a92167c4608977140e18bc4994549855613c42a7854889db0b5c480443d85ae10f427685a5127113b616b80950b3e256a21ec2050b350b8e102845708b613b4597807114ee0b8c21e8ad48c2f102c47345ed8a8e153c4b9459b87be0fb22acc59b0b7914ce16b89530376257c2ac82d712a606ec4af83b90b5a11741a58457089e063c2648291055614ca220c5ad0b5211022acc59f12c113e6564802e85af13e416b89028a8310342b844f985ae10342b882d7081a23fc27c88ff05ae10341e2890707f60fa444444f9897e08142d685ab031e13e41fd83fd0ab20814120854089f3222439c84f888370ffc073841a8ae316b42d484c50ae114d629a894c80af015c35345718476149a27cc4f9095100be01785708a83150446b4559936a234216bc5b10c2e17b430b855905ae190c214842b1182186447646438c16185a2acc54d0c8625242d885588c87190c1e285ab08ae116c2cf85990b6223044bb81df0ce224ca321c5b10a9a15742cf894f085623b430c85a51285186610286188c77153c31d46338bb218ca31dc5a1128918ce2688bd68c5f16ac2758bd28c3300ec1548147005a04522d8c4c90b61161e2c384928b2b0114536454992da16544bc42c783b60b1a207c54912b91036102845d089e103c120840c8c2f1534482450d840a11742278be50a1a104a2cdc59b0b2a24dc155894e837f18740df41bb831e12fc0dd460b8b4a18262cf89428c0f0fcc56f4603805200aa205c5ad0b560ee42054205840208122fbc3b90b5a11741a58457089e063c2cc8935052213242cf8932848716ac12145ef855623022f6c59f129d14b62d6852c855716ac2d482ab062908162d98205120906ee2d685ab077206ea2eac3f90b83010411c8afa8b7b16b422e834b08ae113c4a8894707720a422d9c5a511f916c62d585a78b5215d22b9c04917a915c620083bc8abb25242acc42912d114ce4b1859b127514b6272853488330e8c1fd841883e3018c01d81f1011d05b61b3816c8a4b0aa42bf451589a61702289c21f03ca077c50144fd89020e3c0c0434580c200e427e433f868a0cfc1744453840a114a286c23913b5114e11c84528a0b281450a81d7130513d61168988839b018c0e6437386d2173408c41a786e6069a16bc05305ad09d61b38274851300c414444ef86b22e2a270c05b0d75019e033864489630d5425844df8d4a136e1b085b089830d7c0b244b1968205920bdc0d102f511160088007017d102e27684a885cf102c222401985ce10e2005c0190016030a22ac4790b850cde1ab83368883131429342b988f22afc04e8bf6856f13042208526834b16143e1410d86da069415c82b7031e043203fc07f140911162618c0887ef271451380e7133d0e2e1c583f7134a03944c243f781ce03a44bd43ed80ca00ec047438b93922644075897c84f3181404d40fb84f2041407d438581a21c821b8c36d02ae0d8e55a8c2f06990d0e0c78195068506a61ab84f503510d0e253849b0c9d0cee5b0835715590cc63528206865f2f1c557836a8653276c31a857f0821028e2b680a2864f15fc59f816c862b13242bb42ed8ad215b4431401d849e007425440cd819a200c3ff82f7100d068e00481a281b7002400380dc803b2bb400e80da85970d6c16542d38332201a165c46716a10b260a981550f6506364308303102d058e0a98163031a059a161c3890b650af65a386350b790a964cf857f14090a561a8829485430d441a9882081eb1abc07a82d285370d441d0429189d21572143c57914bd0a1622a83f684c3085c1ac85d484b7002400c811484a32ea45d9811481470d6c0518106849f006c00a80da847f0e0c5ac417d82fa0a42115c37116b506c611581b110a508ae18282fb10d1030600c800b018105e61a88178842b17f408340a381fe028a0bcc38102f1071e5cb83308377138425441b185fe21420c6c28b050e136c117416386b2058a0c1c5591786163a0bec639066105e6182839e82c717ec300863f0c560cbc142822e827b2f0409382ed17dd04e625f81b0824b1814092410786b6119c07f816281b300e408740cd819a21441818868819b0be417e885281472b0c14a402d8016004c045401780360034060400f805a028c06685a906de036413b8391001e) (ReplayFast.packedGroup 6 0x540c7801b00fe141404783e701ba0fda26ac4d703a6003400a808b09aa263a26bc0a90322063c03986210a0a0c3c25b86c106da05cc05884770d8913560c8818f0a96087a263c6f9015a1b4225fc01b002a00340c98347017e06440c7899f13362674462830d061e2ad4045836f12f6075c38586f9183a1b4225bc6bf015a1b02259c00f0ee112ae23580af096112a651885991451124e1bf8c3d02f511761b38473164605c427e82df17cd116e07e85fd0fb11046042808100410b7e04e803f05bd0f4e60d8bbc876b29144e980e913190e8e2088b0914150dc625b83b30976067c2b3850a84af139c12b82910395010e02182e70786131c2e142df85be2a72086c2df02190d8e16f8362868f0b7c1b8413185be04c206bc2df01ad034e16f80d286730b7c1a3433185be1472167c2df0a61090e16f8af083db0b7c254402185be00820f0c4d300a2078401381ed037a01ec25786b70bc907b602881e1004e17e20ddc0e913ed06e602289f2826b07b44f84133804e013c03d4067807623ca02cc3d1087500060dd80010b65000e2a58904800324642a78919007606ec00084af095604d2000c001026606ec02c800311f20144160803b00ce06e433e86810bb2179c1218247124d090e028803b04862bac48f8247804e01ea0dcc4d309ed019e09981bb000201642c2800280b300ec0ef81e51235000e00081bb123204cc29e803b00b2248c49884d300a2000a02cc0010376246401d84cf00ce01440de80590c2a19f450381358a8a2482033c13311f101662678003837a185433e825880030b7c19881bb123204cc29e82f5007622e445888bf115e228c1d7818909a612bc0ec8259079219fc33e88b70cb6183c30a8055114e01ac19c80a9013a0ed4001800100b2067c07188ab06b21a8446182cf0372091c22d824515fa04d42a283d3117a12841d18067008622d222dc8650b8a14ac1ce84930c96155431f42cf86b2000c0c482cf04e2161c28184ff15950ed601d88af03b2134c12c867f0c1e0ce403584af1676145219cc03b115e22940ce854511790cc60dd81330076083447c88f303b2202a02ac24900aa14520ddc4b3120904ce48c853d0966241448c8add03ea0ebc17a803b02660ce41da84d1066229c439a880b0a8a116c22e88af117a229c25784ff00ae199433384930d1e06ec1228583168a230a22ec03b03ca23ca22dc03b1246079445f43398076117422b844f08b622dc48e81e5101504ce0998331923200ec1a4845d0672113c2d4889110f215145a6882d0702104c414839d11120cc432644b38a9624620b2cc3f02c90f561ea8a9b058511061a88b7c85bf0b7c39f443d86aa147a217c5431709106e50f8a590492274a20bc54f14bd103e1bf836a881b075c505440b8a422e121dec30b07610ee623c8375170a04641dbc52317ed0d2e2e68523173d0d061ba817485bf1cdc21182df0a96123216fc73707720edc21183e885b711fc21d42d7871e156a16ac48108e61222163c47117010aae1828bca806f00dc611429185be0b6a048c063012101e602680e900f1035602780d484b312bc27b40d5804e2f4204cc09901ca035210cc1450a31082e2408488805f12cc0174205840a27a421489ea840b10b42158a3681e303c41d141bb89fe135201dc03b0a9e246201dc03b0a1a29f201dc2c7082e00ec03984ed037608141f98adc840b082c27681bb007601cc1638417081a08144a4892d005212cc1fd818900a20ef432c86610bd2086403c81db127a0aac4b482d512ce0a4426b825885ab14f44b6429191c224b41a483410522259a12cc94909660ecc20b806b04b2259c27f85d70aa625ac274860684b30964296421989da06ec01d82c7082e103407480eb11c217044674205841600ec1638417081a08142d684ab05aa24ac0ef8a0705c619f4122861505ae0ffc46589b50b82125446f82190a690b5e27681bb007601cc1638417081a08141f9880885ab0b1c10584ed0076180c32d867f140e17da105c4ed03760ee416382050b5a16ac0c7820b081e252c4b283fd11a2010416a896f09ca12a42648971047206ac21785a111d60aa449f42d5881e13b40dd8965031e0b54497840b0992167c4b842d5881e0b1c105894b07fa234427681bb12ca00ec0148417081a077c50b85c111c5082e01d807309da06ec163841707e613b40dd803b058e105c2068205101215c44b281df15ba24ba01dc03b05ae06ec45b820b044e251c25f82c7082e10341028571136a255c46684b307f600bc32e868715de14ec4ac403b85ae240401d834b05a9103e16384170a810d2e1dc82c7082e10342d5818f0b62167c2cc897112ee1104274851c85ab00ec1638417081a15c44b2403b80762414484818f0b5616b41dc84e5095213242cf853d12f100ee163820509fe00ec45d88b50956133c1fd82d5114a188c34c86590cba1a1c32085110836229c1a588b104aa1d7a1a5c8b5076606240ee85d71166158c2f742d5840a26d4264859f11810a4612e8bcc80770b1c20b803b09920b54294850908ae113c2d485510c160ebc24385d280770b5401d8205035e08e416b818f0ab200ec10281af044e115c1dc818f089e16b422e834b052212ac16383fb15de1a2432f86990b32235216ac03b058e13fc102894909660fec16a81af136a089c27c88ce85ab)))) (q (q (q (ReplayFast.packedGroup 6 0x1b32002c18f1336126c006801f094e043c4ca8031000a0a3c2bd89ac800b06444ce818f1336074c107820d134e25ec25784d300a21832000c715014a064c0ca80050002231c46280c90e020e341a6836906ca039a064c0a5019200044cf88c5118e0014250849b094e06541cc826d0722034c07686d101ba0dbc3858bfd0bfa193419b40ed831e266c463849b001a064c00a84a700362afc1a386fd051a15f44d64001800a0324250849b032200340c98015094e06540c7801b017e055c00088fd140a000c136839101a60bac1a3816906ea1bf44f3828f160a28ba001c15705e5000600280c9001a006c05f80c308ee000c380801504da00040418aa701b900060ca819107220bac581815700020db406ec3050df900061c88ab512320004383854f0a9610dc1f8400382ae06440068195031e0e341b383b116aa0ba455a806111e623e445681e10005001606480a5032200340ca818f0036037c05f80c302ae11dc002838d06ce2d541748ab500c2188447e4005801a006c0618191002a06540c7826d07222c0c17580ed140a1884041808f17de04bc20f80dd000903b6006801b017e030c23b849b032200540c780ed0c4207540f1808300c2286c5538ba90a962c142d18a5e81db06440c7807f0a9628ca06fc191031e266c4ce81d5133d03260528191001a00540c780c91336267406f81d903ae269c4bd83e10d2615342a189a31342269407889a881bf029406480df1362172c38440df81be1bec1c880a50192231c17a80ed061612fc38040ed814a0324073c6fd0e16126c25385770ad626b2064c0df05ea029424d8191001a064c253818f003602fc07380ed066605a41ba836d024e1c0437d870b0dfa05bc0cd85770ad6287458983250a7a152c328825d149a17c4064416f8dfa1c2c24d84a7031e15dc2b58a0e824f003400d80bf01da0db41ba81690936129c0c7812713ca15dc2168a0e824f003400d80bf01ce03b41b6837503321ca45b7872c81db003400d80bf01ce030c23b81570942126c0c88015094e06540c7817101da09b41c880d311e623e40eb88ad028e191a076c0e702ae037c05284a1093606440c984a7032a063c38086fb0722034c2d488f311f21c2c19b89190ca2151429e854b0be2241c12e8905096a032606482e301d9039e0ab849b032200340c98015094e06540c780e681bf029424d8191001a064c00a84a7032a063c00d824501be02fc0ab8b3501cf0e341b3831106160d3404585a911e623e4456857703ae243437e856b0e15037e46388c509ce09b2052c0a50e2a02c411680df098e0f9c1b3826c81bf08b438a80ad0162039c05480df02ee093c093833302de03440ce89c482df1c8c5f586d4824f08b406f8177049e1c5405680b101ce02a40068015045227141fb80e501a2260c39186d5024e05bc0464229845a037c0ce8714824f08a405680b10e461b5420e847d024d06760bb824f0152063c106838b0a8e153c140819c8453063c1a7822911e623c455a412782ae02a455f83c905e2113c09340df845a1c5405680b101ce02a400a801b04f6037c37a815918161a54224845708f62ad41a786e3079302a455f8ac505e31ccc00a801b01be06440ca83810736192c35785c90b020bac2e989d5041a0a06072898e84f70ccc1c986cf17d61bca116c0a504c61c120cec9c1045a2732073c0a501ce1be413180e705ea06440ca819d0dd22f141c98b4905d5067607386c101ce1c340688177049e067405286f905ea02a4140827b031e27040c889c30a8e14e42a1838b139e272c04482f1095e0f244e3428183220bbc0978716833b039c17a80a5015206440ca818f08262fbc374845105d60e341c887130e1a093c1ea80d1139a270438e819d157e184436986870501114607382f508261284253858d04f716040c8819517de1ba40978b0304f61c32209c6c101cf02c407380a90d8a12dc006801f08ee19ba1f3c0a9098e2fac38140e7814a039c26380ad07ce022436e43e7814a039c263818f03220bd4109819517de0f9c11684130a862622209c0eb0a8615342a58a8c87cf00540c7801b07cd039e17a80a917262afc073840d8ad215b439643e792fe039406e89c082df06440ca847702de05cc0a0837786660ba2073c0a91726126c2538abf0afa12940c88195031e283c1168a530a4e11dc0b7854702e6290c19980eb05d205044c540a581ce0292179c38d024f0d9c55a40a58e2a12840c884a7032a02945e2839305e6049c1f342f383a606440068015032a063c17940a58e2a135c05680b103a602a40c8818f07ce0c3c188826d0722029427480eb06ee15342a38513149208b450643778322063c2068a18814b074c0068193002a06540c7808f028e0ddc20f816f014a1b5c0cc841311e60d32209c76d08a10dde24d800d094e1b7c55f857d07860812052c015031e107c0b783770dae148423a81990826282c0528aa287cf02c426a83e7015212dc56386c489d306440c7821f12fe150c27a44e7871a13961d58ab487cf074c19142f38a0a2fbc0454127824e163417940e783a606440068015032a063c17a862101162fbc0e9800d002a063c0c88621011e02a400d84e503a6003400a818f03221884047801b03aa078c50d83e71432039c06e89c289cb280c0ee8a0d07ce282c06e8aa289af074c0548191001a) (ReplayFast.packedGroup 6 0x79401381bb13a601a402440138812101c4d78a55002628440f28826802710142048031077e026450f8073004a011c0248097002601b40a7866f0221026601880d7077e026401280d50156284206ac0d50bce1a040ef84d304b1035e02d802481ab01440ef80d5048e284206ac099004a132c055c2010b2902660128a3103c228440558099135e08e454c822c815700942f18615019616844fd8a5d01ee2eec54c80bd0ae502660118a64807701c401d409783de1652024c025008e244402481e703ca28c40f58a108093025c0248a58812f00ec51f84d100e600c42788025008e24441f885a5146207d40f58a11012e26bc04c89fb0bd623bc09940998322009402380f7026e0b840e4824501ae02644e94097804a102402dcbbb051500ee0c88031004a24441eb8a4500922964267803b1422079401382590d02179c03c89d304aa1d7c0fa8a3101aa012c4fd82df135d01262d280ab146100c601286550515009612e8a4f012e28c4024825d149e016c51f8097146203cc018898d13da009448784af03ca040450f8051082a0a242f285e30236183c30a8149033e06f414182c1063a0ebc530410184ba293c018898d03ca12bc02d8a3f012e28c407989ed004a2d0c0fa89fb02921e143af804f07ae09541da868281e7134c2678a1f14b201c4055c1f50ce9025e12e85a5149d016e12e8a4f0426097452789ed0062263402d80499422012453a828a80b7014c268802503ca2be2018c25d149e27b401e828d142212bc14a8a3f09a216945188a61041a0a7c1d786650cd219b42fa860f057e187401889fb028a2cf41908a1f0582076459040318062061c079805b023e1384160809706360a0c0d08101044e02ac0af80bf135d0aa601e83c0853f097452784d1007a17ac44689fa852b0974527803d07b6019410a808e851b09745278213012b0254145c59f14b901de02680770bc61764575867b143e2c7c52c428193a6013403980710a9a28fc1da8b3284f7274c22989af01ca09ec21f874884f70f64539425d8a962982128c54d1489093e124898d03ae009c0358b1b147d092602f82110d2508b62d08a5c8317074c116856914ba2f245a382af053e28c40c581e7131908b653f8b3f14ba0aa42d08a308453244448985a50b3e29845188a5d012a28440ec8a1f0452298c2dc82a70af108a6278854f07d1087e2a78a60842b0834109c5a5146107ce1ba8454826b0c442c8403b807604d20dcc03b0371018601d81f2807300e4030409183f602420e8c33d03a1058e1af8162841f0d845b941eb807628220e8c3490671048613e8121160503d62c280f4833b0bdc138829482d305a439e419b8322063c4cd899d1322269c4d5824903b21bea0cac6d9015a1c420c9c5430a962e120b7c35b17d105a62e5847102de05a42dd416f82de064c24d84a70af5064e2e584710b5200340c9801500360dbc1b18acd08b205c62a3848a82df172c2388333159a05a62a3848c82c30e9c4e2412781ba1cca087c47115e5039e0738728821b06440c9819511ee288447c8a8282130bf41cf40dd8dc604243a080e7031e0e0406e41098dc61d041c082f506aa0e7c078cbaf0c9903b605185fd065629ea073c6e307020d54073872d060a03a61cd82150c99039e1c0846d081a06a206ec46d06aa0e840d485610c9a116c15d40d388462bca064c37b16f10236201839e803f11e41a040058a26087c50d81d71419000e006801f08e6045a000c005000602342b080010422195a052c6f501a21c92046c18f00020644002800303a60294046899b133a267c4bd84b9051a009c0cf86130bce2992046c001000a000c2b0800d002a006c05f80c3021a11dc0c78191042615842a1854b0b761032001c0050002029400180c907260e44127833301ba126c0068015094e006c2ba857b01ce03a40468109017e034c4cf40e9832200340c7801b042615342a1854b07162e1405f40e78322063c07384fb0425039e108801b001a007c0448111157e030c127833303a6064408c853d01ce2b9c0748a150b4a286a074c0e91496092439240e9895e01542d28a2c81cf063c0e840dd849e126c00684a7032a063c00d82b50aee2ea405f899b133e26444ca828b01cd032600180a5093600340c984a70036032405f88c7118a2b5a069c5a50422269a064c191000a0654175849b094e169c0ab849b001a064c00a819500360d1c1a683751609000e006801b014a26b405f80c301a6006c0068005002a02944d680bf021a24340018a2f019203741c8824f13a2039c18283850de1039e37680d10e3d0376064801b001a0054086890d0006063c5078a2f121606440c9819505d20d3408d816913d60a2c38787290e5a1bb41bf836b0352192c22186b08193006c0068015021a24340c78a0f145e242c0c88193032a0e4c5f7834d02d227ac14586c2800b00040e980a5093606440068193094e065400d82c1061a0c4c00280bf02ae032406e8577121a28740738393069a05a44f5820f041a29344c584d300a206f40f5861a81cf000424d84a7061a03742bb80c904c6093c4e8820d131603a420b8a4281bb003400d82c1014a00041868313000a02fc00f82508193003400d82c1014a00041868313000a02fc06185610192034e1ba816081930004186840c800b001455f849b094e15dc4d686c30ad6)) (q (ReplayFast.packedGroup 6 0x75426340018d7a000c1348001001a006c05f80130a9e14f42a583af04d6099425284a10936129c00e802903360fdc18081948027000c13482650d7a1294250849b03220034253801b004a00740148001002602fc0118019032a1ebc5ef4019918a00641d380de804700040c886e90dd61b3c01186ee80271af40018025094e126c2528265094200740148367014a06440c789c31382004c0ea8160805309ac3824025800609a413586bd0942129c00080250dfe163c013c585000d009635e800304d200041c7815904d609940c8800d0036009405f8019032a2f7c0db88f9156a0eac2804025871e05640c8800d06ce09d455a845700ce23e40c081d7111a22b2011c0ad036e267200ac5690351000e39e80230d7a05a425084a700061ccc06e8473002a0004012854f090e163c23f80070b0a1cba012c0dd08e6122423f86c6802b05a406e80250d7a1294250849b001a0054253826704be022c00e8027014a2752013c191031e152c00286e707aa1bea012c47315e6153c16a4003800605a45d68126800705a439980dd08e6005c0018024802f11fc00b8b18804b2d8435685e106ae1cac15586f6802f153c24440038936129c0b485770d7a1034012846f08e6000c00b80dd01ce1b6c39880ff015e2662012c48116ea082a011c1690e81006646384e501bd004e46c88db156900265978018800f00244c68013147200a40118a3f00a6001c03d825d149e008c51f8009131a18cc2f1402384ba293c01180f30425008e0098a3900122634014800704ba293c011861b0bce1694518804900f5008e0038009131a008c4e9806b004a009c02589ae804f00244c6825d149e29c457f8565143d00960098a39000e09740128a4e804709745278007002628e401180258bce009a011c009131a001c0098a39009a29e2004c007002628e412e8a4f095a002452a821f148a0fec01189fd0c4600cc01a89af13da284411c8a9908522972011c25d149e134c2678023143d00262a28a60800f001c52a800900562632004c025143e074c12e8a4f1222244c0f381e514620024508402b8056097452780130451009612e8a4f03be07644c682d91421001e015801304ba293c0038a1f03be0092003c02b00260974527800714220794012c2291319001e01281d3002628e412e8a4f095a2444003867514b213fc0f58041135e00bc200865d0d0e2bbc28882270315009612e8213149d001e0e9825d149e004c51c891112260044003806900c601c44e9898d147e079c5188237006208e411989af04ae00940174031846e06ac0d78299092a125c12681cb044a0a42004c4c504762e440d68009000e0a8c14c81cf049a12741128291039100ae10f8a61006226340098a3904ba293c014803b0cb610cc52283fd135e00ac52a804f07f212b40288a59099e13dc34085e700f2274c01c85c1142100e630780131472097452784ad033e15b452e85b70071013e12e8a4f03a6013a028c013147200c44c680290076196c12e8a4f148a00ac29b8a54809f07941208a10807700c44c6825d149e199401d81df09e6287c56e8bd7147d0126028804f143e2d0c4fd403b94c219fc0098a3904ba293c25684f7099e14f452c40398cb6183c53484bb07f2089c15b40318062287c0fb880b0062287c12e8a4f007228440f18a31012227b4009842b147100e601881f1143d00c60188a1104ba293c01c81dd012a28c201cc031142200e451f820307d900e60098a3904ba265c527403184ba293c269801314720764018867f0d3d00c612e8a4f03b2004c51c80350c1e038c11384ad033e196c21984d3031201cc1d9803914aa00c4015850b0802143c1b8842504e6155c2f980ef0ee500e612e8a4f03b2134c0098a39095a14e42a38a59148a2f6c02a89af0c7a274a018c3f904ba293c0098a3914aa00ac2008a45135e153c5c280c4804f1a0434f402589462962011cabb14b1004e009898d004e293c01181ff143d008e0128027149e004c4c683e5004628fc0da805d09ba00c41a289fb049214ec20d8093028e2b84518866d058a06fa018c027149e004c108898c804f004c4c68025006200e40138049143d009e0118013131a27ec01d866d0c3a00c40138a11147e00940ec80cb0d3a167c51882c114ba051c156831e8093004c4c68025008e1a5c0a38212807700c4009898d004628fc26880250bd600e44fd4031802608544c640278062004c4c680250b3e29745dd8a99056629fc05e80890225008e00982951319004e0098a4f007627ec0118a3f00de2b8a011c0250026293c0138a11041228c44888047007627ec0308a1f03b6063c02489d305be26bc0118b1a8093009c5088013149e24440128047007627ec0308a1f09ba082451881db08a615344d78a45004606ea01dc0250026293c0138a11041228c403989110236053c01d8a3f0796287c0dc806904f500ee0128013149e009c508820914620f6432a85a314b9009e0098a4f007628fc1ec8a6b143e009c1278252804f274c0098a4f04a2004c527803b147e29ac50f81d7004e285c29d8a588077009c0098a4f00e600ec0eb8a1f09b2274c2a683b5050201da01dc053004e0f1c03d4013804a016c04c8a1f007628fc0188073004a0efc0098a4501562844024809700d228c44e983b500ae23bc03e40ab8132287c01d8a3f09a2) (ReplayFast.packedGroup 6 0x2a00dc88300361d2c182800f0f2d006e44180b702d2063400d80ef060a127c133882081df0c143e040b7801e1de205ac3e50551018e0fd806281372fe404d40a58af2029204cc473154e01ca01cc47f007101ce05a801a80bb01745458a870b3a2a3a02ec5610b2e2a2c2d18a888037006c176857900ba297a00dc01b085e01762a5801a80b72094443887f1746210a00dc05b00360bb4143405b8036174a021c005101d006e4478abf1752006c5c282e70086051c2a383f28087006c03b818b011205fc519401b80ee2ea40818abf0036051c02e83cf00b6010c2a783f280372afc0548ba902062ecc05f801f00ee026405b8043031601cc044817f031e0e045db817f0ac216dc1508a2b140a288c1cf864d0ca2006c2f8841901dd063e0c38a0483172afc5d98ba90206026405084790b52055c0a7843100bb0fc402e83ee831315b44294187904a0b4c429401b8c6e189c3b3876300361d720bfc18d10a60c1c40341698ece0c143b540bf84d201aa05ccbff004101ae03580b588e6005c03b406b84be01ac04ac57905da02fa035cba902062afc04a80fd00ee02d43bc8883034e158403587f7017211f417a827902d101ae0d38ba902062afc04a80b5178a05fc0c1806b087d02e605c81b1064a193431b8861033a21ca05cc47d02d2181432580b882d305ec42640b987ea02e441e87ff01a205a45b14015860a066400a41138226208a0c2c5cb081505f6042814e82eb15fc59f817482f30d4418185dc82e70d440e2417184e2085c0cc82f9038d038e18780e2826f0e0c09b400186ce000200ec02f153e00720b4c58103850056149832b002905960e88506802b0d4c00a41618112053a0afc5470a9e2e12095cb2f1656138c1f840e384ee04ac04f815d01c505361588676827b02140a6408b965e145c275843e80c7018c04540d786ca035a09bc2171719000623b8b55000205ca099c271070605f2098c30713b104b650586350745045608a87de824f1f7c08a87e282470bfc2c2811c823f0cd41bb411d847a10f208dc7ff04e2200a08cc56d01fe041c5618b94822b06643ee401f86ea11e45c3801e822706644014111872604f204bc46b012d04161aa811081670c6454b408381fe020a04fc10502160072041c56d033900fe2a38b8e802b0c241ce400b802a09a400a87ab04ca1e942e880b3165a11cc1b38c1f013e002c5ae85d1007e1e3404187ad0f262e8c3a3408386ce055c2d48b8515ca2a6407c834d030a09ac1d380830a862c543c3403f965a2d7401f85d1071a2e241858114802b1e943cd87ab022600545b487ac82271eac3d2879b022604643c8801588d2005208cc11302360e0408c832f18061e0208dc07b08e60e041b5864d0d4a081c01d87a28227172c08980b282330e041978742822701ec2e58b8508fe11c40b84111820e0c0c5a040798586047403c410d845605e2059c0b30381040600385970b32293207bc57914a502ce05980b1015e1df2059c74301661d1207ac0a9165903ce0db8a0281c7088407140ed8a7214f45c240e782262652071c39115a1037e05780b10f7103761c180f4811b0d5404640418eea143c3b0401f83660114020801e81af0e341de40d589322af2053c21d014d01fe03f80d503ba164a06aca0d03aa286a064c0c90fcd032e1f4803d07e103260688840817f174c52f40bb807a011c0a440b986fe0a6a05ac12d0246025455f40ab889627d2052c4270abd025605a8094813b0bdc2b780c8813300740178bb080ef0264015807b04ca173403b4099805611e403d8ac516aa0e3c0ab83690b520dcc2e6834b077200cc0c283b1013e2d4c1a682dd15d101ee44d802b00f62da42e5840b02320dbc1a7877711021f5441a809910bd01ee44d877700562da404e807b018a028e2e589b0813b00ac44d85cb16d22e1457285090ac222043d48bad17522afc07e80a9106a2dfc42f4099860a03b45f9407780ee1dda04bc35502c9025605c801c81231614433406784e20bec051402b913a0244132889b01221ddc01585d100ce01da015c02b113602442e8826902be1ddc062807b136101c62bc89bc80570244132889b012200ac3ea889b0f5202445d685790ad21ddc07080710ba2278a015c02b0fa90246223888080fb0c1c00d407781c201da038c0710fe901ee03d80b1015e1eea03dc831015a1f4203cc217041d01de3fa89d500e303444254027804e21d2037cb9b039201b45a94029872600a404e869480cf11bc2108bf0804f1644013406186fe0cea000c38f0906000416b405d8812010a02dc0b701760072000c0010301015e354820680870dd423c8043003e011c5dd83c3098607ca02ac46f0842121a029c4710b961222028c591000d00561c08014809f0bfc19d404d8ba21232025c5d104d20702024c5cf08e2082a01dc423163100e62378ad8805312040148180806b16bc141856b0af228ba019c375057100c625988588003000416f402f80021042015c00108b900a60008130804b0004198402380020b3a010c00103d90076000802080370664277401988461232009c47316310036068899080070df42b581a8800305a424d84a70006004c1d7854b075a0ea40008157156a0d0c2be840d0c1625a2000c00304d2003400d80bf00260ea41d683af04d61af4086800102b22ad403388fd118e))) (q (q (ReplayFast.packedGroup 6 0x2c3c22580ab0b0202f43a780610ea902f608e888517f2060a05ac11d0eb502c623f83e307b6063c21d405988fe063c02c817e81470c6c1cb829d054e0d32050c0fb161a0c6a04cc099004d021e0a28027090206041ca81a3156d009e013830f10c2009c1888883004e0c3c18880730fae205c1c0810480872f1403d40278ef2010c18b82690d72009c043881704ca05a460380f2804f0c5c1348087102e051c1d7826502d2301c0db806b004e05b400081fd024e15e4176869101a22782043c0a110d209a418b80dd0d72021a050c7790732010a03ecbb902dd01e6187811080eb12f405a406d84ca038202ac48f163101461f980288087003c18d403387e200a2018c043018d00ae007802b0fc617341348821102e0754431846502d2085c1c380d1049618c417684de80570c1c40b4029805221e43cf802b04d220a2015c26b006200cc02a880d00a200ac08c87cc80a300c4019805100ab089c015847f090a01b2028c03310ae035c0284031806600ac3e680550ee202dc01880ad00d6224c5fe86010bfe18ac31c81a700fa09ac407406b8b5e0da458e801080ab09a441540338ba2223a015c06b08ee00cc03a80550f3e2e84015842116310156035807500a211fc02a4075806609ac0198265006600c440783070ee2003c3d080bf02060664415406b80660994422806b0ba203bc00082690fd62224448876f00f220a2035c02910f605a4014887b00021fb44458771006203441358269101e20ac0cc80b106b2085c11781250c4900ce43c80298732223c01487cd01321e7a014c76f005200cc1c0846d0bbe20a2014c029112100ce014889100661f3405e888f073200cc3e6806b0015013e1c0804e80670d5c1c080f1074100a601483550f9a0e64447809906a6223c5b4878a8053223c2e58b69006600a423885a900ea0dbc566850907021fac3b78829111211f40868493081e02c4197886b108a19343e682770722189c0ab845e80eb223c5b48033073201d404c800a80eb01d442a87cd07020c1406584b08067223c23885cb08422e041cc807a8053223c0518abf176600a443580510b0a001c0c28b6917662afc240815908e216a401980c3156e02840fc40a3911e043c09180c500ea028a091cb69111d043e4478421021e223a086c88f0732048c086800a83071a8c5af412b82562a442cc8a948257167c2cb8a92821b02643e640cb88ce1f32049c77f01fe1e5a03ac1ad0f6d01b606281ad136101ae5d6806a80c7043403182e100da07d4095888f08fe063c004406383f605140498145169e01d40658062821b2b4c03a810d07e20b84028c86d00a10436170814503f600b410c40cf903a0c1c4314027804e1de400885af001e0252013c0cf004e2fec3d540cf8ef2003c0c187b30f8a1f04067810d16c61f24068816883071fdc43987790022003c5bb8ab110c1031e1b480c682f3066441b41738b960b1a084c5d1003102962c4827f0149019e3e281b70f7d00463d5889f0ef20674033800d04d21de444f819d00ce003c00680bf00220336066885306aa1f02066c35106b61f22008c19d0ef2227c033800f001a02fc00881b110fd00463bc819d00ce227c007800d017e0044066885110a61f045dc8aaf021103363bc889f033a019c006800f017e004412f8173019a1f5a0b9c869032220fc2fe864d02f103365f485fd0c9a04244414011819a1ffc40188130f6a201c0b98be8801b205c0078011001a033418d821a803f217400a8820801b003c008826f018a17341b4826502d20af44cd800d03062672006c06f17360034093401180e6007c0c985cd04ca0ee40218011039201fa0c1c1b701bb044c4284083845e08fc3124067913e0dcc0cf819d113e0dcc3bc80dd001e0334033831b04be3132033c89f0ef2003c0338779113e06741b9800f010503760078373063606cc0668073070206ec094808304be2acc0cd818317860c940ca81cb0c9619342fe81a1036e2a1450082cd0fae0d5406e4083870203340dc88370736192c32686af0c6e020c0ca85850369020e3da87ff0106200a0ddc37300f5019e1b9806683670dcc441419d913e1de40d98263033906e615087c906b6214a0dac5c90886177c3eb419d836a0dcc007806710c206ac0ce87d68367227c0da877904d606ca0dac26b033d06ce44181b18702006c44a84ab0fad06be007886082df003c0b78852802b006c039801510a606bc3e040158ada01cc00d8883035e1ed41ac81b10c52189c31c864d002906c6039801b110606bc3da819906b202c4117832d0882193431b856d09dd06be23583d2835b089c0d68751015a1f2a0d6c0df0ea106ae1c083891085069e42c856b1125068641e81070f7d067e5d58072833b0d5400d80e880cf214c3e4806710d106460c887c48337201c40187b50ffe041c0b9caaf02e506563e2810510a106465dc8870831f112c21a418d8666304a0c5c44d15e905fe0558b1882130dec084416984ca213209fc7b500021f72088c0e305a1040e1b38327140a010c2bc82ed141d03e658e8311066a0442021c5cd01de2ea41b9836708f217342df8bbb01f22b3428d801f0b52055c55f82e5027e0c7c14881930a8e0fcc02140f986ce11e42e68acd0a3616fc2d4815706222afc5d480f905ca0e9c1a640ef88f201de244847f00ed000603b8bfb0002) (ReplayFast.packedGroup 6 0x14200acbbb00b9002e5c2800b109a173400d8abf01522ecc05b8b850b9a01cc0f985af0a9603b40af826306460a945158a29145a289c25a84cf09fe14bc34686850a220fe41fd8af71445002e05b80bf0f55000e0078423016e107c00180730015000e211841f112a108c20f80030062005400f87d7016e1de417a80cd1809007e05b8779100e1f24020825f007d0056211841f112a108c3bc8015015e1f5a00ac031084602dc0018779083e00d4020801f102600543fd4041904a005443f401f884602dc20f800300621de401a801f0606086a01ac4230006107c01a825f0fae00fe44180b70ef206ac01f864d0bfa01f444a403f8882218201ac813100e1ed41c080968063107c0054003883e002c211841f04ce003c01880b7000616bc008801b0ef20c4c10d400384ce108c3bc841f001e098c001805a8063003c13384230ef2107c05b888302be098c001c003113e300c44a40039066208441d881f08d2000a017c0250171001e003859d095100b634d81168057022400b400d801a09a4132802b005a1d843ba876500820d8410b802f0c56015a017c779005e08c407a8752805b00343bd800d0ef217443bc847116d61dda015c00d0ef21744237842109161de423f8776801f00340848778801b00340008421009900061348169005a000410b800f17f620e2007c1690002085c01581af05060034134826b007e1f7c068806d13810006135826504d200340d78283006a00b40008031007e0c4401580e1181a04c2000c0350056003c0d78283001a0dcc134826b0002014c024803f807e0ca2024c26b04d200341b98169001e06bc0158049006a0994141804b039201a42228aa3007e04b2025c0590ad6012a02cc0f31045012e1ae805900961f1202cc38302e1014e0b4804906ba11dc5aa8ac701fa02a4029830702660a5c5c1882280a70a0c176404985060b2423b836702ea15e41768924800300d4132826b000201bc024815300ce23d2024c02d17f609a441c8001006a00ac00781af06ba05a4132804900ce1f141c1827105f208fc130861f0c4a18c40f485c701ca04da024c1af001e0d7401580ad045e18b41d282ca806b00ac016800f035e0d740b4800d04d209ac3fd8217006a05dc018813f1006054c0568082806b09ac007802d04d21fec3ee816901a20e1c0aa8217005606bc1ae8283001a0dcc132856b006a0c4402c847706ce05d42bc80e113b900d6141880302360bec0e3402b805a06bc141816904d209ac02487fb00a604540aa838700560c44089811b04c21acc5ad402b84d6003c016804904d21fec0d78053022a05a40688387042e099402c8367006a00ac17d8b1d100501663fd87b508da02b40b1849080a705a4135826900921fec10b802d001e06bc1ae800d02ee00c409f811302a611b4056823f0bf61a8c0b3828f09b500c61c7800104d209941358030809309a40bc81ae805b0034016847716aa09a401681af001a09ac00780fd0f121e3c0cc816906ba2b1c05485c70c5215ac5da402d805a09ac40b402d805a06bc0cc82690f1d00b600781af06ba0a0c0b4800d04d209ac02483291416014c4bf802d01b2024c4f2404b815a012a029c0eb0f1e1dfc025c5c7189e2ff2024c00d007f107c014400f801a0dcc00780b710c500c61ee8bc101f20a140d18449160e153c61d400f84d200341b9883b06b209ac40e819902d209943d88283001e171c31683a50c4a1814008803f0fb61304221817b0ff22f040cb8030807f09ac40e8269107606641418265019e040a007c0a9015a2b1c3ed400d801e00342e6806b00150036024800f02d209a400680c5007e014c1d780b701be0bb42bc804b13720c1c4104053801e09a401f800d018a02dc06f82ed00e1012e2da889e8093003c0b48269007e003406f80c504d61fec10b80490cd62072024c0b70b9a01ac04980e68063266c5948b370d7226744d381df12f5003e134803f001a037c025400d801e02dc1b3826904d60c9c0008265001600341c68311163a00c41768579145e00ac507400d801e05a4006800a801f1744029400d84d2003c01f826b0022003417685b5106d00fe005889504d6204401f85d100a609a402c8b6500920e3c5ce87cf105e21bc44b885b02a60d7c1c1856f02e1016613280e10fde09a401f85d100a6031406887cf105e02b44c8405388e601da01fc265108d00be1af8b98804f10fc1ef817e802f009c00b8109002e0c5c01381450ba212340558135007e174424685790a9a17440954017804e00bc00b807a805f00bc0138145013601ea017c05300b202640138145028e0bd403080190846172c0c780a1005e028c02f8221010e0c3c05e844f08de08142b085db053a0a9c003817f069a02443bb81a506f212ac04687f2817b009c01d807a8147009c0408145016201ea02fc053028e05140138423031e028400c85cb00c20204042805f061e021e2bc820480bf017c23f807a80bf108c243844f040a028c121826c80a7009c0a2814709022d9455b805300be021c38c80d3089601ec58b80b10bb60812030c15d02b600ba02cc061004e051403d805901572dac04dc44b01560f4416d40598a9e0162030c07b0132009c0a28061007211fc17a803b161e112c0558581013604745fc85fb10fa1fc4442409b81361f1a030c145004e11fc04c82f50076)) (q (ReplayFast.packedGroup 5 0x4040028af70016036c1c5401780060162004c0190051001e01d802f00920fa401f80d50871000600080890051000601e806100be000401484f107d20f34042803b005e009422780110026005c0038657086e2b3c2bc8b3102961324158802100d1000601e8001001228d2010c0170296022c07182228013018402f80588003018402f803d00520164008801707d20f34004800d00420734000802718b229fc0114027807600bc0128045003e015400b80e1004e1dd451489cb009e0c2406440279482007c0334021802e0fa40108a7f0cad008e51485a31499008600b814b086e0174264825f08c100265208011002e00341f483cd010a00ec0178025089e011400f80550092004c0048141004e01942c4806904460084266805b00f215e2010c02100460592034c11f000201e4090811680cb005c01d802f004a176c32b4009802e2f8c004806500cf0fec524406580fe013a030c0810051017e02f80850051017e001808e80b70ac41dd403d80b600f400b8a2480b701d401e85a5147900f601e806507b6023a027c805102a013c40040598a960042025c4bd0095002e3ac800a803f1514008401b861e050c0858147009a0354025801e8003006c000400980120002013c0270001015e16d8000807300e4000405582760002009c0130001014e0b98000809b05fc000404b80aa0002024c18f000101160c5800080330064000404396320002020cb65000100fe2478000807711fc00040358b960002018c5d1000100be2438000804b11c4000401d8ed203da00dc12f0052000c2e5853d02fa042400d801305de162c2c4833f16ca00e401d814f17c6062c070844f08c60204058826d004a00bc00e8239046a030426681170ac205341bc807f100a06a440c401d805204bc0a7808117c60bbc2c58589004a029c00e809f04fa00c40c682e88063029400d8029025e0c540188045027900c609c8656803704bc0b0802880231234000400b8eae02d43a640018ef2000405b88610022010c005401180361e64008803108ca0272018c79d0037220c05b8073019a00c4430801b035603a43eb4031806202dc3bc8073019a1f5c1c0801b073619342fe825f020e2fcc410403184c602dc03987d710a6041c2ff86390fae02dc42980ff019a006c0c4829704be061a005c0b7001603343eb8779003600d442987e90062041c40385fb0232181441282c304be210a01ac381073619342fe810710c100c642987e9020e11f42fd860504c605ec421400b910602543bc80731752006c12d803100161e5c1c08351073e192c30282c30f0500c61ba84790a420eda004c47f165e002416d401f8a96) (ReplayFast.packedGroup 3 0x9000600d400087ac8007111c018879b00030004006807a800300a40018039000a00040a8814f000e10dc00b801500a1001e01983eb008e012a000c003009200440428001078a015c097854b000d001601c800300560014026800b0082005c06a805101760f0a005c00300a600ac002814916ce004400d80490076010c2278039008a007c009800b018205aa005c00b0716036c016400b8ed21dd400e8a4307fe26b2002c02b0006014c0a18017006610dc00280b30af20402002c039000600ac00b8051006610dc002803715ee0402002c02b000600e4097801700a229f4019843700c604a417a8013001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18140 : (runProg 6 (evenMask 217) (s18140,get4 s18140 0) p18140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h42 h44 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u42 Z2245 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2254 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2256 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2258 42) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s18140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5354,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1026 88),Z7321,(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1943,Z3455⟩,⟨⟨Z176,(R (R (R Z5726 u39 39) u43 43) u103 103),Z176,Z176⟩,⟨Z1304,Z7537,Z1304,Z1304⟩,(R u109 Z2412 109),Z3799⟩,⟨⟨(R Z480 u12 12),(R (R Z6316 u16 16) u80 80),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u60 Z1422 60),(R u49 Z2688 49),Z4270⟩,⟨⟨(R Z773 u80 80),(R (R Z6780 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u63 (R u29 Z1557 29) 63),Z2999,(R Z4919 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5438 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u120 Z2070 120),Z3512⟩,⟨⟨(R u65 Z227 65),(R (R Z5855 u43 43) u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1343,(R u113 Z2514 113),Z3868⟩,⟨⟨Z541,Z6384,Z541,Z541⟩,(R Z1464 u124 124),(R u120 Z2774 120),Z4378⟩,⟨⟨Z908,(R (R Z6936 u16 16) u80 80),Z908,Z908⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u60 Z3067 60),(R (R (R Z5016 u12 12) u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5534 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z7462 u16 16) u80 80),Z1140,Z1140⟩,(R Z2240 u108 108),Z3591⟩,⟨⟨(R Z295 u72 72),Z6020,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1360,(R u113 Z2553 113),(R Z4062 u12 12)⟩,⟨⟨Z593,Z6520,Z593,Z593⟩,(R u93 Z1492 93),(R u120 Z2877 120),(R (R Z4642 u39 39) u103 103)⟩,⟨⟨Z967,(R (R Z7068 u16 16) u80 80),Z967,Z967⟩,(R Z1762 u106 106),Z3208,(R Z5122 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5627 u39 39) u48 48) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1232 88),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u109 Z2328 109),Z3641⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6148,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1394,(R u113 Z2604 113),Z4155⟩,⟨⟨(R Z692 u16 16),Z6620,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u29 Z1509 29),Z2946,(R (R (R Z4805 u39 39) u72 72) u103 103)⟩,⟨⟨Z1003,Z7104,Z1003,Z1003⟩,Z1854,Z3339,(R Z5230 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5373 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R (R Z7402 u16 16) u80 80),Z1030,Z1030⟩,Z1963,Z3464⟩,⟨⟨Z187,(R (R (R Z5753 u36 36) u39 39) u103 103),Z187,Z187⟩,⟨Z1315,Z7721,Z1315,Z1315⟩,(R (R Z2484 u80 80) u108 108),Z3816⟩,⟨⟨Z497,(R (R Z6336 u16 16) u80 80),Z497,Z497⟩,(R u60 Z1431 60),Z2734,(R Z4294 u48 48)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6788 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u63 (R u29 Z1568 29) 63),Z3041,(R (R Z4947 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5465 u36 36) u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R (R Z7438 u16 16) u80 80),Z1112,Z1112⟩,(R u44 (R u42 Z2150 42) 44),Z3530⟩,⟨⟨Z247,Z5964,Z247,Z247⟩,Z1347,(R u113 Z2521 113),Z3877⟩,⟨⟨Z545,Z6408,Z545,Z545⟩,(R u29 Z1470 29),Z2787,Z4426⟩,⟨⟨Z927,(R (R Z6941 u16 16) u80 80),Z927,Z927⟩,(R u88 Z1641 88),(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z5030 u12 12) u39 39) u43 43) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5554 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z7474 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2313 109),Z3613⟩,⟨⟨Z300,Z6052,Z300,Z300⟩,Z1370,(R u113 Z2557 113),(R (R Z4102 u12 12) u48 48)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6548,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u93 Z1497 93),(R u120 Z2883 120),(R (R (R Z4745 u12 12) u43 43) u72 72)⟩,⟨⟨Z983,(R (R Z7074 u16 16) u80 80),Z983,Z983⟩,(R (R Z1788 u36 36) u39 39),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5143 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5658 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z7495,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,(R u45 Z2337 45),Z3647⟩,⟨⟨Z360,Z6192,Z360,Z360⟩,Z1407,(R u113 Z2615 113),Z4194⟩,⟨⟨Z714,Z6664,Z714,Z714⟩,(R u93 Z1530 93),(R u60 (R u42 Z2958 42) 60),(R Z4836 u72 72)⟩,⟨⟨(R Z1010 u24 24),(R (R Z7192 u16 16) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z1865 u108 108),Z3359,(R Z5263 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5382 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1034 88),(R (R Z7409 u16 16) u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1973,Z3491⟩,⟨⟨Z191,(R (R (R Z5766 u36 36) u39 39) u103 103),Z191,Z191⟩,⟨Z1328,(R Z7841 u64 64),Z1328,Z1328⟩,(R u49 Z2491 49),Z3823⟩,⟨⟨(R Z507 u106 106),(R (R Z6342 u16 16) u80 80),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1445,(R Z2755 u56 56),Z4322⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6886 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u93 Z1590 93),(R (R Z3048 u124 124) u127 127),(R Z4964 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5475 u43 43),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),(R (R Z7442 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2230,Z3538⟩,⟨⟨Z263,Z5980,Z263,Z263⟩,Z1352,(R u49 Z2527 49),Z3881⟩,⟨⟨Z550,Z6436,Z550,Z550⟩,(R (R u29 Z1483 29) u61 61),(R u120 Z2817 120),Z4518⟩,⟨⟨Z933,(R (R (R Z6945 u16 16) u64 64) u80 80),Z933,Z933⟩,(R Z1655 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z5049 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5593 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1178 88),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u109 Z2317 109),Z3617⟩,⟨⟨Z308,Z6084,Z308,Z308⟩,Z1380,(R u49 Z2578 49),Z4126⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6564,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u29 Z1501 29),(R u120 Z2887 120),(R (R Z4758 u36 36) u72 72)⟩,⟨⟨Z988,(R (R Z7079 u16 16) u80 80),Z988,Z988⟩,(R Z1814 u103 103),(R u120 Z3310 120),(R Z5159 u43 43)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5675 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z7513,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2358 109),Z3691⟩,⟨⟨Z406,(R (R Z6294 u16 16) u80 80),Z406,Z406⟩,Z1411,Z2628,Z4210⟩,⟨⟨(R Z720 u80 80),Z6680,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u93 Z1534 93),Z2979,(R (R (R Z4863 u36 36) u48 48) u72 72)⟩,⟨⟨Z1018,Z7202,Z1018,Z1018⟩,(R Z1869 u108 108),Z3395,(R Z5280 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5395 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R (R Z7415 u16 16) u80 80),Z1065,Z1065⟩,(R (R (R (R Z2051 u36 36) u39 39) u48 48) u56 56),Z3501⟩,⟨⟨(R u1 Z195 1),(R (R Z5802 u43 43) u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1335,(R u113 Z2508 113),Z3854⟩,⟨⟨(R Z511 u106 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z511 u106 106),(R Z511 u106 106)⟩,Z1453,(R Z2760 u56 56),(R Z4350 u48 48)⟩,⟨⟨Z894,Z6914,Z894,Z894⟩,Z1606,(R u60 (R u44 Z3060 44) 60),(R (R Z4997 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5494 u43 43) u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1133 88),(R (R Z7451 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R Z2236 u108 108),Z3566⟩,⟨⟨Z290,Z6000,Z290,Z290⟩,Z1356,(R u49 Z2531 49),(R (R Z3974 u12 12) u72 72)⟩,⟨⟨Z560,Z6500,Z560,Z560⟩,(R u93 Z1488 93),(R u120 (R u88 Z2870 88) 120),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨Z958,Z6989,Z958,Z958⟩,(R u113 (R u65 Z1701 65) 113),Z3197,(R (R Z5094 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5612 u36 36) u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1184 88),(R (R Z7484 u16 16) u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 Z2321 109),Z3632⟩,⟨⟨Z343,(R (R Z6110 u16 16) u80 80),Z343,Z343⟩,Z1385,(R u49 Z2589 49),Z4142⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6588,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1505 29),(R u113 Z2921 113),(R Z4787 u72 72)⟩,⟨⟨Z993,Z7084,Z993,Z993⟩,Z1847,Z3319,(R (R Z5178 u43 43) u48 48)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5709 u36 36) u39 39) u103 103),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1286 93),Z7522,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2365 109),Z3765⟩,⟨⟨(R u65 Z440 65),(R (R Z6300 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1415,(R u120 Z2660 120),Z4254⟩,⟨⟨(R Z747 u16 16),(R Z6708 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1553,(R (R Z2995 u106 106) u124 124),(R (R (R (R Z4878 u39 39) u48 48) u72 72) u103 103)⟩,⟨⟨(R u88 Z1022 88),(R (R Z7298 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1924,Z3427,(R Z5305 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5358 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1027 88),(R (R Z7398 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1948,Z3456⟩,⟨⟨Z177,(R (R (R Z5727 u39 39) u48 48) u103 103),Z177,Z177⟩,⟨Z1307,Z7555,Z1307,Z1307⟩,(R u109 Z2421 109),Z3800⟩,⟨⟨Z486,(R (R Z6320 u16 16) u80 80),Z486,Z486⟩,Z1424,(R u49 Z2694 49),Z4278⟩,⟨⟨(R Z774 u80 80),(R (R Z6782 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u29 Z1564 29),(R u63 (R u60 Z3000 60) 63),(R (R Z4932 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5449 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u120 Z2073 120),Z3525⟩,⟨⟨(R u65 Z232 65),Z5874,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1344,(R u113 Z2515 113),Z3873⟩,⟨⟨Z542,Z6388,Z542,Z542⟩,(R Z1465 u124 124),(R u120 Z2775 120),Z4386⟩,⟨⟨Z920,(R (R Z6937 u16 16) u80 80),Z920,Z920⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u60 (R u44 Z3068 44) 60),(R (R Z5019 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5537 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R (R Z7465 u16 16) u80 80),Z1146,Z1146⟩,(R u45 Z2297 45),Z3593⟩,⟨⟨(R Z296 u72 72),Z6024,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1362,(R u113 Z2554 113),(R Z4070 u12 12)⟩,⟨⟨Z594,Z6524,Z594,Z594⟩,(R u93 Z1493 93),(R u120 (R u88 Z2879 88) 120),(R (R Z4733 u12 12) u72 72)⟩,⟨⟨Z970,(R (R Z7069 u16 16) u80 80),Z970,Z970⟩,(R Z1763 u106 106),Z3209,(R Z5132 u43 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5645 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z7490,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z2329,Z3642⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6152,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1395,(R u113 Z2605 113),(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R Z694 u16 16),Z6624,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u29 Z1510 29),(R u60 Z2947 60),(R (R Z4808 u48 48) u72 72)⟩,⟨⟨Z1004,(R Z7171 u64 64),Z1004,Z1004⟩,Z1857,Z3351,(R Z5242 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5374 u36 36) u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z7403 u16 16) u80 80),Z1031,Z1031⟩,Z1969,Z3465⟩,⟨⟨(R Z188 u72 72),(R (R Z5756 u36 36) u48 48),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1321,Z7730,Z1321,Z1321⟩,(R Z2485 u80 80),Z3817⟩,⟨⟨Z499,(R (R Z6338 u16 16) u80 80),Z499,Z499⟩,Z1440,Z2744,Z4306⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6790 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u63 (R u29 Z1569 29) 63),Z3045,(R (R Z4956 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5468 u36 36) u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R (R Z7439 u16 16) u80 80),Z1113,Z1113⟩,(R u44 (R u42 Z2151 42) 44),Z3531⟩,⟨⟨Z255,Z5968,Z255,Z255⟩,Z1348,(R u49 Z2523 49),Z3878⟩,⟨⟨Z546,Z6412,Z546,Z546⟩,(R u29 Z1473 29),(R u63 Z2802 63),(R Z4446 u43 43)⟩,⟨⟨Z930,(R (R Z6942 u16 16) u80 80),Z930,Z930⟩,(R u88 Z1643 88),(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z5031 u12 12) u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5560 u39 39) u43 43) u103 103),Z88,Z88⟩,⟨(R Z1169 u24 24),(R (R Z7475 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2314 109),Z3614⟩,⟨⟨Z303,Z6064,Z303,Z303⟩,Z1375,(R u113 Z2558 113),(R (R Z4104 u12 12) u48 48)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6552,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u93 Z1498 93),(R u120 (R u88 Z2884 88) 120),(R (R (R Z4746 u12 12) u48 48) u72 72)⟩,⟨⟨Z984,(R (R Z7076 u16 16) u80 80),Z984,Z984⟩,(R (R Z1789 u36 36) u43 43),(R u120 Z3304 120),(R Z5148 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5664 u36 36) u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z7499,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,(R u45 Z2338 45),Z3649⟩,⟨⟨Z366,Z6216,Z366,Z366⟩,Z1408,(R u113 Z2616 113),Z4198⟩,⟨⟨Z715,Z6668,Z715,Z715⟩,(R u93 Z1531 93),(R u60 Z2959 60),(R (R Z4854 u48 48) u72 72)⟩,⟨⟨(R Z1011 u24 24),(R (R Z7199 u16 16) u80 80),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z1866 u108 108),Z3385,(R (R (R Z5269 u36 36) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5385 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1039,Z1039⟩,Z1974,Z3495⟩,⟨⟨(R Z192 u72 72),(R (R Z5781 u36 36) u48 48),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1329,(R Z7842 u64 64),Z1329,Z1329⟩,(R u49 Z2505 49),Z3825⟩,⟨⟨(R Z508 u106 106),(R (R Z6344 u16 16) u80 80),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1447,(R Z2756 u56 56),Z4326⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6890,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u93 Z1591 93),(R (R Z3050 u124 124) u127 127),(R (R (R Z4971 u12 12) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5476 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2231,Z3540⟩,⟨⟨Z267,Z5988,Z267,Z267⟩,Z1353,(R u49 Z2528 49),Z3882⟩,⟨⟨Z555,Z6440,Z555,Z555⟩,(R u93 Z1484 93),(R u120 Z2820 120),(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z934,Z6948,Z934,Z934⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3182 u61 61) u64 64),(R Z5068 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5603 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1179 88),(R (R Z7480 u16 16) u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u109 Z2318 109),Z3618⟩,⟨⟨(R Z322 u39 39),Z6092,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1382,(R u49 Z2579 49),Z4130⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6572,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1502 29),(R u49 Z2895 49),(R (R (R Z4760 u39 39) u72 72) u103 103)⟩,⟨⟨Z989,(R (R Z7080 u16 16) u80 80),Z989,Z989⟩,Z1815,(R (R Z3313 u124 124) u127 127),(R Z5160 u48 48)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5682 u39 39) u48 48) u103 103),Z141,Z141⟩,⟨(R u29 Z1261 29),Z7516,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2359 109),Z3694⟩,⟨⟨(R u1 Z408 1),(R (R Z6296 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1412,(R u60 Z2637 60),Z4218⟩,⟨⟨(R Z721 u80 80),(R Z6688 u64 64),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u93 Z1535 93),Z2990,(R (R Z4866 u36 36) u72 72)⟩,⟨⟨Z1019,Z7209,Z1019,Z1019⟩,(R Z1870 u108 108),Z3399,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5403 u43 43) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2053 u36 36) u39 39) u56 56),Z3505⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5823 u39 39) u43 43) u48 48) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1336,(R u113 Z2510 113),Z3860⟩,⟨⟨Z512,Z6352,Z512,Z512⟩,(R Z1461 u124 124),(R u120 Z2762 120),(R Z4352 u48 48)⟩,⟨⟨Z901,(R (R Z6932 u16 16) u80 80),Z901,Z901⟩,(R (R Z1627 u16 16) u24 24),(R u60 Z3061 60),(R (R (R Z5004 u12 12) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5501 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2237 u108 108),Z3572⟩,⟨⟨Z291,Z6008,Z291,Z291⟩,Z1357,(R u49 Z2532 49),(R (R Z3975 u12 12) u72 72)⟩,⟨⟨Z561,Z6504,Z561,Z561⟩,(R u93 Z1489 93),(R u120 (R u88 Z2873 88) 120),(R Z4603 u48 48)⟩,⟨⟨Z959,(R Z6991 u64 64),Z959,Z959⟩,Z1712,Z3205,(R Z5096 u43 43)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5617 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1186,Z1186⟩,(R u109 Z2323 109),Z3633⟩,⟨⟨(R Z347 u72 72),(R (R Z6112 u16 16) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1388,(R u49 Z2590 49),Z4146⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6592,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1506 29),(R u113 Z2928 113),(R Z4788 u72 72)⟩,⟨⟨Z997,Z7089,Z997,Z997⟩,Z1848,Z3320,(R Z5185 u48 48)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5712 u36 36) u48 48),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u93 Z1287 93),Z7525,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2382,Z3767⟩,⟨⟨Z455,(R (R Z6306 u16 16) u80 80),Z455,Z455⟩,(R u60 Z1417 60),(R u120 Z2673 120),Z4258⟩,⟨⟨(R Z748 u16 16),(R (R Z6716 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u29 Z1554 29),(R (R Z2996 u106 106) u124 124),(R (R (R Z4881 u39 39) u72 72) u103 103)⟩,⟨⟨Z1023,(R (R Z7305 u16 16) u80 80),Z1023,Z1023⟩,Z1936,Z3451,(R Z5322 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5365 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1028 88),(R (R Z7400 u16 16) u80 80),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1961,Z3460⟩,⟨⟨Z182,(R (R Z5730 u39 39) u103 103),Z182,Z182⟩,⟨Z1309,Z7586,Z1309,Z1309⟩,(R Z2482 u108 108),Z3811⟩,⟨⟨Z488,(R (R Z6328 u16 16) u80 80),Z488,Z488⟩,(R u60 Z1426 60),(R u113 Z2714 113),(R (R Z4282 u39 39) u103 103)⟩,⟨⟨Z776,(R (R Z6785 u16 16) u80 80),Z776,Z776⟩,(R u63 (R u29 Z1566 29) 63),(R u63 (R u60 Z3006 60) 63),(R (R Z4942 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5459 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R (R Z7435 u16 16) u80 80),Z1091,Z1091⟩,(R u45 (R u42 Z2089 42) 45),Z3527⟩,⟨⟨(R u65 Z233 65),Z5956,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1345,(R u113 Z2517 113),Z3874⟩,⟨⟨Z543,Z6389,Z543,Z543⟩,(R u29 Z1468 29),Z2780,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z924,(R (R Z6938 u16 16) u80 80),Z924,Z924⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u60 (R u44 Z3072 44) 60),(R (R (R Z5021 u12 12) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5543 u36 36) u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z7466 u16 16) u80 80),Z1148,Z1148⟩,(R u45 Z2303 45),Z3594⟩,⟨⟨(R Z297 u72 72),(R (R Z6042 u16 16) u80 80),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1368,(R u113 Z2555 113),(R Z4086 u12 12)⟩,⟨⟨Z599,(R Z6532 u64 64),Z599,Z599⟩,(R u93 Z1494 93),(R u120 (R u88 Z2881 88) 120),(R (R Z4736 u12 12) u72 72)⟩,⟨⟨Z979,(R (R Z7071 u16 16) u80 80),Z979,Z979⟩,Z1765,(R u63 Z3229 63),(R Z5133 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5653 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z7491,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,(R u45 (R u42 Z2335 42) 45),Z3644⟩,⟨⟨Z354,Z6160,Z354,Z354⟩,Z1396,(R u113 Z2613 113),(R Z4171 u48 48)⟩,⟨⟨(R Z695 u16 16),Z6656,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u93 Z1527 93),(R u60 (R u42 Z2949 42) 60),(R (R (R Z4818 u39 39) u72 72) u103 103)⟩,⟨⟨Z1005,(R (R Z7188 u16 16) u80 80),Z1005,Z1005⟩,Z1860,Z3352,(R Z5253 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5376 u36 36) u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1032 88),(R (R Z7405 u16 16) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1971,Z3488⟩,⟨⟨(R Z189 u72 72),(R (R (R (R Z5762 u36 36) u39 39) u43 43) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1322,(R Z7811 u64 64),Z1322,Z1322⟩,(R (R Z2486 u80 80) u108 108),Z3820⟩,⟨⟨Z502,(R (R Z6340 u16 16) u80 80),Z502,Z502⟩,Z1441,Z2753,Z4314⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6791 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u93 Z1580 93),(R (R Z3046 u124 124) u127 127),(R (R (R Z4958 u12 12) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5471 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z7440 u16 16) u80 80),Z1114,Z1114⟩,(R u44 (R u42 Z2152 42) 44),Z3533⟩,⟨⟨Z261,(R (R Z5972 u16 16) u80 80),Z261,Z261⟩,Z1349,(R u49 Z2525 49),Z3879⟩,⟨⟨Z547,Z6428,Z547,Z547⟩,(R u29 Z1474 29),(R u63 Z2805 63),Z4462⟩,⟨⟨Z931,(R (R Z6943 u16 16) u80 80),Z931,Z931⟩,(R u88 Z1647 88),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5034 u12 12) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5561 u39 39) u48 48) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),(R (R Z7476 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u109 Z2315 109),Z3615⟩,⟨⟨Z305,Z6068,Z305,Z305⟩,Z1376,Z2574,(R Z4114 u12 12)⟩,⟨⟨(R Z615 u108 108),Z6556,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u93 Z1499 93),(R u120 (R u88 Z2885 88) 120),(R Z4752 u72 72)⟩,⟨⟨Z985,(R (R Z7077 u16 16) u80 80),Z985,Z985⟩,Z1799,(R u120 Z3305 120),(R (R (R Z5149 u36 36) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5666 u36 36) u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z7500 u64 64),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,(R u45 Z2339 45),Z3651⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6224,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1409,(R u113 Z2617 113),Z4202⟩,⟨⟨(R Z718 u80 80),(R Z6672 u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u93 Z1532 93),(R u60 (R u42 Z2962 42) 60),(R (R Z4859 u36 36) u72 72)⟩,⟨⟨(R u88 Z1016 88),(R (R Z7200 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1867,Z3392,(R (R Z5272 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z7412 u16 16) u80 80),Z1042,Z1042⟩,Z1976,Z3498⟩,⟨⟨(R Z193 u72 72),(R (R (R Z5791 u39 39) u48 48) u103 103),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1330,(R Z7852 u64 64),Z1330,Z1330⟩,(R u113 Z2506 113),Z3830⟩,⟨⟨(R Z509 u106 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1450,(R Z2757 u56 56),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6902 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u93 Z1593 93),(R u60 Z3054 60),(R (R Z4974 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5482 u39 39) u43 43) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1124 88),(R (R Z7447 u16 16) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2233,Z3542⟩,⟨⟨Z281,Z5992,Z281,Z281⟩,Z1354,(R u49 Z2529 49),Z3885⟩,⟨⟨Z557,Z6444,Z557,Z557⟩,(R u93 Z1485 93),(R (R Z2839 u103 103) u127 127),(R (R (R Z4557 u36 36) u39 39) u103 103)⟩,⟨⟨Z936,Z6953,Z936,Z936⟩,(R u49 (R u1 Z1675 1) 49),(R Z3183 u61 61),(R Z5083 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5609 u36 36) u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),(R (R Z7481 u16 16) u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨(R Z323 u39 39),Z6096,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1383,(R u49 Z2587 49),Z4134⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6580,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u29 Z1503 29),(R u49 Z2908 49),(R Z4766 u72 72)⟩,⟨⟨Z991,(R (R (R Z7081 u16 16) u64 64) u80 80),Z991,Z991⟩,(R Z1817 u103 103),Z3317,(R (R (R Z5166 u39 39) u43 43) u103 103)⟩⟩,⟨⟨⟨Z147,(R (R Z5693 u43 43) u48 48),Z147,Z147⟩,⟨(R u29 Z1267 29),Z7517,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2363 109),Z3756⟩,⟨⟨(R u1 Z420 1),(R (R Z6297 u16 16) u80 80),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1413,(R u60 Z2643 60),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨Z722,Z6692,Z722,Z722⟩,(R u93 Z1536 93),(R (R Z2993 u106 106) u124 124),(R (R (R Z4868 u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 Z1020 88),(R (R Z7293 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u109 Z1905 109),Z3413,(R (R (R Z5286 u39 39) u43 43) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5410 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2067,Z3506⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5826 u39 39) u43 43) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1337,(R u113 Z2511 113),Z3861⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z6366,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,(R Z1462 u124 124),(R u120 Z2764 120),Z4362⟩,⟨⟨Z906,(R (R Z6933 u16 16) u80 80),Z906,Z906⟩,(R (R Z1628 u24 24) u64 64),(R u60 (R u44 Z3062 44) 60),(R (R Z5007 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5516 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1135 88),(R (R Z7455 u16 16) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2238 u108 108),Z3574⟩,⟨⟨Z293,Z6012,Z293,Z293⟩,Z1358,(R u113 Z2551 113),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨Z562,Z6512,Z562,Z562⟩,(R u93 Z1490 93),(R u120 (R u88 Z2875 88) 120),(R (R (R Z4630 u39 39) u48 48) u103 103)⟩,⟨⟨Z960,(R Z7035 u64 64),Z960,Z960⟩,(R Z1735 u36 36),Z3206,(R Z5097 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5620 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R (R Z7486 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2325 109),Z3635⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6120,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1389,(R u49 Z2591 49),(R Z4150 u36 36)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6600 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1507 29),(R u113 Z2933 113),(R (R Z4794 u48 48) u72 72)⟩,⟨⟨Z998,Z7092,Z998,Z998⟩,Z1850,Z3333,(R Z5203 u48 48)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5717 u39 39) u103 103),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1292 93),Z7529,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3793⟩,⟨⟨Z459,(R (R Z6308 u16 16) u80 80),Z459,Z459⟩,Z1418,(R Z2678 u124 124),Z4262⟩,⟨⟨(R Z771 u80 80),(R (R Z6733 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u29 Z1555 29),(R Z2997 u106 106),(R Z4906 u12 12)⟩,⟨⟨Z1024,Z7309,Z1024,Z1024⟩,Z1937,Z3452,(R Z5335 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5368 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z7401 u16 16) u80 80),Z1029,Z1029⟩,Z1962,Z3462⟩,⟨⟨Z183,(R Z5745 u48 48),Z183,Z183⟩,⟨Z1310,Z7720,Z1310,Z1310⟩,(R (R Z2483 u80 80) u108 108),Z3813⟩,⟨⟨Z491,(R (R Z6332 u16 16) u80 80),Z491,Z491⟩,(R u60 Z1428 60),Z2731,(R Z4290 u43 43)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6787 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u29 Z1567 29),(R u63 Z3012 63),(R (R (R Z4944 u12 12) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5464 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z7436 u16 16) u80 80),Z1095,Z1095⟩,(R u109 Z2121 109),Z3528⟩,⟨⟨Z244,Z5960,Z244,Z244⟩,Z1346,(R u113 Z2519 113),Z3875⟩,⟨⟨Z544,Z6396,Z544,Z544⟩,(R u29 Z1469 29),Z2785,(R Z4404 u48 48)⟩,⟨⟨Z926,(R (R Z6940 u16 16) u80 80),Z926,Z926⟩,(R u88 Z1637 88),(R (R u60 Z3074 60) u64 64),(R (R Z5024 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5551 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1161,Z1161⟩,(R u45 Z2305 45),Z3595⟩,⟨⟨(R Z299 u72 72),(R (R Z6044 u16 16) u80 80),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1369,(R u113 Z2556 113),(R (R Z4098 u12 12) u43 43)⟩,⟨⟨Z605,Z6536,Z605,Z605⟩,(R u93 Z1496 93),(R u120 (R u88 Z2882 88) 120),(R (R (R (R Z4743 u12 12) u39 39) u72 72) u103 103)⟩,⟨⟨Z982,(R (R Z7073 u16 16) u80 80),Z982,Z982⟩,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5140 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5657 u43 43),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z7492,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u45 (R u42 Z2336 42) 45),Z3645⟩,⟨⟨Z357,Z6184,Z357,Z357⟩,Z1406,(R u113 Z2614 113),Z4190⟩,⟨⟨Z696,Z6660,Z696,Z696⟩,(R u93 Z1529 93),(R u42 Z2956 42),(R (R Z4833 u48 48) u72 72)⟩,⟨⟨Z1009,(R (R Z7191 u16 16) u80 80),Z1009,Z1009⟩,Z1863,Z3357,(R (R Z5260 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5377 u36 36) u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1033 88),(R (R Z7408 u16 16) u80 80),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1972,Z3489⟩,⟨⟨(R Z190 u72 72),(R (R (R (R Z5763 u36 36) u39 39) u48 48) u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1327,Z7840,Z1327,Z1327⟩,(R (R Z2487 u80 80) u108 108),Z3821⟩,⟨⟨Z506,(R (R Z6341 u16 16) u80 80),Z506,Z506⟩,Z1442,Z2754,Z4318⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u93 Z1582 93),(R (R Z3047 u124 124) u127 127),(R (R Z4961 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5473 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1116 u24 24),(R (R Z7441 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u42 Z2156 42),Z3536⟩,⟨⟨Z262,Z5976,Z262,Z262⟩,Z1351,(R u49 Z2526 49),Z3880⟩,⟨⟨Z548,Z6432,Z548,Z548⟩,(R u29 Z1477 29),(R (R Z2810 u39 39) u56 56),(R Z4490 u43 43)⟩,⟨⟨Z932,(R (R Z6944 u16 16) u80 80),Z932,Z932⟩,(R u88 Z1650 88),Z3158,(R (R (R Z5042 u12 12) u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5579 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1177 88),(R (R Z7477 u16 16) u80 80),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u109 Z2316 109),Z3616⟩,⟨⟨Z306,Z6080,Z306,Z306⟩,Z1378,(R u49 Z2576 49),Z4122⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6560,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1500,(R u120 (R u88 Z2886 88) 120),(R Z4757 u72 72)⟩,⟨⟨Z986,(R (R Z7078 u16 16) u80 80),Z986,Z986⟩,Z1800,Z3306,(R (R Z5157 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5672 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,Z7512,Z1254,Z1254⟩,(R u109 Z2357 109),Z3672⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z6234 u16 16) u80 80),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1410,Z2626,Z4206⟩,⟨⟨(R Z719 u80 80),Z6676,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u93 Z1533 93),(R u42 Z2965 42),(R (R (R (R Z4860 u36 36) u39 39) u72 72) u103 103)⟩,⟨⟨Z1017,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1017,Z1017⟩,(R Z1868 u108 108),Z3393,(R (R Z5277 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5392 u39 39) u48 48) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z7414 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2030,Z3500⟩,⟨⟨Z194,(R (R Z5794 u39 39) u103 103),Z194,Z194⟩,Z1333,(R u113 Z2507 113),Z3841⟩,⟨⟨(R Z510 u106 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1451,(R Z2758 u56 56),(R Z4346 u43 43)⟩,⟨⟨Z883,Z6903,Z883,Z883⟩,(R Z1604 u127 127),(R u60 (R u44 Z3055 44) 60),(R (R Z4986 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5483 u39 39) u48 48) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1132 88),(R (R Z7450 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2235,Z3564⟩,⟨⟨Z282,Z5996,Z282,Z282⟩,Z1355,(R u49 Z2530 49),(R (R Z3973 u12 12) u72 72)⟩,⟨⟨Z559,Z6496,Z559,Z559⟩,(R u93 Z1486 93),(R u120 Z2868 120),(R (R (R Z4560 u36 36) u39 39) u103 103)⟩,⟨⟨Z941,Z6984,Z941,Z941⟩,(R u113 (R u65 Z1695 65) 113),Z3195,(R Z5092 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5611 u36 36) u43 43),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨Z340,(R Z6100 u64 64),Z340,Z340⟩,Z1384,(R u49 Z2588 49),Z4138⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6584,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1504 29),(R Z2916 u61 61),(R Z4768 u72 72)⟩,⟨⟨Z992,Z7082,Z992,Z992⟩,Z1845,Z3318,(R (R (R Z5167 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5700 u48 48),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1281 93),Z7520,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2364 109),Z3763⟩,⟨⟨(R u65 Z434 65),(R (R Z6298 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1414,(R (R Z2651 u36 36) u56 56),(R Z4230 u43 43)⟩,⟨⟨Z724,Z6704,Z724,Z724⟩,Z1552,(R Z2994 u124 124),(R (R (R (R Z4877 u39 39) u43 43) u72 72) u103 103)⟩,⟨⟨(R u88 Z1021 88),(R (R Z7294 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u109 Z1906 109),Z3424,(R (R (R Z5287 u39 39) u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5426 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u120 Z2068 120),Z3508⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5830 u39 39) u48 48) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1342,(R u113 Z2512 113),Z3866⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z6368,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,(R Z1463 u124 124),(R u120 Z2773 120),Z4370⟩,⟨⟨Z907,(R (R Z6935 u16 16) u80 80),Z907,Z907⟩,(R (R Z1629 u16 16) u64 64),(R u60 (R u44 Z3066 44) 60),(R (R (R (R Z5013 u12 12) u36 36) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5527 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),(R (R Z7459 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R Z2239 u108 108),Z3589⟩,⟨⟨(R Z294 u72 72),Z6016,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1359,(R u113 Z2552 113),(R Z4050 u12 12)⟩,⟨⟨Z563,Z6516,Z563,Z563⟩,(R u93 Z1491 93),(R u120 (R u88 Z2876 88) 120),(R (R (R Z4632 u39 39) u48 48) u103 103)⟩,⟨⟨Z962,(R (R Z7053 u16 16) u80 80),Z962,Z962⟩,Z1750,Z3207,(R Z5110 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5626 u39 39) u43 43) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,(R u109 Z2326 109),Z3639⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6132,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1391,(R u113 Z2603 113),Z4154⟩,⟨⟨Z671,Z6608,Z671,Z671⟩,(R u29 Z1508 29),Z2942,(R (R Z4803 u36 36) u72 72)⟩,⟨⟨Z999,Z7096,Z999,Z999⟩,Z1851,Z3337,(R Z5217 u48 48)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5720 u48 48),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u93 Z1293 93),Z7533,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2409 109),Z3794⟩,⟨⟨(R u42 Z478 42),(R (R Z6312 u16 16) u80 80),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u60 Z1420 60),(R u49 Z2682 49),Z4266⟩,⟨⟨(R Z772 u80 80),(R (R Z6779 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u29 Z1556 29),(R (R Z2998 u106 106) u124 124),(R (R Z4916 u12 12) u48 48)⟩,⟨⟨Z1025,Z7314,Z1025,Z1025⟩,Z1940,Z3454,(R Z5347 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18140 ok18140)
