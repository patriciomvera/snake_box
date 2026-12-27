import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 7305649320498383061004) (lf 57349)) (node (lf 1368227) (lf 1008922871206674499) (lf 8707800060372300988486) (lf 1368227)) (node (lf 1026932878448541828) (lf 963862685005971496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709823844560) (lf 1130533258909286422) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7305658333200028598407) (lf 3178857) (lf 9076770939857856561166) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 7084360455804573614104) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 123156980039726) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621353597059760200) (lf 1130517868027969592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 663565) (lf 711654507528044572) (lf 8707836062781040951318) (lf 663565)) (node (lf 11289920812058490978322) (lf 9371729701549977747484) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704738771093) (lf 954868679756546112) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1130538762775740532) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346069) (lf 878307492130979886) (lf 16375611508) (lf 48929945346069)) (node (lf 2056371) (lf 9371756724247253647390) (lf 2056371) (lf 2056371)) (node (lf 14564384921) (lf 1130485979237498892) (lf 14564384921) (lf 14564384921)) (node (lf 8658083905) (lf 7674728314962298044424) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1597575) (lf 3260743) (lf 8707745985290935238668) (lf 1597575)) (node (lf 125906229502117) (lf 7084252369413516525592) (lf 9076770976141740277840) (lf 125906229502117)) (node (lf 48933166964805) (lf 7822203208151649861676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 16845946950) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3195253) (lf 135249863294996) (lf 9597722763)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 9371900848231422787630) (lf 7449665551) (lf 7449665551)) (node (lf 16040943819) (lf 1130531062973005892) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 963856087936163868) (lf 107763280150566) (lf 46732801155093)) (node (lf 103916265447589) (lf 7822284264148849655836) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 963886874261880904) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 7969633025762309292040) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307280507017) (lf 1008905279020490804) (lf 9002983975657512042532) (lf 119307280507017)) (node (lf 12953559213) (lf 1144001175227007006) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 10403037198) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 7969930263337716285448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 7305586271203111387150) (lf 4630814725)) (node (lf 783718705347707014) (lf 7895918115857467949080) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933703852041) (lf 117659287601196) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 16846340214) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3441021) (lf 8707836061681529323540) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 7084261378811794538524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 918833285130944564) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 1130537660177088582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 963857187447791646) (lf 127556503011396) (lf 117108525670533)) (node (lf 31339638497305) (lf 6420223629252828135454) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 1130481580922486792) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798361) (lf 7674521149379438624776) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269907) (lf 15033983072) (lf 7305793459875714990136) (lf 1269907)) (node (lf 12819226783) (lf 8264916056523206393896) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1071941932995690510) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 1044909888931430408) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 8560036925811680657422) (lf 1543626759)) (node (lf 3825541157) (lf 7084324427007554584600) (lf 3825541157) (lf 3825541157)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 936839992360697894) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 783709901133471768) (lf 7305739397988488773654) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 9371702679952213475356) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 13690830920) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040960233) (lf 1130533263338471512) (lf 16040960233) (lf 16040960233))) (node (node (lf 87421443301523) (lf 878300894926897196) (lf 135253889826896) (lf 87421443301523)) (node (lf 516157) (lf 9371720695450234617886) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 1130517864806744072) (lf 53332287348809) (lf 53332287348809)) (node (lf 8658002029) (lf 7305649318299359805448) (lf 8658002029) (lf 8658002029))) (node (node (lf 10551960965571011592206) (lf 112155286896707) (lf 891820486949388356) (lf 10551960965571011592206)) (node (lf 614467) (lf 9371756729744811786280) (lf 614467) (lf 614467)) (node (lf 1144037465621446814) (lf 1044920335634071572) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309861) (lf 82472767504396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 7231871351402665394188) (lf 548871)) (node (lf 29140078370853) (lf 1008923970718318659) (lf 936857582734803014) (lf 29140078370853)) (node (lf 5839069255) (lf 8265060171711282511912) (lf 5839069255) (lf 5839069255)) (node (lf 942183) (lf 1130538756467507222) (lf 942183) (lf 942183))) (node (node (lf 4899282953) (lf 3309929) (lf 82473304375316) (lf 4899282953)) (node (lf 828755251310133384) (lf 9371756720948718764056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707800064226900869260) (lf 7822284274044454305838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621353597059530792) (lf 1130534360702631992) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1543675923) (lf 783712101566103580) (lf 91270471270436) (lf 1543675923)) (node (lf 1089970077883973778) (lf 7527082315773431414812) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 7822338327135587500096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679253) (lf 6789032397843495747592) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759285257) (lf 954858784151855150) (lf 7969741127546529169444) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 116558836432926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272217) (lf 1130504670935449612) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 8781532959386884407304) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3408201) (lf 8707754992490189996044) (lf 1597587)) (node (lf 8412526037914533249156) (lf 7895909108658213191704) (lf 1098992666878574672) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 98967589650476) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 14496235547) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 8560027921910960783380) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 963853888912949272) (lf 7315234853) (lf 7315234853)) (node (lf 12322920488879407054862) (lf 105565196386356) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315742797) (lf 1130538759554515012) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516071190675) (lf 774706001822973982) (lf 135251071254566) (lf 99516071190675)) (node (lf 103915996881045) (lf 918820090991411228) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1144037459110920264) (lf 52232641372183) (lf 52232641372183)) (node (lf 13798732086116386390102) (lf 81372987424776) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 119309428007049) (lf 12886237248) (lf 8560118003799113007142) (lf 119309428007049)) (node (lf 12684992669) (lf 9371900839435329765406) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 828747553117241358) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 9002947931467330224136) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 91268994875406) (lf 13221568645)) (node (lf 1035923583015338118) (lf 6641584554839210524696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485877768) (lf 7527136367765052981292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 828752501791981604) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907278172292) (lf 3359103) (lf 90170020102166) (lf 774704907278172292)) (node (lf 3154436111) (lf 7895918118056491204636) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 7896125296833490157620) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 138001997889606) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822122132367603810436) (lf 1144021518340046878) (lf 13154385988) (lf 7822122132367603810436)) (node (lf 11511056563710483300376) (lf 7895963155152276619294) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122609976533143) (lf 10402988040) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443580601) (lf 90169080578056) (lf 16443580601) (lf 16443580601))) (node (node (lf 1279038238836817932) (lf 107215269199936) (lf 7969885253729721565240) (lf 1279038238836817932)) (node (lf 1581121) (lf 7084333443002902364200) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 1130485979774369812) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 1071931486695702536) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 8560172033800502018062) (lf 4764917767)) (node (lf 57728185999397) (lf 7895981166252251250712) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124496039062568972) (lf 98967723868206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 864774695835664408) (lf 7305793441184017317910) (lf 95667109314694)) (node (lf 3154485289) (lf 7084324429206577840156) (lf 3154485289) (lf 3154485289)) (node (lf 64327135043605) (lf 17046683720) (lf 64327135043605) (lf 64327135043605)) (node (lf 15973843176) (lf 138003205849176) (lf 15973843176) (lf 15973843176))) (node (node (lf 118207768879239) (lf 94562832375852) (lf 130856380121176) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 783713201413275678) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287332377) (lf 1130531058946473992) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 7231871349203642138632) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 117653516124227) (lf 8781587035567761784900) (lf 105014031999119)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450662480) (lf 1130538756333289492) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3260711) (lf 90169349013516) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707610877302113878028) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1144037459110920259) (lf 972886379753832518) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9371900844932887904296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 16845684774) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 3244397) (lf 101165002326036) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 116558433779736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449747527) (lf 918829986596061230) (lf 7449747527) (lf 7449747527)) (node (lf 1908965) (lf 138001058365496) (lf 1908965) (lf 1908965))) (node (node (lf 12013723795) (lf 864776894858919964) (lf 114360215797796) (lf 12013723795)) (node (lf 64325255864357) (lf 10469572636) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 7896161332227578953792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 8559919828922833928200) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428896601853558792) (lf 13087703092) (lf 8560118002699601379364) (lf 10330428896601853558792)) (node (lf 532541) (lf 864777994706092062) (lf 532541) (lf 532541)) (node (lf 680011) (lf 1062926485121359884) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 7674737322161552801800) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 8560262104693537964044) (lf 1409359877)) (node (lf 10847144907794660253730) (lf 6346391613663047041048) (lf 1062968267906056280) (lf 10847144907794660253730)) (node (lf 57729259986953) (lf 7822230229749414133804) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 16846225512) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946263557) (lf 3309943) (lf 7969822183543728963604) (lf 1946263557)) (node (lf 95119232770189) (lf 8265096191712208519192) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 123157382692916) (lf 5436448841) (lf 5436448841)) (node (lf 13429720636300764741676) (lf 1130517868967493702) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136283283) (lf 10603749406) (lf 114361557975096) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7896125283639350624284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 9371954907919625748556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 7969660047360073564168) (lf 16577880279) (lf 16577880279))) (node (node (lf 7969822186296669536392) (lf 1597512) (lf 891803994274971686) (lf 7969822186296669536392)) (node (lf 4362592287) (lf 6420241649148895789096) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 891797947900542990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 8707836055084459556872) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 118756785979406) (lf 11074183301)) (node (lf 22542605918217) (lf 7527028270378879615000) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 9371810775139363586092) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 1044925283906158628) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 114359276273686) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 6641584557038233780252) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 8265105214304626065460) (lf 14295916691) (lf 14295916691)) (node (lf 17114718443) (lf 1130533262801600592) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957885309060) (lf 11274838056) (lf 129755660517446) (lf 7822230220957885309060)) (node (lf 101716973658265) (lf 6641602572536254922782) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076798002144061571222) (lf 1130494775062216712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306679992) (lf 108860778528776) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 121506572181645) (lf 954870336271843392) (lf 8560262128882793775160) (lf 121506572181645)) (node (lf 106115624304824) (lf 7895990182247599030312) (lf 106115624304824) (lf 106115624304824)) (node (lf 778271) (lf 747682760227078164) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 7231763265011608305676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 8560181040999756775438) (lf 11208302727)) (node (lf 7046766601) (lf 7084333434206809341976) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871749) (lf 7822230230848925761582) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739465) (lf 918817891968114712) (lf 7969885235038023893014) (lf 1006739465)) (node (lf 385065) (lf 7895981168451274506268) (lf 385065) (lf 385065)) (node (lf 12544308434414017740820) (lf 139651667968076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 15839592656) (lf 1130537662458789992) (lf 15839592656) (lf 15839592656))) (node (node (lf 7895918115861830975622) (lf 963864884028997667) (lf 130857453863016) (lf 7895918115861830975622)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 12691760790363645214744) (lf 1130537656016338952) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093889002892771967038) (lf 8707610875103090622472) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 999903581552459926) (lf 954875276826345539) (lf 8560262135479863541828) (lf 999903581552459926)) (node (lf 97926681115943860034904130) (lf 864783492264230952) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337444088873040) (lf 1130494776001740822) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3178801) (lf 108861046964236) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 8560117989505461846028) (lf 1597573)) (node (lf 125905692598437) (lf 6346382606463792283672) (lf 1044943973791891526) (lf 125905692598437)) (node (lf 126457193447558) (lf 6641611587432091074604) (lf 126457193447558) (lf 126457193447558)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 756688309476966532) (lf 3162479) (lf 118757188632596) (lf 756688309476966532)) (node (lf 15772000427) (lf 864774696171208728) (lf 15772000427) (lf 15772000427)) (node (lf 5033746447) (lf 7822338317239982850094) (lf 5033746447) (lf 5033746447)) (node (lf 7449976939) (lf 1130517868833275972) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 918820090991370268) (lf 134151425392676) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 9371909865326282195008) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547861) (lf 6124958618387998687240) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 918833285130780707) (lf 8707755005684329529380) (lf 84122774184073)) (node (lf 4094009373) (lf 9371810767442782191646) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 698139315632504846) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 9003056020057410568204) (lf 2483134469)) (node (lf 96218610196615) (lf 7084261376612771282968) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 105564659515436) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 16375513115) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3219847) (lf 8560181044298291658772) (lf 42334217805837)) (node (lf 130303739076749) (lf 6346391615862070296604) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 7822284277342989189172) (lf 663625) (lf 663625)) (node (lf 15906676941) (lf 1130531063107223622) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190661) (lf 86866250981406) (lf 12349079608) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 137998641618964) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365782) (lf 666607520231620616) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 237595) (lf 14227767363) (lf 8560262118987189125158) (lf 237595)) (node (lf 8523341855) (lf 774711499716657192) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 972862741193359374) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 972852294893371400) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 9530507278) (lf 1006706695)) (node (lf 7046766631) (lf 9371702677753190219800) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 7822338316140471222316) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154370575) (lf 711652306357305368) (lf 135249997512726) (lf 3154370575)) (node (lf 131403384938639) (lf 7527028272577902870556) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 116561118134336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 1130538760359821392) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256524826167014998022) (lf 107213658587176) (lf 13288603718) (lf 10256524826167014998022)) (node (lf 12953526441) (lf 7527046288075924013086) (lf 12953526441) (lf 12953526441)) (node (lf 1777753) (lf 1130511267736879112) (lf 1777753) (lf 1777753)) (node (lf 134155989614776) (lf 129751499767816) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 990895282651873420) (lf 1008913531800387648) (lf 8560181070686570725444) (lf 990895282651873420)) (node (lf 12953567416) (lf 810740296735686696) (lf 12953567416) (lf 12953567416)) (node (lf 15101321375) (lf 1130511268542185492) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 8707502790911056789516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 8560226076996030562318) (lf 13355835527)) (node (lf 128104447402149) (lf 7895990173451506008088) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 11677532206) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 137999850405926) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940873) (lf 1008913529116033048) (lf 8560226081394077073430) (lf 5435940873)) (node (lf 532525) (lf 783712101901647900) (lf 532525) (lf 532525)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 1130537662727225452) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191810515078) (lf 1144021519279570988) (lf 135255768875116) (lf 963857191810515078)) (node (lf 1564827) (lf 810734799177547806) (lf 1564827) (lf 1564827)) (node (lf 14564384981) (lf 85221279006728) (lf 14564384981) (lf 14564384981)) (node (lf 1148555360443547838) (lf 7674674271766769500168) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 319523) (lf 1008918473160097859) (lf 1044942874280263748) (lf 319523)) (node (lf 125908377247941) (lf 8265006128515753967656) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 1130512368188047382) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391797) (lf 129751768203276) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 7969732107153134878732) (lf 286725)) (node (lf 1400995) (lf 1008922877850550356) (lf 8781587036667273412678) (lf 1400995)) (node (lf 1026937276495052932) (lf 1144006672785145896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843877) (lf 1071941933532561430) (lf 843877) (lf 843877))) (node (node (lf 1122313) (lf 3211625) (lf 972855593428254734) (lf 1122313)) (node (lf 128105521160357) (lf 810731500642664472) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 139649654702126) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760168) (lf 1130522266074546232) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 663561) (lf 878288799225069596) (lf 972859991474765846) (lf 663561)) (node (lf 12148170899) (lf 98966515908636) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 963875879145504832) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 5239505895649074839560) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 107214061240366) (lf 16509829238) (lf 31337759301641)) (node (lf 1400987) (lf 105563719991326) (lf 1400987) (lf 1400987)) (node (lf 15101272277) (lf 10403020812) (lf 15101272277) (lf 15101272277)) (node (lf 70927023611969) (lf 7969876220142187741192) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1204363) (lf 3293511) (lf 882782501369053196) (lf 1204363)) (node (lf 6641602578041397330052) (lf 702645109585575960) (lf 972891877311971408) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 13959299099) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3277173) (lf 9933160468) (lf 13624254603)) (node (lf 3020251149) (lf 9371810764144247308312) (lf 3020251149) (lf 3020251149)) (node (lf 12322920488879407054918) (lf 8265105211006091182126) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040943787) (lf 1130533261996294212) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 1144000075715338268) (lf 108862791794726) (lf 46732801187861)) (node (lf 103916265447573) (lf 7896071240443822080028) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 1144030862041055304) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 8559928836122088685576) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007063) (lf 1008913530995081268) (lf 972867688056160292) (lf 119309428007063)) (node (lf 12953559197) (lf 7896125284738862252062) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 16845488142) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 8560226073697495678984) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7969669057857863204878) (lf 9463472261)) (node (lf 1035923583082487970) (lf 9371657641756916432920) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729796874249) (lf 123156845821996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1269888) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 3473789) (lf 972858891963138068) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 711654507863588892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 954862082686779444) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 1107994370387132486) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 963877533244899358) (lf 129755526299716) (lf 117110136348821)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 698139315229851656) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 7969669054559328321544) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269899) (lf 17046683715) (lf 7674728341350577111096) (lf 1269899)) (node (lf 17114325167) (lf 9371720700947792756776) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 1130534357884059662) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 8781713103371979554824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 7305793436785970806798) (lf 2617368583)) (node (lf 2751766537) (lf 774702703623634968) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531386436) (lf 8265105209906579554348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 878297595049787416) (lf 7674674279463350894614) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 14227767368) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040960209) (lf 1130534362850115672) (lf 16040960209) (lf 16040960209))) (node (node (lf 118207768879251) (lf 13087637548) (lf 13959692368) (lf 118207768879251)) (node (lf 499739) (lf 6641611579735509680158) (lf 499739) (lf 499739)) (node (lf 53332287348761) (lf 972862740790706184) (lf 53332287348761) (lf 53332287348761)) (node (lf 208915800162364) (lf 7969732104954111623176) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 10551960982613777399830) (lf 112163272884296) (lf 7969930296323065118788) (lf 10551960982613777399830)) (node (lf 680003) (lf 105564391079976) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7231799293808627335180) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 7305658327697637818380) (lf 286739)) (node (lf 29140078338053) (lf 1144031961552699459) (lf 8560262136579375169606) (lf 29140078338053)) (node (lf 6912925767) (lf 9371864816135868874792) (lf 6912925767) (lf 6912925767)) (node (lf 843843) (lf 137998776664086) (lf 843843) (lf 843843))) (node (node (lf 40134926082057) (lf 3342697) (lf 7674521155976508391444) (lf 40134926082057)) (node (lf 1044936279962468516) (lf 105563317338136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854109071898132620) (lf 7896071250339426730030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621353596925313064) (lf 1130537659237564472) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 101166076067876) (lf 10134659219)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 7896125303430559924288) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 7231754255613330292744) (lf 7852679221) (lf 7852679221))) (node (node (lf 48929945329673) (lf 963865983540813870) (lf 8560036937906308562980) (lf 48929945329673)) (node (lf 1548349) (lf 117658348077086) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638552) (lf 1130511268005314572) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3187075) (lf 9002893888271801679880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 891789700623810572) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8707908156658962727000) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7084360466799689891884) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 14496784472) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3211639) (lf 7231952420594004721684) (lf 1155085)) (node (lf 7315234829) (lf 1143997876692123672) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879407022094) (lf 12080185396) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7315742765) (lf 107760730013723) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235091) (lf 878296495940796446) (lf 11141120038) (lf 117108257235091)) (node (lf 134702859460773) (lf 954848888547246108) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 9371900864724097204300) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537856004198) (lf 6051198663690790535176) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 828746454143238280) (lf 12885450816) (lf 828753599491670054) (lf 828746454143238280)) (node (lf 864795044384964764) (lf 8265105202209998159902) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728667) (lf 1130504671069667342) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 9076734907762302648328) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 107761669537806) (lf 10000375941)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 882795697320525860) (lf 16443547845) (lf 16443547845))) (node (node (lf 918820095354028164) (lf 3383707) (lf 101165136543766) (lf 918820095354028164)) (node (lf 7449468967) (lf 9371657643955939688476) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 9371864822732938641460) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 1130522267685158992) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957885309074) (lf 878296496611885096) (lf 114362497499206) (lf 7822230220957885309074)) (node (lf 106115288703145) (lf 8264898036627138740254) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 16845438984) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443449529) (lf 91268592222216) (lf 16443449529) (lf 16443449529))) (node (node (lf 1279055281468424212) (lf 918839882200670272) (lf 9076689898154307928120) (lf 1279055281468424212)) (node (lf 8657575997) (lf 783718698971414568) (lf 8657575997) (lf 8657575997)) (node (lf 8523604055) (lf 9932333076) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 1098953084459974664) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 882783600880680974) (lf 4765048839)) (node (lf 57727112224777) (lf 9371720692151699734552) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 7084360467899201519662) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988618) (lf 878307490654584856) (lf 7674728322658879438870) (lf 95668115988618)) (node (lf 4362461229) (lf 774704902646890524) (lf 4362461229) (lf 4362461229)) (node (lf 12544308436063486623812) (lf 116561923440716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 130857723298000) (lf 1130533264412213352) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118208171532435) (lf 107213927022636) (lf 135254426697816) (lf 118208171532435)) (node (lf 1564861) (lf 7527055295275178770462) (lf 1564861) (lf 1564861)) (node (lf 48933972287513) (lf 1130533257969762312) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023792239) (lf 7305658325498614562824) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 122606218043535) (lf 117660831105096) (lf 9002947964452679057476) (lf 122606218043535)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 1585320401457315920) (lf 10403102742) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 91268860657676) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 747674512547692556) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1144037463741677664) (lf 8707908146763358076998) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 8265105207707556298792) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892581) (lf 12349300792) (lf 1892581) (lf 1892581))) (node (node (lf 756688309476966532) (lf 3260781) (lf 107762072190996) (lf 756688309476966532)) (node (lf 3154485291) (lf 117657945423896) (lf 3154485291) (lf 3154485291)) (node (lf 5436399631) (lf 954858784151896110) (lf 5436399631) (lf 5436399631)) (node (lf 15638241449) (lf 891820488761327684) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 118758262374436) (lf 14161207443)) (node (lf 64325255864341) (lf 112160655638556) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 8265096213702441074752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 630578723212591112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573028832560988180) (lf 864790088998453300) (lf 882795695508586532) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 7527136360068471586846) (lf 4094074925) (lf 4094074925)) (node (lf 1558297153620230170) (lf 1130534357749841932) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3318163) (lf 7969885227341442498568) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 8707836057283482812428) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 6420178589958019465240) (lf 9003074085033454960744) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 7896017206044386557996) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852630117) (lf 15838961772) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020136461) (lf 3342711) (lf 8560117993903508357140) (lf 3020136461)) (node (lf 130303739125925) (lf 9371900836136794882072) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 139650057355316) (lf 6510223437) (lf 6510223437)) (node (lf 15906726093) (lf 972886381565771846) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657349) (lf 13087522846) (lf 118759604551736) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 9371864809538799108124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 9371909876321398472788) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 8559955857719852957704) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878684850667656) (lf 13690830883) (lf 7969930279830390702118) (lf 972878684850667656)) (node (lf 8523358271) (lf 6641602578033813061672) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 1130512367651176462) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 8781623031379431981064) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 127552879132686) (lf 13221666949)) (node (lf 57727112241189) (lf 7822176175558769311768) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053954476615417994) (lf 918828887084433452) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892455) (lf 1107975678689460260) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3539327) (lf 118757322850326) (lf 918828892453707908)) (node (lf 131403384971431) (lf 92369446043676) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 9371909858729212428340) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1071971070926241872) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 13087604776) (lf 130855172161606) (lf 1237015)) (node (lf 12416622761) (lf 94568603549726) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 828747552714588168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306548920) (lf 114358336749576) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 846763051944411276) (lf 963875879145463872) (lf 9076770962947600744504) (lf 846763051944411276)) (node (lf 106115624304824) (lf 8264925063722461151272) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523603999) (lf 1130494775867523092) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 7305550241306580729868) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 9076689875064563744782) (lf 13355786375)) (node (lf 57728185999369) (lf 783709902878392344) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 7896017207143898185774) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 1107976778201088038) (lf 16040911047) (lf 16040911047))) (node (node (lf 122893) (lf 918841536568459288) (lf 8560181045397803286550) (lf 122893)) (node (lf 532527) (lf 9371720694350722990108) (lf 532527) (lf 532527)) (node (lf 119311307530437) (lf 117661971955796) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 1130538761970434152) (lf 1990771) (lf 1990771))) (node (node (lf 963857191877664914) (lf 963864884029186092) (lf 134155988795496) (lf 963857191877664914)) (node (lf 2056381) (lf 9371729702649489375262) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438467608) (lf 1107970729612066824) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884494345342271550) (lf 747672313524437000) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 999903581552459918) (lf 954875284275494988) (lf 8707836088069808390212) (lf 999903581552459918)) (node (lf 97926681079912863791333380) (lf 7527136365566029725736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 1130504671606538262) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 114358605185036) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 7305793435686459179020) (lf 1138823)) (node (lf 99517145063557) (lf 6420169582758764707864) (lf 1098987169320435782) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351))) (node (node (lf 92369178402950) (lf 3285391) (lf 127553281785876) (lf 92369178402950)) (node (lf 11745452171) (lf 7527136356769936703512) (lf 11745452171) (lf 11745452171)) (node (lf 7449698319) (lf 7896125293534955274286) (lf 7449698319) (lf 7449698319)) (node (lf 7315742795) (lf 972885282054144068) (lf 7315742795) (lf 7315742795))) (node (node (lf 46731190509587) (lf 918841536836894748) (lf 135250937036836) (lf 46731190509587)) (node (lf 101716973740197) (lf 139648446742556) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317923927) (lf 954875276826345544) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443547829) (lf 7231763262812585050120) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 918833285130903604) (lf 891802894763343908) (lf 101715094462613)) (node (lf 499757) (lf 918821190503039006) (lf 499757) (lf 499757)) (node (lf 2056413) (lf 1130484879860072462) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 9002902895471056437256) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 1044912087954685964) (lf 4630618117)) (node (lf 127005338443943) (lf 711652308840333336) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 11543314476) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 16846323828) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3375485) (lf 891794098670321684) (lf 95118293049483)) (node (lf 846771849111306380) (lf 6420178592157042720796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794705) (lf 7896071253637961613364) (lf 794705) (lf 794705)) (node (lf 15906676909) (lf 1130533262130511942) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 107212987498526) (lf 108864805060676) (lf 117108257235077)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 2056219) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896681) (lf 82472499068936) (lf 16577896681) (lf 16577896681))) (node (node (lf 253979) (lf 14362001475) (lf 8707836071577133973542) (lf 253979)) (node (lf 12953575599) (lf 7527046293573482151976) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1044920335231418382) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 8707908112678497615880) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 6125057700878335901710) (lf 1543577607)) (node (lf 31338833174537) (lf 6420241640352802766872) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 7896125292435443646508) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 253967) (lf 711652308504789016) (lf 10067378198) (lf 253967)) (node (lf 131404458745999) (lf 7822176177757792567324) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 117660629778496) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 138002668978256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777031044749778962) (lf 1144021519011135528) (lf 118761215164496) (lf 10256777031044749778962)) (node (lf 12953526425) (lf 7822194193255813709854) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348821) (lf 891797947497889800) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 134149546344456) (lf 2089211) (lf 2089211))) (node (node (lf 8117414155484147122316) (lf 1144019866924613667) (lf 8707755023276515573828) (lf 8117414155484147122316)) (node (lf 12953551032) (lf 7527082322370501181480) (lf 12953551032) (lf 12953551032)) (node (lf 17114587351) (lf 1130512368053829652) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 81373255860236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 936826796409225230) (lf 11208417415)) (node (lf 101716168335497) (lf 8264925054926368129048) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510062301325) (lf 112161863598126) (lf 121510062301325) (lf 121510062301325)) (node (lf 15503777959) (lf 1130511270958104632) (lf 15503777959) (lf 15503777959))) (node (node (lf 663567) (lf 1143997876691820568) (lf 8707800033984021921814) (lf 663567)) (node (lf 532521) (lf 7527055294175667142684) (lf 532521) (lf 532521)) (node (lf 121510599237781) (lf 139652339056726) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 1130537662861443182) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 810743593928343587) (lf 135255903092846) (lf 1253401)) (node (lf 2056383) (lf 7527082316872943042590) (lf 2056383) (lf 2056383)) (node (lf 119311441764505) (lf 137997837139976) (lf 119311441764505) (lf 119311441764505)) (node (lf 1148555359906676926) (lf 7969822176946659196936) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 352291) (lf 1144026463994478659) (lf 1062957272789778500) (lf 352291)) (node (lf 117111747289221) (lf 9371810772940340330536) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095064) (lf 1130517865746268182) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 135249326424076) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 8560027917512914272268) (lf 548869)) (node (lf 1466531) (lf 1144030862041055299) (lf 9002947965552190685254) (lf 1466531)) (node (lf 8412670172895966150788) (lf 7822338313941447966760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827459) (lf 1130534358420930582) (lf 827459) (lf 827459))) (node (node (lf 2751668233) (lf 3228009) (lf 8707908115977032499214) (lf 2751668233)) (node (lf 128104447385737) (lf 7896017195049270280216) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 864786790799114286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282128667113555558440) (lf 1130531062167699512) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225023080049508360) (lf 774704902311346204) (lf 8707908120375079010326) (lf 1225023080049508360)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1008911876090298432) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 76974940848136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346057) (lf 918829986595848227) (lf 6789149506826970382372) (lf 48929945346057)) (node (lf 2056363) (lf 10603790366) (lf 2056363) (lf 2056363)) (node (lf 123709622493337) (lf 16845471756) (lf 123709622493337) (lf 123709622493337)) (node (lf 8657838145) (lf 8560172030501967134728) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3342663) (lf 7969885229540465754124) (lf 1335435)) (node (lf 8412526040113757855906) (lf 7526974227183351070744) (lf 8707908152260916215888) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 8264925065921484406828) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 13959913552) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3309941) (lf 7231862348601457147924) (lf 11476787339)) (node (lf 59926403964941) (lf 918817891968155672) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423588385046542) (lf 9371909855430677545006) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 1144021518205829148) (lf 118758396592166) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 8265006121918684200988) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1008923970718318664) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975260759) (lf 8781289765007005958152) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 101715094446217) (lf 1144013269854871604) (lf 8707908128071660404772) (lf 101715094446217)) (node (lf 12685058221) (lf 8265060166213724373022) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 747682759824424974) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 8707800026287440527368) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 9076473702282449567758) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 6346436649659320827928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745161) (lf 139649520484396) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 2056320) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3506557) (lf 8707908119275567382548) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 7526983236581629083676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 1144013269854912564) (lf 15101206733) (lf 15101206733)) (node (lf 8523735147) (lf 1130538759688732742) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 134153572876356) (lf 117110136283269)) (node (lf 1405158271937314840) (lf 7084306415907579953182) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116164759) (lf 1130484879457419272) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577667257) (lf 8559964864919107715080) (lf 16577667257) (lf 16577667257))) (node (node (lf 1286173) (lf 17047249022) (lf 8560172056890246201400) (lf 1286173)) (node (lf 17114325151) (lf 6641611585233067819048) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 1130538755930636302) (lf 8523620447) (lf 8523620447)) (node (lf 3440925) (lf 9003074032256896827400) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 7674728318260832927758) (lf 4764852231)) (node (lf 7046766629) (lf 7527046284777389129752) (lf 7046766629) (lf 7046766629)) (node (lf 12248998395249496195084) (lf 9371909854331165917228) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798631) (lf 1130522264866586662) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 10201096216) (lf 7969822184643240591382) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 6641602571436743295004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 14362001480) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040927441) (lf 1130537661385048152) (lf 16040927441) (lf 16040927441))) (node (node (lf 87421443301511) (lf 864785690750451747) (lf 127557845188696) (lf 87421443301511)) (node (lf 516147) (lf 95668115193886) (lf 516147) (lf 516147)) (node (lf 48934106505241) (lf 1130522262853320712) (lf 48934106505241) (lf 48934106505241)) (node (lf 208915800096828) (lf 8707601867903835865096) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 10551960982613777399822) (lf 116553870278723) (lf 8560226106682844512324) (lf 10551960982613777399822)) (node (lf 1614019) (lf 11274879016) (lf 1614019) (lf 1614019)) (node (lf 53332690018385) (lf 1130534358286712852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 7969669056758351577100) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 7969741114352389636108) (lf 548883)) (node (lf 88255274414894044227608610) (lf 1144031966183538774) (lf 8707836089169320017990) (lf 88255274414894044227608610)) (node (lf 5839052807) (lf 7896161319033439420456) (lf 5839052807) (lf 5839052807)) (node (lf 876611) (lf 11007123492) (lf 876611) (lf 876611))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 8559964871516177481748) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 10201137176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908967) (lf 1107986673805738040) (lf 1908967) (lf 1908967))) (node (node (lf 12013707411) (lf 10469531676) (lf 107763145932836) (lf 12013707411)) (node (lf 64324987412501) (lf 9371756723147742019612) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 8265060184905422045248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 7305541231908302716936) (lf 7852564565) (lf 7852564565))) (node (node (lf 48932092846101) (lf 1144009971319988270) (lf 8707610890496253411364) (lf 48932092846101)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 9076680864566774104072) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3375437) (lf 7969930265536739541004) (lf 1089541)) (node (lf 1368103) (lf 9371648634557661675544) (lf 9076843038133824847960) (lf 1368103)) (node (lf 57730333745223) (lf 810742495758942252) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 16846094424) (lf 7852597349) (lf 7852597349))) (node (node (lf 1946263563) (lf 3252619) (lf 7305739396888977145876) (lf 1946263563)) (node (lf 59926403915789) (lf 7896125281440327368728) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879004368910) (lf 112162266251316) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7315693645) (lf 138001863671876) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516339626131) (lf 783713201077731358) (lf 107764488110136) (lf 99516339626131)) (node (lf 134702322458773) (lf 1144000075715379228) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 8265105227498765598796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684411689229664342) (lf 7305577260705321746440) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 972861642219094152) (lf 13087801408) (lf 7969885243834116915238) (lf 972861642219094152)) (node (lf 1564735) (lf 9371909846634584522782) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 882790748645785614) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 936823497874341896) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 108861181181966) (lf 11074117765)) (node (lf 2751782949) (lf 7084306412609045069848) (lf 2751782949) (lf 2751782949)) (node (lf 630859) (lf 7896071249239915102252) (lf 630859) (lf 630859)) (node (lf 16443547813) (lf 891802896575283236) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 3408255) (lf 107762206408726) (lf 918828891447050372)) (node (lf 7449468943) (lf 6346436651858344083484) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 7896161325630509187124) (lf 14430150867) (lf 14430150867)) (node (lf 8523735087) (lf 1044949473161969744) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 878297596123529256) (lf 118760544075846) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 9371702681051725103134) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 738675560167014408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 15638143161) (lf 101164197019656) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279055281468424204) (lf 918841539252813888) (lf 8560226100085774745656) (lf 1279055281468424204)) (node (lf 8657575993) (lf 7527055300772736909352) (lf 8657575993) (lf 8657575993)) (node (lf 6376054815) (lf 10403086356) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 78074720927756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 7674737325460087685134) (lf 9597689991)) (node (lf 3825541129) (lf 6641611576436974796824) (lf 3825541129) (lf 3825541129)) (node (lf 114912724082885) (lf 810743595270570030) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988614) (lf 83567716098072) (lf 8560172038198548529174) (lf 95668115988614)) (node (lf 385069) (lf 7527046286976412385308) (lf 385069) (lf 385069)) (node (lf 12544182333624451366932) (lf 117661435084876) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 15973843152) (lf 1071984265065775208) (lf 15973843152) (lf 15973843152))) (node (node (lf 118208171532423) (lf 918828887084392492) (lf 14496563288) (lf 118208171532423)) (node (lf 1548467) (lf 7822203200455068467230) (lf 1548467) (lf 1548467)) (node (lf 53332287234073) (lf 1071941932593037320) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093889002893308969054) (lf 7969741112153366380552) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 855771350710796430) (lf 139646433034307) (lf 9076734940747651481668) (lf 855771350710796430)) (node (lf 1613893) (lf 123156577386536) (lf 1613893) (lf 1613893)) (node (lf 1585337444088922200) (lf 16845553686) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3326247) (lf 101164465455116) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7305739392490930634764) (lf 1204357)) (node (lf 99517413531813) (lf 5829873772398985314328) (lf 9003056051943247773766) (lf 99517413531813)) (node (lf 126458200121538) (lf 9371909852132142661672) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925349) (lf 16845832248) (lf 1925349) (lf 1925349))) (node (node (lf 83572078723204) (lf 3309933) (lf 108861583835156) (lf 83572078723204)) (node (lf 11745468587) (lf 123155503644696) (lf 11745468587) (lf 11745468587)) (node (lf 7449747471) (lf 963865983540854830) (lf 7449747471) (lf 7449747471)) (node (lf 15638241449) (lf 1130512371275055172) (lf 15638241449) (lf 15638241449))) (node (node (lf 7748434236364146507923) (lf 85766739353628) (lf 127554355527716) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 116558702215196) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 78074452492296) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560988168) (lf 878307492533633076) (lf 7969885242734605287460) (lf 10330573028832560988168)) (node (lf 4094074909) (lf 7822284265248361283614) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 972854493916626956) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 6641539518842936737816) (lf 1099008060041363564) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 15973179502) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3449251) (lf 7674737328758622568468) (lf 5167620109)) (node (lf 103915460010125) (lf 9371909843336049639448) (lf 103915460010125) (lf 103915460010125)) (node (lf 663629) (lf 864790089333997620) (lf 663629) (lf 663629)) (node (lf 15906726061) (lf 1130522267014070342) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339658901) (lf 864777994370547742) (lf 127555697705016) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8265096193911231774748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 9371954912317672259668) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 8707529810309797806088) (lf 17114783959) (lf 17114783959))) (node (node (lf 972878684850651272) (lf 13690830915) (lf 8707800042780114944038) (lf 972878684850651272)) (node (lf 4228243487) (lf 94569274638376) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 9002983960264349253640) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 130851414065166) (lf 13221798021)) (node (lf 3825541159) (lf 7895963151853741735960) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 954857684640268332) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 90170356400164) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3178881) (lf 127553416003606) (lf 1171471)) (node (lf 131403384971407) (lf 7084306414808068325404) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 12885491776) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 1130534362313244752) (lf 17114718439) (lf 17114718439))) (node (node (lf 17044108140563) (lf 864783491727163427) (lf 134153707094086) (lf 17044108140563)) (node (lf 12416622745) (lf 7084324430306089467934) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 1130504670667014152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1108019664322756792) (lf 118756383326216) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990878240020267148) (lf 963877535526600768) (lf 7674737355146901635140) (lf 990878240020267148)) (node (lf 106115624304824) (lf 9371729708147047514152) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 1130504671472320532) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 7969633027961332547596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 891790800135438350) (lf 10134610055)) (node (lf 101716168335525) (lf 7527055291976643887128) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510062301381) (lf 9371756733043346669614) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435940877) (lf 954846689523949592) (lf 891795198181949462) (lf 5435940877)) (node (lf 4362444841) (lf 95667980976156) (lf 4362444841) (lf 4362444841)) (node (lf 119311307530389) (lf 123159530176596) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 138004279591016) (lf 7986913395) (lf 7986913395))) (node (node (lf 963853893275631750) (lf 1008900880973979692) (lf 135255500439656) (lf 963853893275631750)) (node (lf 1564851) (lf 98966650126366) (lf 1564851) (lf 1564851)) (node (lf 12691792317210304249880) (lf 1130538755527983112) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1148555360443678942) (lf 7231952413996934955016) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140077751713934) (lf 963882476215304259) (lf 972885280242204740) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 7822284270745919422504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961617) (lf 1130511268676403222) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195187) (lf 118756651761676) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 7969876222341210996748) (lf 1204359)) (node (lf 125906229469349) (lf 6641530511643681980440) (lf 8560262142076933308496) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 7084333445201925619756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 13288128539) (lf 1990887) (lf 1990887))) (node (node (lf 92369178402948) (lf 3482023) (lf 129752305074196) (lf 92369178402948)) (node (lf 15772016811) (lf 7822284261949826400280) (lf 15772016811) (lf 15772016811)) (node (lf 7449862215) (lf 9371864819434403758126) (lf 7449862215) (lf 7449862215)) (node (lf 16040960235) (lf 1130522266879852612) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 954848888547205148) (lf 11006902308) (lf 29139004497941)) (node (lf 99517816152213) (lf 864776895194464284) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 963882476215304264) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 7305550239107557474312) (lf 16443416757) (lf 16443416757))) (node (node (lf 119307280507029) (lf 954862082686738484) (lf 8560262117887677497380) (lf 119307280507029)) (node (lf 499741) (lf 954849988058873886) (lf 499741) (lf 499741)) (node (lf 1810587) (lf 698140415144149006) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 9076689871766028861448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 1062926486464200716) (lf 2483200005)) (node (lf 127004935774343) (lf 7526983234382605828120) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 16509747227) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3391869) (lf 8560226080294565445652) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 6641539521041959993372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 8265006135112823734324) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 1071965573368102982) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136316053) (lf 918821190502998046) (lf 114362363281476) (lf 117110136316053)) (node (lf 35737953542185) (lf 9371954881531346681884) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 138005084799003) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896665) (lf 7231799291609604079624) (lf 16577896665) (lf 16577896665))) (node (node (lf 1286299) (lf 14362894422) (lf 8707908129171172032550) (lf 1286299)) (node (lf 12953575583) (lf 7822194198753371848744) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 1130531059349127182) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 8781695088973470040072) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 7305649321597894688782) (lf 2617319431)) (node (lf 57728185999399) (lf 6641602569237720039448) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 9371864818334892130348) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 385039) (lf 878294296514854936) (lf 8560027923010472411158) (lf 385039)) (node (lf 855780147877691534) (lf 7895963154052764991516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 123158187999296) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773452463) (lf 1044953871208480856) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777027746147745798) (lf 878297596391964716) (lf 127557308317776) (lf 10256777027746147745798)) (node (lf 12416524441) (lf 7895981169550786134046) (lf 12416524441) (lf 12416524441)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 135249057988616) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 1144019866924638272) (lf 9002902928456405270596) (lf 1302559)) (node (lf 565315) (lf 7822230227550390878248) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1130517865612050452) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 7305577262904345001996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8560262105793049591822) (lf 13355901063)) (node (lf 128105521160359) (lf 9371729699350954491928) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 116559910174766) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 891813891691561016) (lf 1908841) (lf 1908841))) (node (node (lf 106505) (lf 1143997876692082712) (lf 936831194455736342) (lf 106505)) (node (lf 1369129474180087848) (lf 7822203199355556839452) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 134704738771141) (lf 139653010145376) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1130538762373087342) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 11677319203) (lf 15972958318) (lf 13745439023113)) (node (lf 1466539) (lf 7822230222052832739358) (lf 1466539) (lf 1466539)) (node (lf 15101272279) (lf 1130481581190922252) (lf 15101272279) (lf 15101272279)) (node (lf 9408965512754617893054) (lf 8560117987306438590472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 1144026468625399884) (lf 7969930297422576746566) (lf 417827)) (node (lf 1026937276964839618) (lf 918826688061177896) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709958095056) (lf 1130522263792844822) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178809) (lf 9396289548) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 8707601870102859120652) (lf 155655)) (node (lf 1351717) (lf 1144030866671910996) (lf 9076734941847163109446) (lf 1351717)) (node (lf 1630279) (lf 7896125290236420390952) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1130537656955863062) (lf 876647) (lf 876647))) (node (node (lf 4899151881) (lf 3260777) (lf 1044913187466313742) (lf 4899151881)) (node (lf 128105521160329) (lf 8264952076524132401176) (lf 128105521160329) (lf 128105521160329)) (node (lf 8117504253868195217548) (lf 7527136368864564609070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282128667113555558440) (lf 1071957876786708536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 878296495806578716) (lf 9076843001849941131286) (lf 1204243)) (node (lf 16308920467) (lf 810733699665920028) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1144019866924679232) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 6124949611188743929864) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846103) (lf 918829986596020270) (lf 7305658340891777351716) (lf 48932092846103)) (node (lf 2056347) (lf 112160789856286) (lf 2056347) (lf 2056347)) (node (lf 14564368537) (lf 1130494775330652172) (lf 14564368537) (lf 14564368537)) (node (lf 1729453183866765376) (lf 8707745983091911983112) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 1597579) (lf 3375433) (lf 8560181039900245147660) (lf 1597579)) (node (lf 8412490009117514285188) (lf 7822122132363240767512) (lf 1044949471350030416) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 9371729710346070769708) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 16846028880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3342709) (lf 7969732111551181389844) (lf 13624270987)) (node (lf 3020201997) (lf 954846689523990552) (lf 3020201997) (lf 3020201997)) (node (lf 12322920481182422974478) (lf 9371954891426951331886) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 878294296917508126) (lf 127554489745446) (lf 86321931657363)) (node (lf 134702591025317) (lf 9371810766343270563868) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 1144031961552699464) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162455) (lf 639585922467348488) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 119307280490633) (lf 12885426211) (lf 1044925282094219300) (lf 119307280490633)) (node (lf 12685058205) (lf 9371864810638310735902) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 1130494775464869902) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 8781587002582412951560) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 90169483231246) (lf 11074084997)) (node (lf 1035920284480454790) (lf 6420223625954293252120) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135164195684672269221896) (lf 864785691287486508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 747687708499165220) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3539325) (lf 1098959681529741332) (lf 112711552966797)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 15034097868) (lf 7822338320538517733428) (lf 15034097868) (lf 15034097868)) (node (lf 7449960495) (lf 108860241657883) (lf 7449960495) (lf 7449960495))) (node (node (lf 6641530511650192507012) (lf 1144001175226966046) (lf 135253084520516) (lf 6641530511650192507012)) (node (lf 1405154423310975000) (lf 756691603649003550) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804653068487) (lf 698140414741495816) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580633) (lf 8707538817509052563464) (lf 16443580633) (lf 16443580633))) (node (node (lf 10478020865789331144716) (lf 105557948653632) (lf 7674737348549831868472) (lf 10478020865789331144716)) (node (lf 1144019871287591070) (lf 95668786282536) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6510338079) (lf 137998239793166) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 1062924287440945160) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 7969876223440722624526) (lf 2617434119)) (node (lf 31338833158153) (lf 7822194189957278826520) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531386380) (lf 9371954890327439704108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 86871016292486) (lf 13087473688) (lf 9076626829067826954262) (lf 86871016292486)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 15033172040) (lf 64327403610133) (lf 64327403610133)) (node (lf 15906709713) (lf 1130538760896692312) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171548823) (lf 864785690951942188) (lf 129756868477016) (lf 118208171548823)) (node (lf 516123) (lf 7084333437505344225310) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914994790460) (lf 738665114269679624) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 86441664369572064459407374) (lf 116561319460936) (lf 8707800059272789360708) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 112161460944936) (lf 1630403) (lf 1630403)) (node (lf 70925010280529) (lf 1130537656821645332) (lf 70925010280529) (lf 70925010280529)) (node (lf 3211559) (lf 675616918509633548) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8560036924712169029644) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1144037461594194016) (lf 9002983994349209714758) (lf 88255274378863047984037892)) (node (lf 6912794631) (lf 8265096200508301541416) (lf 6912794631) (lf 6912794631)) (node (lf 942147) (lf 11141341222) (lf 942147) (lf 942147))) (node (node (lf 92919001325703) (lf 3195245) (lf 90169885884436) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 112160387203096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898083468) (lf 9371810776238875213870) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257833) (lf 1130538758749208632) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 13087506460) (lf 108862657576996) (lf 14161191059)) (node (lf 31339638464533) (lf 105563585773596) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 9371864829330008408128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 7969624018563054534664) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846089) (lf 12080021539) (lf 747687706687225892) (lf 48932092846089)) (node (lf 4362575901) (lf 139648580960286) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 1130531059214909452) (lf 778315) (lf 778315)) (node (lf 3285391) (lf 882780302345797640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3391821) (lf 936825696897597452) (lf 872488965)) (node (lf 10846892702916925472774) (lf 6198817661073102192664) (lf 1044953869396541528) (lf 10846892702916925472774)) (node (lf 48933166964745) (lf 7527082324569524437036) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 15570526312) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3277175) (lf 7674674278363839266836) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 9371864807339775852568) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 117659824472116) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 936857584546742342) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 810734798842003486) (lf 108863999754296) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 7822338307344378200092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 9371909871923351961676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783987) (lf 7674512142180183867400) (lf 17114783987) (lf 17114783987))) (node (node (lf 972878684850667668) (lf 589891) (lf 8560181054193896308774) (lf 972878684850667668)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 1130511268139532302) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 8560262102494514708488) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 114358739402766) (lf 13221601413)) (node (lf 31338833174565) (lf 756688305114120216) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 972867689868099620) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707914) (lf 3473791) (lf 108861718052886) (lf 918828892453707914)) (node (lf 61026049777679) (lf 6420223628153316507676) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 8265096207105371308084) (lf 16309199059) (lf 16309199059)) (node (lf 13503584176538450182190) (lf 1130531063778312272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7822230220957683957892) (lf 11275624488) (lf 127556637229126) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 6420241643651337650206) (lf 12953526453) (lf 12953526453)) (node (lf 8191327264458147414166) (lf 747682759421771784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 107761266884616) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 103914386137229) (lf 954868679756505152) (lf 936849886153408568) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 7822203205952626606120) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1040479) (lf 16845537300) (lf 1040479) (lf 1040479)) (node (lf 3408159) (lf 6051171644292049518604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 7969885230639977381902) (lf 10134560903)) (node (lf 7046897705) (lf 95667712540696) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 7527082325669036064814) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 107212584845336) (lf 7674737329858134196246) (lf 783713206178758790)) (node (lf 4362461225) (lf 7822194192156302082076) (lf 4362461225) (lf 4362461225)) (node (lf 12544308436063486623764) (lf 123158993305676) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15973810384) (lf 1130534363923857512) (lf 15973810384) (lf 15973810384))) (node (node (lf 711652314142883974) (lf 954857684640227372) (lf 129757942218856) (lf 711652314142883974)) (node (lf 1548459) (lf 7895990176750040891422) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565912) (lf 1130534357481406472) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 14093889002893308837950) (lf 8560036922513145774088) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 999886538786652302) (lf 139651063988296) (lf 936856483223175236) (lf 999886538786652302)) (node (lf 46734412161093) (lf 139649252048936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585337444088922192) (lf 738675561106538518) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3457325) (lf 107761535320076) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 7674674273965792755724) (lf 1335429)) (node (lf 95119098552453) (lf 6198808653873847435288) (lf 9076843028238220197958) (lf 95119098552453)) (node (lf 117661100425350) (lf 9371954888128416448552) (lf 117661100425350) (lf 117661100425350)) (node (lf 1990885) (lf 13153894427) (lf 1990885) (lf 1990885))) (node (node (lf 92368171745412) (lf 3342701) (lf 114359142055956) (lf 92368171745412)) (node (lf 11611234443) (lf 139648178307096) (lf 11611234443) (lf 11611234443)) (node (lf 7449698375) (lf 1144009971320029230) (lf 7449698375) (lf 7449698375)) (node (lf 1908905) (lf 936856485035114564) (lf 1908905) (lf 1908905))) (node (node (lf 1220629) (lf 107212853280796) (lf 129753378816036) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587207) (lf 8265105220901695832128) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 6051171642093026263048) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573028832560971784) (lf 98960878886964) (lf 8560181053094384680996) (lf 10330573028832560971784)) (node (lf 499765) (lf 7896071241543333707806) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 1130538755796418572) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 8707754990291166740488) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 8707908114877520871436) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 86871619387416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 9371756731943835041836) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 16846274670) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167751181) (lf 3187075) (lf 7969885233938512265236) (lf 5167751181)) (node (lf 130304812884133) (lf 6198817663272125448220) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 7527136372163099492404) (lf 6510223433) (lf 6510223433)) (node (lf 130307900154029) (lf 1044943975603830854) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525703317) (lf 878307491057238046) (lf 135252279214136) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 9371900838335818137628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 9371954913417183887446) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 9002677715489687502856) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 13691805772) (lf 936839990548758566) (lf 1269787)) (node (lf 8523341871) (lf 7084324435803647606824) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 1130517865209397262) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 9076770936559321677832) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3293529) (lf 135249460641806) (lf 1105927)) (node (lf 2751782921) (lf 8264898033328603856920) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 1144008871808401452) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986815079) (lf 828753601303609382) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080497671) (lf 702645109250031640) (lf 134150485868566) (lf 2080497671)) (node (lf 131404458746023) (lf 756690504137375772) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 112163071557696) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 1130537660848177232) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 878307491728326696) (lf 135253218738246) (lf 47830836387863)) (node (lf 106115288604825) (lf 774706002158518302) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798001593970114710) (lf 882790748243132424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255501242552) (lf 127552476479496) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 990895282651873428) (lf 1008911876090257472) (lf 7969885260326791331908) (lf 990895282651873428)) (node (lf 12953567420) (lf 98967321215016) (lf 12953567420) (lf 12953567420)) (node (lf 17114603743) (lf 882790749048438804) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 8559928838321111941132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 7969930266636251168782) (lf 11208351879)) (node (lf 92919941079177) (lf 7822203197156533583896) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 105564793733166) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 91269868027942) (lf 16577781959) (lf 16577781959))) (node (node (lf 122889) (lf 963853888912908312) (lf 7969930271034297679894) (lf 122889)) (node (lf 368681) (lf 7084333436405832597532) (lf 368681) (lf 368681)) (node (lf 134704470319301) (lf 139652204838996) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 1130534364192292972) (lf 7986896979) (lf 7986896979))) (node (node (lf 963857191877664902) (lf 1144008871808172067) (lf 15570305128) (lf 963857191877664902)) (node (lf 1564843) (lf 7084360459103108497438) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 74775380844552) (lf 123709622509781) (lf 123709622509781)) (node (lf 1148555360443678910) (lf 7305739390291907379208) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 303139) (lf 963882483530252364) (lf 8707908145663846449220) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7896071247040891846696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 891797948437413910) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277107) (lf 127552744914956) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 8560172032700990390284) (lf 1335431)) (node (lf 99517413499013) (lf 85772107743256) (lf 8707836094666878156880) (lf 99517413499013)) (node (lf 44535120453701) (lf 7527055302971760164908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 13288824902) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3178869) (lf 134150351650836) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7896071238244798824472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375923727) (lf 7896161322331974303790) (lf 6375923727) (lf 6375923727)) (node (lf 15906726091) (lf 1044942876092203076) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 101166210285606) (lf 46731190542357)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 1144026463994478664) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 7674485120582419595272) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462601) (lf 963869282075697204) (lf 8707836070477622345764) (lf 101715094462601)) (node (lf 12953559221) (lf 963857187447832606) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1130485979371716622) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 891787501600555016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 82472901722126) (lf 4630683653)) (node (lf 127005338427527) (lf 7822131139562495524888) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 116559775957036) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 16510050422) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3416479) (lf 8707800032884510294036) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 86871887822876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448841) (lf 9371810779537410097204) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 1130534361642156102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 954849988058832926) (lf 118760409858116) (lf 99516339626117)) (node (lf 35737953542169) (lf 6346436652957855711262) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896633) (lf 7305586267904576503816) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302683) (lf 15033172035) (lf 1044926381605847078) (lf 1302683)) (node (lf 17114341567) (lf 7895981175048344272936) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 1130533258372415502) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 9076842994153359736840) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 7674593210272011567118) (lf 4764803079)) (node (lf 57727112241161) (lf 94568200896536) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154370575) (lf 878296495538143256) (lf 8560036930209727168534) (lf 3154370575)) (node (lf 1071961176664260774) (lf 8264898035527627112476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 139650862661696) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696983726) (lf 1130531064315183192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777031044749778950) (lf 810742495423397932) (lf 130855843250256) (lf 10256777031044749778950)) (node (lf 864792845361676440) (lf 8264916051025648255006) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 48934106603545) (lf 936833943771676680) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 9127854088) (lf 2056427) (lf 2056427))) (node (node (lf 10551816850382935736334) (lf 1144021520621748288) (lf 9076689904751377694788) (lf 10551816850382935736334)) (node (lf 581699) (lf 8264952085320225423400) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1130522263658627092) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 666609719254876172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 8707836058382994440206) (lf 13356032135)) (node (lf 128104447402121) (lf 98966247473176) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 117659421818926) (lf 130306960629957) (lf 130306960629957)) (node (lf 57731139051561) (lf 1130512370469748792) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5435924489) (lf 1144021517937393688) (lf 8560262110191096102934) (lf 5435924489)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 918839882200711232) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 138004682244206) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 864786790463569966) (lf 135256305746036) (lf 31337759301653)) (node (lf 1466523) (lf 7896017198347805163550) (lf 1466523) (lf 1466523)) (node (lf 123709622509721) (lf 1130484879725854732) (lf 123709622509721) (lf 123709622509721)) (node (lf 8658083937) (lf 7305793433487435923464) (lf 8658083937) (lf 8658083937))) (node (node (lf 1351843) (lf 963886874261880899) (lf 8560226107782356140102) (lf 1351843)) (node (lf 954875284410613892) (lf 954855485617012776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709958062288) (lf 1130531059885998102) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211577) (lf 6125057699778824273932) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p38914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7431c84e307e915561f3933c8aa7154c2cf8554a59301fc96453b78af64ed62668550a76713941fa53b18c9613f499f525f87ca497a445c80711161a0a9d7c6630a5610429d6d37d00be22249d5c08d0f4b21943d253a9834201bc04c441b8cee01cc20d53a780864db2997c1f7265d4e960fc939ea7470054008816ea74300440b8539f8cb6019c11a441587ce10529cec1f9021205fc11a815d27371fa43dbc89b0f6d4e66143809aa72f01e420c53958e6a05ca19cc21b028a0cd619c836d06694e4e2d985d50bf14aa603f92a8a723059c2ee8550a71f04dc2dd850ca71b14ec20a538b87220e6c61553898f0a1e0460b417782ee42440c5913282ef06240c7909882e705dc00e8172a2174e24885911504ce44d2885c26b04e6442a9c4cf571e9a09a47a4472b916e22a43955387a302447418a90a2a70b07fc0268222a7070d0419e8a8aa703042c0a3537f804602f493047ef913a1fba9bec6590d0d4dee327822aa6f313e42d85377814203229bac10b02e10ab641788bf1075083e0fb8039055a083a9b9c10b02994dc60a18332a6df0284074536d814203329b5d27f07121c041845275837e49d42d85365825e4d92124c2010cf209229b4c3bb25754d9e1ac809c8c030ddc1eb45ff8c0216542ff53658b7648fa0ecc1bd03b14d8e1ac83d0a6c30284065535f838606f4065535d899e1c12450c8b911414d6e05080e6a6b3080c14b802aa49349241ab8146a6af0eec1e85355803e189a9a9c3df00d610429a8c7df1147226c451534f840219d4313534d822614d426c47db8fb622b645c87a28fe722b43f9534b8d0a4d26119934781da22023f8c8b70fe1207640e88b70f414d1600e802301cd4d0e27593419182211645a8844a67f0f9499ec049080522f6313875d0dfe16c23cbc8bd0f2e21a42f643f387ba0fca99dc7d9267322dc40e5337a66e449c1269114a66f099412c9108a66b07dc107533380de025237dc75d0df54cc61ee862f086a0fca37dc6fb0b614cbe1878631007a0842996c62f08721a1a995c3470fca22dc3fe5329a6520404079904ea6533f3407d8ff2a64f042c0a45325889a1192991c1670bba07d2069c5df078a1dea067c0cf0026034a990c1bb076a037c0f2531f87361abc3b2531d90de21c440641f1837e07c21edc5d70eb60efc3bd41cb8f321f420a8c1b90bda139c0e5414b829600540a843d983fe011c3268327050208a204ec3db06d60f6204dc09d0022026a98dc05307fd4c6626a8029003a15442a7867708314c5e3508452883b01f420e53158eb61cbc3bc859f0e094c4e2f793118ee24c3e4648866a61b21ac3dfc8b50f7d10761f3854b0cee1072985c3c30ef94c2632083fca60f080413e8246a60b18c410752e987ce4ba2281c4f70a0616c2981c6550d114c062dc848aa5ff1c743aa52fd80a6053242ad2ed0ffd1e3e3c788550ae14bee08581748efb1d6c3be48019136200220bc3e7082d4be61f281ff00aa00aa97bc4cd0b614b869708570a5eb4bcc34348a5852a0aea3d8c00700021ec244cc8b711311e4e3c988a49b83370c6e085b0a5e74bb444152f18c9e015420052ef90ca20623d8c1250f6215c2976c8b90fb5105e29e8416a5d719b496c52e98a7a106a973c4e5154d4b960868388a5c7042c3f1c051065a05323cac7950fc502a60e180a8a5c3221c96fc89b10a94b7605380e6a5b70f9c20b52d987ce106296bc67325ab19ec16f52c987ce4b22969c31f0c9a1bf439052d1842e00aa3cfc7d70bde1e7c43952bf86de0b8a3e6d2bf0f994b3e36182e2a59b129492dc79b0fa520f692d883ca5971d6c12486750cf21df2964c67b08314b1e33c8246a58b080412452c3821605ba3e4c5b70f914b061d481d6907320e495fc8cb10cd4af60a0812f00554aee14a82e283af16ec0eb52b98b72142a95bc3e708394ad61f3867b08394a8e0de92a2a567080433d8248a5630e8c1eb52af899a1442950c1bd25414ab64658838a52f049440b87b391361eca448c8ad11211ec694b87b0a55722e440a52a98cf6091a424c8cb10914a9e3e188688f371e6c41e52a5a4a621a23ccc79910994a8e2de92a18746076294fc81910ca1f8294ec3a124f94a6e2b89299902a4a5e45c8852a48716f4921529582ce06ca3bbc75b0eed4a4e40a88b911054a460df81c301cd4a3e3fd88b511814a3614a82dea5171e74462528981561a9c93e5287828a0fec2895285919222ea941c3a107a1491e1a69246a503030c0ec527f840608141c4527d852a0b0293dc06d012e004c073527990161f0e45f87c2a4ef08541d282ba83e7038c0f95275822607c23fcc8bf0ff149ce1f483eb0b6149c62658530a4df045c383850ca4db0f9c339807d083149ae14a83a5071149a60dc81caa4cf494c4055265874e498e09a923ea4c307640ea83a70299497e3258402a4bb1f64076c8b70fc903ae075801b01d9203e3cf880e90eb173c3b8478b8f1621d4308525b913a233a92cc10b0055495e0df81f2a4ab13342865253917e22f2928c809249f232c3e6524d91a21f5643887d49193232c464524b81560b02924c34b248f0e7c1e85245874a0af2921c1bd018e1f261d481d88f3b1e743e452418b8617ba0ebc1bd026e075a91fc1bd03ad48f60dc838f039548ee0dd85c70762078a91cc44f090948de35283830b61) (ReplayFast.packedGroup 6 0x190420054658b4217f2a31c65b0cce465aa30c0ed045d517e1d1923ea8bb0ef40f6545b860604528c8c27f00e2025a8c5c587080546168c5919104b24612345c5bd03a91a262d085f88c071a2c3018688a8b317640f754578a0e497aa2ac07325b5514e0399260a8a3177c0fa544f88a202a2a22d293278150d69e0862f007e220c95583f4a85f018c164865b04654f063178684a77719cc95b53b391021a0a9d7d3c127994cc622e93308df31d6437c8756a75b18b4345534b8c8e100234ac6950e821d1c3828626a693176492b53258b6e0752982c59f0a19462e13782552315091633a8244a59718bc9be52878c561a0a940c7b3001d498633692b68df749cc37d523788624eb2465c1bd24c122fe32d934a917318aca1a48b78cb64d2245ac65b277522be32d942e913b0804965489b8ebe48da43fc3e5288921f603d92fa90f710b4a0c487987be4eba0fbc1f7260921c6259932490df16e494341df8376077a0f2c1bb03c921962de9280841b07dc106421383ee084a108c1f7042107360dc81cc838f06e40e341c9837207221f8c3dd07e10fde1ee83f683cf06ec0f341e38376078a0f0c1bb03c108de0fc8236845f07e4117441187be1042119c1f9046508c60fc823083e70f040f9481188724eca3ebc8110fad1f2e40887ca8f5f20443d747f790e21fda41ac87110dd201e43888348f4f201c3d3479190ca1e4242bc86510ad208e43288228f7321943dc4833913a20ca415c89d10551eb644e87ac8ff722d43fd47f5917e1fd21b4c8bf06d120be45f882e900b232c402478d91361e32431c89b115d0c0645c83008f1322dc3c4461190fe1842430c87d0c21217e43d861090bb21e4308459390c6164a42dc85d0b25216642f8592900b21642c947f790c2164a3fac85b0b250da6402836886031fd4180478d8fee0c02007c78d001d1e263c4800e8f231e4400753fb837a4feaa26c67308294e4e2bb9392a73306a49cc53cd80d64f329f4c42f27d14e5e1f39396a6f707fc9bd535d8eba4d72107c637041d4d361f5934ca64706fc991531787d24c5aa25c5d126414cbe134932ea6370f9498d528387764a0a20bc07d082d4c261f29308a5d301f497447c9837a1f2208ac1c102291c163ae8704853f080c14f47758eb61dd23bcc75b0ef11dee3ad877a848b080412242438402090a229c3e908a5074e0de81d283ab06f40ea41db837a076a115c1ff045508a60ff8228844b07fc112422783fe089a120c20104810ffe1f283fe880b0f9420246a58ebe1a92184c205061113661f584d8844707fc11141ef837e07ba0fac1bf03e907b60df81eca8930e743b1440187ca10021fec3e507f9511e03d92c6a60f01ec98340d38eb6034a959c07f25654bc61f292f0a88b11e42005443899a1532a0ac16100554f9621c93e4a73f1be439c42c58c5e20649d942bf857e0dbc1625299a67a4a642ba539b80ce07e4a0a939b273d4ece01f93b2a69709649a5544180e650fe33992d888370f9c29d841aa7df191c9f7543d822205d2123c2010cea091aa1dc30b029950e643485eaa86f01c413d92c68fdb201c3f6543584de1a12a13c25d284d50ce2cb854ca69309640fc930305964d229ddc2590d11213637a852b10994d2e0fc82cb269520669dd8818a86305d401180e8a617176c98553e5807e4cb494993b2a627171498953c584ba4f12426c15d0e5a1eee9f287ba8a63164c4268530a85f09749e89347a68e1a1aa16c01301d150ae100867904854dfe2de937ea58f0804963538d8cee4e32a14c869108722fc42153b387ba18bc9d9542387be508a37dc6fb0b62044c26c537980fe4ad2282c50526f10fd61ee83f4846b07e411a542783f2196c11a542580f60922a11c51f08214ee60fc93b8a843164c426c84d116a2172a0fc0a30b61507603c92b6a83718bc32a8684a83318b49be5417a5264df2456c8ad01195056084818102b950260d29408a7db151c9f653f580fa4fd227ac4f50b614e76033939ca82716e428648778cda10661f380730831002e32e86990e5a22ac45988b9100e21dc3dd861100160572447c8b9111d504631c84e90e25503e155863508c24fe2a06c02301dd502e0d39409808a0262a03c641279d229e3f68713100e229aa02c5d70bf94f3e27f93ce9007232c4018368a8070efc1eb5401900e1eea9ffc1a7008a0252954c20125514ff639693e50fd9144e0cc80988a1f143c2cb851288070f9420153fb8b7607523f8c5a70b4215323f2c7f10fc94fbe1f293eea7c3208c9f0872c902b205427288b910a615d29fcc6990d614fde084815ca7eb19b497453f3858e03a29e0d3c110454fc61f3863f27df013c24184008903120423985b0a7db15042d853eb8e5e189a9f4c05f27954f9e3b58728a7cb201c45953e3917221dc30853e190ca22c29efc201048d1e4e3c98818a7bb227c454c8b711511b3e3b586cea7b70f7401a83f4a7b3066c97d53cf87ca4f3a9ebc7c30f9d4f5614e8388915b22b440a53d3806a4cf29e8c1f90cca08d29e7c05308054f360fc866704694c1e3379306a7970f7c331851d08214f264408684a78f0f142ef81f09117222c3f653c586264cac9d253c389fe05229e0c8650fd54efe41193bba7761a029dec5a1090914e633887390c421b7a29ac5390a6a16c29ddc86511114ee61658232a67b)) (q (ReplayFast.packedGroup 6 0x12cc05c81cd2aa25722b1fc6470c8a1422b1ec75f0d4216c2b1dc16b02da00aab1cc5c503721fd2b1bc3e507d21212b1ac5c10b8a3462b19c5dd02ce07bab18c4a52c5f1e6c427562d8bba059c0f8562bac2e4a9c2f656298976170cb13d6172c4b4a9c2f7562381b6586a3d7c7af10e5588632594570806587e06181daac3b169c2d08550ac370794b0cc7cd0bd957e62bd95f8ac2f0e6405981ccac2b17142e38b98a3cb47947d1842523fd584e20f84371eed584621b84351f81583e8f78f8f088647e234fc69f08a558362ea857d0bf1582e265855f09dd551eaa395d0ac1304d419a518d9eca469412f918cac0f193411556058e6a1a5c3ab44578b22115c276560387860b9639a85db0ef10b86172837705c1580609b93faabc30e9caf055ff8c961d3aafed583263d57ee2658804abef1b64afb55f9826e142aafbc3c30ef557d62db9264abe717542bf85f8abe30efc92355ef87760b7aaf6c0ab03a557ae09384d5022957a61dd95e786b65472af2c07704815706ae088c0abc70ee42e98770abc304d40e9558f822e563aaefc3bb248d55861cc95610e221f2c46395d0abbb043c37f84d8abb701ec96152cf81aa4b3aaecc34f07a9575e03d8240abab192411255d3898a16d4a0255558b665552ae8c6af0ecd573e2eb85faab9b19343aa55cb8d2e0a42ae4c44d08cd571e2c485faab8b1b0c3b855c38b1a13baae0c84509dd56fe35d95bd8d6a189aaddc707289156e61d9876eab6f0e5c3888762ab6b168424555b38c8e100aad8c50d2b5f169c24555ad827a1432ad5c5b70f9248fc02580bb024e00aa18cc39706321d8aad4c64b0801569e33a8242ab4b16dc91f55a38db20f0c16f807705c556862688114908f1f2c423559f86b60f42acec2bb2b3719241145599873a1a9c3b25597826a0ccaacac2150661564e1d09568ab2313342a7558f8e0e0ccaac6c5d50afe17eaac5c44d09511a26344848aab13045c199558780ee00aaac2c35b0139560e46288350bd15606140954eaaff496c254557d87721dbc467d24d03c920fe33b841483cf037c2e886cd095220ec41f879b0fea1f5c46781e70a4e1dcaabdc5cf089a55daabcc6cd0ee14a3e08e926886334a3c18c55778ee220f4254557586fa0af2ab9c5d72ab955c60a1923eaadf0d3c04e556d908a13aaab5c5d50afa17eaab4c3bb07ad559e1dd82e2aacb16dca2f55558baa5552ab1d55108c955861c980b92abf048c0e3555d8b065562aadc5852ab316cc2fd5557aaa2071aaaac5770bf5554eaa28190aaa320cc3e3554f808e0262aa6c6770831201e40388c4aa971934112554988a616c2aa3c8c31066119aaa2c7c30f79550e286850900a64d2aaa0c051044554fe3cd84a4aa7b16dc950553b8b6e0762a9cc07d25b554de3d687d2903b01742178667011a207420854d78c7a535aa9ac18d09ca00fc94d83f4aa67190ca98c047044d54be13094d6aa5b538c1888854a933042c0ce804b2931496603a9258aa57199c119410d821a0c22998c07726611f8e28087e2a81b01d4a068178aa530f3404e8bf0aa4f01e4a1f48ad915a4cf28c5c64300aa462aa37c4e928dd549601a9236aa471e6c42c55218c9e21fa122c0770489547e32d8686aa3b0e8c1e8551b81da08d2a8cc04d044d54063279500a9df0144a77543b8c7a50eaa8bc5dd24ad54560088226aa2701ec9ef551180a219341968228aa1f212c296550d809e0ffaa85c63129ad101632780550809542640583ceaa0f1a8c14f5505806a0232a81c10b064a0532a80c055080514de29b85330b611ece3d98210a9f318bca7c54ff89fe4c6aa7ec63d07e64cd422a82a126d953ee320887ea8af014ca2b487f809e21faa7cc3f507e653de26594f588ce53ce4198858a9e309e4a5853b98cc24ee2a77c2830c8653b61928228a9d701fc97554e38622538aa74c07d25d5539e31e83f2a9cb19b49cb54e38c760842a70c44f0d49215642a83468f671ecc09254df80e20262a6ec4290d09536e0d09332a9b301b405093f2a9af00e41539334a9ab00fc1878210a9a7011c14293a8a9a3019c11a54cf8a7a5152a66c4ef2997211442d54c98c9a08a2a5dc041084652ec10854c78b2a1542a62c61325b1530e1d2927ca983058c08a54bf80e252c2a5ec643044d52ee976888326f952e6020863d296a0c3ca5bc81b0f2a0842a5ac4e507e952ce97a81f6a96319bc9ef54af8c9e08a2a56c377058152ae3278226a953508c28f878f8f1e2082a53c06f033e024aa52c0470445528e99794a18c624bd2a4fc073012d527697688830d051ece3d987dea937012404b54998a020532a4bc135074e16f491f5495808218c4342888325564bb41f9933508aa0a849d354938c621a1aa1dc04107ea084426d943a891f196c12f8232891312242cc848ea9234fcca47c02302e94fce333806b01da4fcc11954458d7a1baa998c2d90cea4b12122c2d9048913eea22933089eb13ec27a547b8c5e51eaa11c069284552362f6948b8fea21a2a44c29d0c4d521e290872ca90b0ef41eb54838e3a1422a40c509029951fe31593bea8fb1f0c91e547b90324cc2a13c067284d51e640287c0902b20544085477878a51d62ef9256a8e704c408a54718c5a1a1a998c03b266151be31c83f4a8db33940ab8b84a8d7293c6008157168d51a61648232a8cf) (q (ReplayFast.packedGroup 6 0x4a7c719859d002201e470185ae8b3b040c2ce85a59aa64a442d7459d8b4a18bc2ce4d799c0638ca2ced29101ee36942ce8d2580ba22fa2d2c05907ce4a7c03f96a5009603dc2d292911b3116966ce83e72d4a013433d807f0c5e349407b859d0b4a19544418889286a4bb43d284e51af2023494892e89b3b01fca1f45af81ee36d22d2d41b0b3b16bc2d2859d0b565a026bcd6530242084240dc62f2a3d06de7258dd70c92351c15c822b064a0a3a02cd29f1c6606dc02c802d006a00cc40d84831c31206e0de81c301a20ae49f78e4a80b3349471981bd0386016408180cb1c0603246ce82a10572206c6bc91109b3b11546b18d6c80b338cc6928011009636746d4845500b24aac6b181031ad93676026804b00223494150805925da07dc706405980b207040df87a3103e023407b817b1c3e19642088515252205c46cc817d1b3901660e181bf00be017402c8e5d2cb236c26d4c1bd019d35e63ca81f6836f4a7c71985af0b4a16742d580f7020635e40db8dc11da6380c24ec011252106de32c8d251c6606f40db8d6d26be033c016804f009a0a847258631296506de32c805f015634940db80352836220c44092ab2672104424e849729f135e66928e33037a3af4757847d1c065aac067802d009a3a4c1508e4d28364bcc0fb4d73857244426b6c47d09063a5a6b1c62f07e5354e3718e329a9b11dc9784d259c66092c6928d4d1cce354c6a38e9f00fe092c6928d4d1aa6351c74f8e6700ee09c46dd8eb70942124c77686e31d99354e13882631ca135366dc8d489a4b1b846dc8d491a9a34941368e869a4b36e41258d251a8e35246a68e9f1aa601fc6b680770942358a6b6c26d1cf9358e1368da89a9b1d0c692824b1a8e3a7c6dc8d491a9a09b412b8e8d1ce659f43378d6c9a9b35341bc85a50cd21df4692824b0c7e351c74f8011045236e46a4866f1aa60c9ca7786691cda19b42ce85ab0e9a1434ad98e772cea1dac6744d4d9a4a092c6a38e9f002252f431f8229004207fc1bf85ab1ac60c9c6a64d6d87060de403b82e30485358e125863f1a4a351c74f8011045200846dc8d4903fe0e0c1bc837f0b56354c03b824305c61a7431387170e09354e12b8e569a9b1c14ade4d47809a383a692cdb91c8e34946a682611aa64c1c6dc82611aa635e46a385a506f216742d5874d0e8615446b18d730ef2148437386e11abe17dc6b685e70ed634da692cdb91c8e16942d582631c924c1c6f7874d0e8615447278e530a42393c72a85a50b3a1b9c88885f70882179c6924e2b80a64f0a3c9c7932821383e32482b9044d37deb4a969709423b4a6dccdf71c1e01c46dc824b1d3e593cb434df79b7209547094db9849616942d596af02f606940d4819f1bee36e410092c72d0a1544a5892b51d3637ac70f8e2b1b9a386471f80692cf1380e23e935e9b735abc0cf81a90b4a16ac6dc8e032cfe514a701cdf71b720f9cb41964a9b7337dc94896af2d26067c2d285ab0352153c1c183790e861b846dc4df7ad5e067c0d4806d00e201ccb4985a50b56153c1c183792cfa1d0c6dcc2e71bee59ec6dc8db11d863af475982cf0a4231fa6dcc3790b4a1df471a84a11b72147c63f86cd19f537de6ce8e031bed593e15c964e9c07128470156b18022010c74f56af8496026a3d9c63b062a1ecab56c74d06655aae027847926bd5aa61c18371037a070c06580cf009a0af2b53c043012d5a960e081c3040201fc01556838382070cb4156a3864a1432b50c57f08295a7e2e981e4ad3b18ac12f8684ad370e743b24e7784ae39da736c2571cd95a6692883cead2f12542498ebcad2b16bc2d2859d0b5636d46e084911b615a4e71782591c1d4f0e0e081bd2785399e12b82711ccd395e1368e56acfb007c01086692cf94a0612a8bc6824b4a0409256918e6a1532b47c1850a3e207294fce9f1b0603cc07e8da100da352274fcd8301e63a7a76ec0410c7a4a7ca6b4e9fa522368274dce9b1dba108c21c8eb29d373a4c74f842d1d353b7676e8eb6ad1b0f344e456638c8e0124b314edd88423b72965c42325954a7e94f83f2a9435284a85568b8c32188c360564f808e593a712ce251c3e124471a5689823e3732b43ce0d04c2384ab42c1c103860f94024802aad0707fc023802aad034a446e0567f8e861542b3ec63f06fe16ac34e86270e921d0c382567b9cda39742508da4acf313943c756779c32109470f4e4984c609b47245675acea10bc2128e9aaceb3a4c21d8eb29ab750fc6ab843d086259d26abcd5b0846355a96ad2d5087a110c74b52d59abe10d46ab40ef87060de40e181bf01de4b549cb52e980b2016c6dc92e91b3959d6a1f8e92ace701ac45f550b84ca542ab38c053270159be02f8410acdb1a749a7566b838206fc29e8170acd3195c3435667843e0aeab32c6472cc711dc20044fb886a13eab30c25b031e0232b2fc76b1a3d597630d86c0acb702d4629565985b203bab2bc89525de0fcab2ac67b272d594e0e081bf02f605f40b78deeaca3171cb0d53f780b605f49fb564f8382070c11381ff0c3200aab26c3b1079d391e723824d04c6353a723ce4704ae3532b25d64b04ca0964723564b9ca2093473356498c0e1a0ab23c26529654f2e0ab81e08f1f14743c793ca844b0c9c112564581720732b21c35d0d2e06c40288290ac831acc35c8626aaa3) (ReplayFast.packedGroup 6 0x3202b81c06d012d5aee06396baa8eb0f1406a9474ae031c1ca3755a182c25682b7fc4b908121292b7ec697042a0a2ab7dc1b5035e01bc04b56f98e0e5bde2bd84cd271d5bd69298764ade70704181926aadd70e74b759268ada3038cb6856f1a63e5bbe4039652ac3f04fcb0f56ed851601c4148564581b20ed4b2256eba5165122b74cb191c3e33bab73c21f26c15b9637a8792adc7495c050967eadc30e9435d822105855ae6b5c87cead7b0294b3f5693825a04fc01556818b2a076a604c6d9052a5a4cad1935b298649dc35386bd18125a0456f87c7016a5af2b6fd2d50a1d4dc61d39370aca71abcb2956dd9c321ccc36c812507860a54b4996b12b464d6c93b56dbac7607c244ec89d00ee51d2b6cd24f28955b5e055942eadab0df41b7838329115b4e1be836f06615b46070802aad9f07c493a8174ad9b2a5467c815717195b2e18287048f271e4c9c656c9806206241399236ad8f0cc41998051044d4c56182871726294c2e39a930aad8b0c0c01556c3a2ee09a488e56c18e361d42b5fc3a524d649fc1828626ad7b20ccae456bb8b7a076ab5cc7c32c2d5ade11c80e305c15ad6096802aad670bec17c8bc0ad630b7cb4b82e2a08f4124823825320a5522693f948907115abe1d88b8cad570bcc17c8c24ad4b0ebc640569d80ee4b1ab4bc07727bd5a560ec923f00964db2b49c3c325755a1e1828388ad0b03640f25597ab2e0cdab41c2990c4d59d61d29674ad03302470f8adeacff07c492b807501d150c62ef83c51ca607c492b873500ea50c2b3ec2fb05e62f4ab3dc6ff0c4d09060388240acf3036c2e881e4aceb0af4b35c31b071159a62ef83c50ef959860a181daacb31b743134ebd8b763af2b29c0b72b9312d4ae4564f85325382b25c80f079d59162e681e4ac630ea406382c0ac471b6ca7056218db21ba2afcc2990d49576e3eb8e50a68f0e9c9a355d18b9a078aadec13d0a1d56b63538a13141e0bcc17c802d194e319c35a86bb2b1d56ae10e8290ab2f0df416155958e124f8aac7d46f06ea39caac3c6130e7155f6a9586e8aaeb19c439c5571874e48faaa8c3a5044254ce14a82bcaa571b4c36b86269b83108c6e04db5888a36d20dbc43b036d53e632d969ca9cf170cb1154dd87325542a6ac05d2cc152ee31e94baa96f1964a6e4815887220529bfc01326fd3a363258e8ca96b18b4b344d738c7635caa59c4cd2bf14f2e25995c89af317349e54d579af2355aa58c5d32af952ae1d39596a51f0e54947546f874a5652a34c03f2969514603194688f1b07f43c6430183fa0c029e2c17f278950ee1cc96449d67174c759542f873a0732a08c0732d4d4fae02094e6a7a701aca9553c380fa59aa112c64d04494eae21d93d2a71b00fca37537b8336576a9aac39b2ba14d1e2dd9570a5f30964a1752f387ce4e3243cc06910f14ba61de934890cb06f443241f3837e07ca973c3a303ad11fe324847ea5ab0154a5552b5850a54ca830c05526f53bb61dc924f11923bb278bc3bd2c593bb62e98eb303c61c8c0a985509da70f0c36e823b25193b362ec85850bf53b0e97893ef05753af691f81d901424af275bc14103b53ace1dc876e9d5f0e743e1925324d2563ca244e9b823e3a5e1ce92689d2716d426285f69d1b0ff42de96209d0f1e0c2e285ec9cfb0ea4ad54e7784720a2c14486e100da0b82739ce4b0c4e1d74182926a9c9708ec36b928c8dfb04d41a88335065e1bf418186270dae392a736c5c10bd9049636c80d2813f027c01b81249cc317340ab81e29cbb158c2f84e578bda3956987876e9ca7177c1e287789ca311342c94e4f8e3a56b2726c37d06da085415e4e4b85be0b8c05095869c930e941a982152aea565271ac51d208538be1df8cd49c4b1cd43a94e1f816a073270cc3c30db21dda707c5d10ef21dd41d686c32afe0792701c73327d537de1e285df01a61de436a93ea9bdf08541484dd7878a514223fc04d057208aa238c47108fe16c26e0c0350c5e48dc32c862f26fa00d4441888125564ce41fa855f2cdd36ee2e484cb2c6214ba6dcc0330c6248da247c05d091d36d6317881927a536c695592ed287536b6020863d07e936a6037810b033205d26d2cda504e2095c8304da59e3209647914d999e32093478b40598382070c02c4d79886210f47494d73862a08426b6c01125b1356e9a3823281a318bc21c88be805b00b46a4929f1c665ac4068459d8c7a01042ce45af812a025c0d4828a8b3b51bc18a94b686f3010431e933481a306f40e180c90d7a032a016ce33005a1b9c0688e1f06f24a442d7437980f216ba068c0d11c664a7c701859d253e101c1bc8df7037e354e03b935a86f30e0c1bc81bf05be03ac20380f72d2916be08185ae9a4b00849aa45a581de06249d587e081a338cc01680d10b3a1b9c712459d805a1b8471941b783164b9a077c63d29a9034600892eb005b020c719929f005a4fbc7178431087a4b547498d790022356c0778da480b307fc026802a805b38bc94f80831c6606f40e1805907ce040c2ce802d006a00cc01896a51ada06dc0688d991ae51676081929f0b3a354c2d2929f00b2040c2ce8d5307ce3494b52804f1b51349694f81030b3a354c71981c1038636a497c8d9922223b4c73086311a4936a69488da581ee36b26ccc64710fd354e7198d6d00224d7a2cec10300b2)))) (q (q (ReplayFast.packedGroup 6 0xa2ac0fc2190e4160761de959eb037113425a84a8b033085c06282beb02f03a40fa581587424d8ac09c579276960461de980f87420f5ac06c3b319f9602e0918fdaac0f0a2cb03828eb013036c6bc58078cda189ac02c7072f25600e36186e8b0031b0c35386e88327064c3e257ef873a5fbaa83c4d1099e0c2216ac2d52a0d581e0239606afff0ee4b3c57fd852a49f4bfdc2bd2ff30134bfbc64304514d7638a935cafeb0a54bf188cd0f9e4b3abf9c7230ead5fc63838752afdf1f0c929926906265122bf6c3f90ca15fae3379696afd30c54a2457e78e321d62bf2c395024649a2bf1c39d0f86494cbf152cf87724b3abf1d42f25121d92bf0c16106115f7e39195b8afbb0154a5747fb8f8a1fec18b57db80da03a2becccb1067a3372bebc015003a024abeac7190c4d5d661ce9759285d5f4e16082bd29930134a6457d191363492be7c3eb07ca1422bcbc5a124ad5966bcb88088db71b6cb2c573faf925cfc06657cd80220522816d077205a03c47d057cb866601441984d5385c6354c16f57c98036004406657c7804e006406457c58ba60ee40f1569f87725a7abe1c3fb028a4ae2bbec5b9091a169c288558981c601bc0f648078e3a562237ec6fd069e5df2235c46b100e4c7abbed77d0dfb1bf462182f919b95cd6b9a8cdcaefb5df41cf9356af83167c0fa57bf9ae21d846b557bd853602f4a274c678f02319abddc7bf0fa15ee63c096f0addf3434b779354ae375c6c3b842038406080416f5519874e59840a19518919f578c1dc85d3119d5ede19797a3044d5ed6036935aaf6708ec17053d58ebe4f52bd8d78f00f60b72b43c75d2d0d5ebe025804d06695e3e171824705b95df637e977d2f1d4bde2dc92f6af5b3d5c7a582531e915eae1e296e2af5300440745507814a541abbed77d06965aaab74c0d52dd1587e2de83a72c3d5e9e26a85b0af4b1f440c9c7bf03255ad69a383a7037a16f4a4b886526fe5ad4ab857a18e3a16ecbd05519af46546419757a3865e193419957998cb61a0ab55d6ab2f323232bd0c1432f255e7e19886492d8d5e764688772a95752ac1ba9246af370a2c148807125895e6617982ed189d5e5e4648eb2ae4704e4b91578faf1e1bf4b55579580ea05babc9c57924a95e460368092af1f027466e578d8d2e52f2bc5c45b27d55e261de92568f3b1e7446857878d2e1bc2bc2c5810ead5d663e59758af070efc1ea57818b52166c285577f8f820edc9279684aaa7554c7a6911f04be44d2bbed77d05da0bc45e0577d97a60bdc612577b82a6064ab76c0bb2dda00aa93cd279079d5516aa28196aaef173cabb577991222212bbbc38f2eeb047c934575780da01c416e567dacfa2fe41788c8c86370e9418d9756aee70e9410f970cae870e9410f9742aee300640148148aedf17740b681f4aedb02d40e4576b8b4202ec0545769873a387a37ec6fd2ade3372bb3c68d0ead5d9626987310e2e5b2ab04c3b90ba65824af157639f8209947b357618b02154abafc4231f215d767b982591f815c3e1ce970eaeb70fbc8fa5759918e1d9ababc2b307115d560f8807524ad5d4e049974f008a074aba8c59f03e14dbe9b781ecae9f010c049574d9aaa09bc6b4574b80de05baba4c04301295426a848f72ae8f01b49b75553aaa6097412d8f56aaa7449c1398f4aa3570e74aa99268863b0c741c4518fa3563dcc133918eae8b01bc0ba574380860aeaba0d5a728561ddab9fc01502e95cf61de83d0ae7701c49ef573985220a2c0388248ae0b011419a558f8ad6065a935c3c124d5554635d95508dfb5c1414a86fd037a0e94b9b8215057a1aec35a83532dfa080411d89c12b1d5cde17d8becae1b030415d52718abe49c2b74c15303e959862dd9660ad67117c3b255099ece094c7e046fdae0a0a541d286fd07225c341d987812dd20af410a96b32e6a5422b86d70d2e095ba61c896e8ab6316e4ad85735952a0d0c5f65351a6a21c4a44ec5df078a2272b99c30302160cbab98c3910ec55cbe04d8f5eae5b1c7409e8334ab1f56fc38b958eae57085415f57298e36087419a57278d7a0afa6fbc0d30da237dab92d3d71c3d5c8e10d8334ae430ddc161571f871e387a37ec3550df955e62e79578ad670e4417d96b32e1e2b7ab8ec06d00ea06b2b8dd64b11a51bf637e95acae331a5c377571790125c569279678ae2711342048dbaadbb0ec4b3c5609a49a078aad6c2f9188534d6a808d298b2e169c2464a138eca1a9c507c6970dd11bf637e87812e0a0a541d28a0f026a284c694821524ee0af473b832f01760304102c2052d8934a63c082fb2e25284eb6e8a1298130a54b044a0fae0a1bf43c08295074a0e4417d83cd2e26085450782bd18121af476195ad1a5234c469a912cae275b7460b4d3587de1c7469a4a0f852a0e9410a82bd0d4e00b435d86b5078204945078a131ce558261e186d91c325ac433c928c8dfb5c1417d9713026a0a541d28bed042a49dcb0482bd065e030432286b5040a0dd44e086fca4c70e941e095e124c602ec06085950b3607ccb79802aa59f578c967969eae270a541d2839117da085415e96e98d4e1af43b288c50f3a5ba2b88d28b285d5c3e92987c3285e1d9405586a7298556d62ca95b4ae1b5b7467e570b8ebe0a641c456858ba65a12b84c6c30dd55c1e3c08cfca82b0594a0a570585e6) (q (ReplayFast.packedGroup 6 0xf0c3bb59278cda1052c92c0df2afd5706adb87112b81648e1ca9268ae4722ac39654ab869a52aab7ec3532df936e61358db8a6ff06f49bf435186a25c8ab9ec3a32e79568609595a0ac470a74b115579876e55e2766c5b31d9935ce01e8d72b0670c1cc195921870600b435383710581647e0199110a92301d4a4854fd808253f20f3c3b903cd1a563478694909b01ac42656438122590ac8ec3a72d26081419b4a9d953a34042b48a98953b15b42b38a9ca4f30e3c93c582d838260b2988c5c5262217b2c8dcbf10ac22fdac8cc3b3075e320ac8bd9170ada15a45ff591794a6159c527591587361d8ac89c79d24795bd61c896f4b223160495b572d86aa5cb293cd2790399530609494c0b21f17142e385c117594a2e945931eb21b0ec4730590b8f8650bc05583a505820df4757524b9d5e50bc1be924ab2135da457959078036004406459058cf6189ac81c5c70f821f0c92788693203079407d85eeb17362e478a80fd1f9963fe535856d18ad63ee0278400b1ef63dc79080fd1fa96316c628f150206413ac50d8a131f6040c79058fd8e3663f2acbd59707fd63f61108650b1f7628483b58e5a3e23e0cc728faea37346e47d782591ed963e603e81eeb1ef03cc07b8f0eb1eb169c2cc850cb147628c46858f385da3142c78c2f305f2309a198c37506d60cc2c77c0b72a8d63b60878148adcf0e9415e96e7058163ae1d99312af5f5ebc9b05661874e5982181c4d106055d36ba6826d04e23a12c74d693247d639e3cf969eb14b0e3c0e651f1b14a47c4212920ab1cb108c7c958a5886210f48eb5895b12a0becc5258e3af5e4db2a60c4d5298163861798c1eb1bf637c57482f315c5637e17c98dd85da2bdac6dd2f107fa4c6c3258334a3a34744136826f1f5d47467bd827123a146e612b8271237163663208402b1af2c9c05a8d0eb1ab635454e85631a2163562b4855b153d634e9528762ab2f0154acb4f099e1204047bc58d1876a320a72bc5c51cad04fe1d3813f009e074ac67c3a7040a0ccc19881ff2d2546268c48f6d049a3d8a8c4c26304ae4622c66c5bd0909632e1c8964cb19302d455c54738b8e1e7c0f04303860651caa60c30329815976309965cb18f4b5428856c5864a5b12c62c0f701f63d4ac61c4c119fd6306b3483c5083a07c2c5fc7c3287548768fe921d08623e82c5ec64707f962ee19d83ceb17303dc0798f04b16362c4c5c8ff301e23d4ac5cc0f501f23c12c5bc073316b011c04b58b38f9a078ac58d04f1f9a03fc78a56198b8e58640f158af816e02cc56258ad808e5c0ab35c3212cd546768ce98ad04a609ac7b658ad9ec6097c8c4519da33a3ebc12891b8ab2f0e9402780532b2d627ec4d989eb15762ac7f980fd1ea562ae08081031e0962a61be836f066d629e30e84d8b14b0be459f589d85da322a5d8cbb131395b1697883270a1d49fe93f96c50711628e41a85eeb14303dc07d8fa0b13f2d541768b66b13b627417882ed176d627660e82f717912d165a282f305f62d025a2cb6705e22d12c4dc2f905e62d3ac4cc5c70762625e2f787cd03c962565a282f716a9624e12c93d2b1230ed4b28588f85da2d52c46c4c309823242c45c4c11a15586e2e383b12c35291e17982fb148d6226424852c97630be417982fb1761621e2b680870986111ac42c5c10a59523e00d948eaa8f1abc1cd9546b107298498f8a9ab1030074008814eafab1c54bea587f86d61de2c3ed2d52baa4e14244583d873a1f0c929942f0eca02acc1e587b82ae5e94730586fa70a55040e9586d8746500aa59c5bb2965169601a85a48fb702343ed9334804b0094c368626b0d7192411557d9b0d60e22bcad86f2f294dae16a936aae535f645f6570d86a65ca210bc2172e1961e6060813303a561de1e282e502e95ea600997a8b0eb067c0f85873877e603ac38c0130022039ac37c023003a0392b3dd2732cf616c2c36cd25004e0392c35c11106131c04184584f8b9e0374c27555f872a557a322c6450e4107562de813303a95eee0b4806d03655b6e2ee96daad770ea4b5d41df83225eec0ef57f587420eecbfa4eb78b760ea40608eb6ad0b0edcb424b35823a2cd292dd25b303561a62ee93b4b0cf552caea938520c25504bbe586580a20aea18bc117040e0c5ac31c52103c5075606181d4913758f444d586188fe0a42c2fc3910ec9615e3989856b0bb1cc4269854cb0b71cc439b95beb0b35f24ba458578e6e590245ec6771179582e090960ab0ab0ee467e585387465212b18c6bd2c6161460418194b09f1b34c0d4767872e1d9ac26c6130c925e6ab92d7252cf15fa6bf49268b097086415f584984320a2abf6c7192fd9611e1ae98458d2e0a3a012c025003e0392c21c023003a03a2c20c7ed112d604e39a9812b07f0e84c1d583d8d4e0afac1dc3bf26c51c0e38184d5061160e63e09837a49e5ffac1ac117062d5c6e1d9971ab067135c382539f8eae4e7c3ac58318a16143438c8400b047608c3b8582fb05e04040818f12b05f40bc07e8facb05b1d741838388a59f493c46492ce86331c440908318afe70eecc0a415fafe652c20adc0a50581001e0af800702b560169349449022e601259ac121166960aebf2928b2b6d608e1ce9822b0530cfc93c928eb04f085cc12c09105215de6bbc86b0b0472334469964bafde592ac10c1ff0402) (ReplayFast.packedGroup 6 0x4034442c88b25f11fce7e98423085a3f447ea84998092160c1ff4065898a033c257806504ca18c424f865b09321a147ec888305524bb43f9449f8c620994808900b0552196497a87f280cb131403290111fb2401c24c92f10c5e4082032c62b00ca402c7e9849980c61262032cfcd0c5601947f5849984b20b246ad42fda882131406786e50dc64cc48db91cf05fa3fa432c80cf095e099431886851106220444392ab25da4ce496f87f3055236447ec80650822126424f888500820fd4a7b93ea910b01c42f191b1204240cc02483ff012a136c0bd85748fe7314c575820d266a0de42268395007a555c23242fda36e40ac8148fd320020aa413286031772221406e827b0fe640541e682fca39f01c48fd8559085a10e48e7901aa3f701c47f88423236240748e7c0490802526c325827b0eb1400e1549002a36f01c40238277012d46c68d880491fdd46c603880950b0a0ffc7f75019809202542c283fea00b4efca114fcf9f9e131406786e50dc612bc361900500be46c48db82710cb203dc7fc8feb0c5653e46ad888105da4ce480c9352a36f13143728ff7819e3fda8d8c4311fed40ee2fa8536a073192c92a5005898a033c07b8ff12a4e3f327e7c4c5019e4b247f884c50dc61b9406790051fee10c432c84af0d8603dc7e78ff90c561a1444093392cde406417c82ed1f9a0b6404e8c849f9f3fe407b84310cb21b0c315868511024ce4b3790191f9e09d41228fcca03317246298aeb089a606c0dc883b0f8620bc3fa976d08ca132ca1a4fcf85524cc47e75005849609c481d903704c609b48029019044a1d8481c519b8f0656e28c7c34f26ad440e1d181d2a1fb1474331872c9ab7196c6ad50f58ba60edca2586cd0faa5e72863c6bd0dd942ee06d84bb313141d6405880d0f86494c41a8fcb82a251227e4c3c5248d3dce08f8e97254e651a793c5d9077a07c24a8c0350c6a0fd23edc2a904c61f6a44bc3272991214ea54851f0c1215c438988a110a5144e03780450a251ff683a8f731f3d150634b85408a8f151c41f47958c121c4a379d32b27991506335854100224f7c3a0994d0a821bcc02980490e761d0c02a8335009e00443fe8f270dce0afc3ca8951112e3f2c7e3831105522eca44bc897085e46c2793cf271f9210740d88a4a9f933f2485d92110856488a85dc42f088248227e4cfb91f5a109c7cf4f279e4e3ee40c68f389e4f063c0c490c292a33d9c8d1842f23351ff68c7825b049e3d9a379c541002219ac3a086f325b243d490491e108664842379c5410de6010c3738047057e1cec3a18045066a1d042878011329a1e5485d82610ffa0c3c18890c68ffb2f745d982a923f51e5633592d88de719ac2a080110e8241d43fe92d91ee51506348866b0e8225442a087950e76653437987fd1ee6539407b8f269ee7478421d92109e4f420c21d906a8ffb1b94ca68f9f29ca3f2479382cd25923dcc17092808f2b1e547c78fb908663eb23cac795088210ec8f74795a3ea10dc91145418e8219ac39d8691329a254437984010f2a3ee4908841d2206060c3fe8541095e1bb4a938f1381ee420a3fec4770906488c07f90348f2b1a4420087410cd61cecca689510de61e54220818f0a8211dc241982e8a831a4420184010b7265343a1873b0ffa53ec372846d0a82225e07e902a8a831a44335883f25d61cc42a085472fa11ff690491cf0dda1074a75826d2a4e43f48db834720f6016c3fe82c928c11e567cf869108021e5423b93f1305d1e5634887952a4e1b9479380fb1f591e56376887f29ca3c4c0798f268de741d41f284030802136c22a921b084e10bc7e58fad29f659943728f131f8e3f2415586330d321ac4449889711461e54a978f6703fe5fdc113830b074a1c4c16086f32d05486e83a8fb90856488ca7d91b181fa40d28c9c07729e141d683a8fb9084a47d283ac421085e3e3a4a8c74112a241d48b69191884245223f2c06b05964ee43f282fca1eb43d48fa841f244543d62038427329542ee8c991a2a0eb19ac20c915892a3654ccab86910806527c8c8949b01365c0c8d8907500ae01bc87a994d03f240ac348873b04aa05ec90d89510452655401c952c92a305ec26d830b027a42ec4a88109013d655eca994fb293e12e4904595590ee466aca9d95332aa109ca7d9162b2ab1d048b659538e82654c81a970301e6420aca9c6910802100c33587430e761d0421391912936026cb81801f22c6598c372846d253e0b84ca9813d0452027415f8bb0b2a716e4a0997930b3e16a4267967b29c20ddc3bd8738a39f0c2c11491ceb2a301b404a594f830a147c2b853538cce4d4aca6c7432271595e230803b2cae503aca5d1ef08424822ca4cce50e6a33a2ca3c55b1cd965162da95ceb28716e424658a3b14656e2ca0c1170a1d48d62ea95908bef167c2fb51fba3f648d2914c5b90a11473e88892290622473a94cc4e3253146868d0876123455f360438a44a4630074be651fba462138c8fd593f873e0cc41ea593d9f623ee43b08fb4b26f16ccc9b593ba54e17aac9cc5b5277a17dac9bc509326b167c2fd5193a33610848c946cf8cba1b3ac99d4290bd55b6e1de96dab26316dc0ed52558b6615dc92a592f8b1217fac96d28f27ae3982c95c5c507220ecc2f7886710d221cc4649253101e56e43b183cf0e461c1c19d8754b253))) (q (ReplayFast.packedGroup 6 0x4a4ca8f42359e02092c32d805d04693ffe12586031e013fb63af838506f61d6c339952705ba1b7a7efd5212cca0b02780c84d050638c275ac64f01fa363c43f81031d9d3a3e9d793529bf31d7c3ae83e7300d376e1258682914f042c0ce8174909b0874c22481b88c20fca2bace631cb63534735449f9d6a3a7477186731fb1126621e9504883714ec39c4231886210f474a422f8c5e549210ec24b04ee0a0410e822f04621264aa6841b06f6011c1c2875d0b461d6c2d485750a9e3fdc39c864f080219c416f849f1cbe3afc75a82cb087e31fc75884c50ac2320224fc42d0852399424f90072799141e741842d1cfd106e20d85071fb254049d884ff103639fc72f8ddb1bf1206e20d850709fe4ec4214881b06e60e0419986710aea0dec2c383d30d062204076884d1cb23a247f693b8909b4f346f88dd31ce239e40bf8313079a2a02283c5750a0e108c6fa8e5b1cf6509c07688810e7a0bf434145078aea3a3a24cc231045e08741408277050a092c24c85750a0e21344538e8f9cfe397c6fc8e951fbe509a453c4231c3521362d185a90aae011c1b983810c9e540420093b109b613fc199822b2d7621347478e751c1237a49e28f00909b0dcc1c083330aea229c72c8df31cfe3754745852b02122134657811d162d229e2ba88a71be2397c6e98e710a560c4c65748a79ffe381c6e48df90c5a0c4c37a88a727993ffea1387e910c63ffc2958ddb9d824f146ed4fffa73a32bc396870b1bcd141e2ba8ff71ffe3ad4a808e7f1cbe37e47628521273a376c2838754893308c42d185a909321544a2a4499846208bc10e828104ee092c24c8e271c2a39046f68e11086a195ca138e1b01da4ec44408e3b1fd718b4341449980e60f9c118822f04ee011c12583850b5a168c1bd83810b5207fca1f82df27fe04540f8802b01d602a4a908e410932386c32b8fdf81da18bc9d942319fbe105c7f5821d1fbe10741f3822f050209dc142875f0eba07fc3aa864d0c4e194c339824b046210e470d42319cca3b8c74e82cb0c5e222c1184feb870a3f7c7ec8673008e193c20085550502107414283732012598c43f82c11fd54026a228feba5fe08aa7efc21d045e3fac8048fd90b4616a47ef900d8e6e1532804ce1b084638827ffc42d08523994773849f00d6401c9e84feb9fbe3fdc7f58fd89fef3fdc211842d1d393fde75a84391d293fae023838506e6166c2d486131fd63ad421c843f1d2a3ac46d495012cc621fc28682c10e3a08aa7f5c42d1c593f7e02394da9fbb21fc160481b8c5618b417e8ed72cc63be2117c2851c610876142821d103608bc75c481b843a0a141258fdf01da09dc73493390eb601ac9e9935327720b1c7ff85150a723bba117c28504ee08741258fdf01da39a41178dff10363bbc33082cb0461206e20e8fea845f1d7c3ad806729a24ee4329822f10363bba10ecfdf01da092c10e8fdd1fed3f9e33b93969fbb4be432d93a51b3e4f341188df90596549c702421d849609dc301888325563f74329865b043a15d27eecfdf0eba1d6c7f38ff71ffe3f7433b854b0e713f7699c824b01da4ee411982c70eba1d6c7ee87390ce238da7eec75f0eb614542088fdc9fff092c7ef80ed27a239027fbc2771c21087613b83e7008e1d7c3ae859b0b5207fc7ec86271cb6193410e8e71271a374c6d48199021614f4a404fe79fce10747fb4fdd9fba3afa7fbc2771fed3f9e13b8fe71fef38840358e109fdb39fc0358e589fd70a04a6783e7050a1d7c3ae81ff0ce657343134fe7850a0a04a6787569fc706649b94fdf850a092c44086031c613f7633886de9fb31d7c3ae81ff07ca193c313481b858e1b7a3f9c7f31cb2206c73d47f387ce1d7c3ae81ff0fe6189c329867327824c0c7524fcf9dee506c75147f38c9219343f9865b275a39c23f9c8b928e23be22bac6590cb6397a24fcee12cc63b2a24cce1125f2368a1a4ceb91d4210946b442fd8c5e18b475340658dca01942628ff680cb3f3c26280cf1e0a131406786e50dc6178ca2082fd00ca01b43f98499093e40f48149011204209643178fd90691127e067849900da1fcc315849f2056404c811865900d609646ad8685058e220c44080e925564ce400980950aea3f6481a4575a8d2508c7ef81991fcd127e31580cf093201b43f985e3093e3fac1a4c06d019e096432d86851106220444392ab10024b7c1a4857520364094a348fdd008a069404a4575a672196c12c806d27e6004c04a819f1fea508c7f0434984b201b4067809d1fe24fcc009809502f63fd47f68575079a0d246238cff2ac22c7224fc62b019e1264257849f04b23fc47ecc06d0cb21a1444093f300263f6224fc06d019e127c7ff80471fb3162404a449980da1fcc24c8fd92016108c8044fd99fb23f8c7f850078c56222a7f1c65b04b218ac211888b1fc53fbe15493349fc7196c12c806d31260b1c074801329b653447f14fd99fb2108c216901c9fb3406c21c90248fe74bc4024840107fe526c80c80950c9616cc14581a5326a143224cd029084610b481090192065019617e9441098a033c37286e300ca1fcc7ec8049080212643149029202219647f74499a8823f64978862b09323ffca318fef84b222127eccff108463fba24cc62b2882099424c900b0cb6221224cc659084610b424c8fee9b23006c22944998932) (q (ReplayFast.packedGroup 6 0x127e0238e9d0c5e198c11b859b0b520f642848ee50d02220c44092ab2672127c43c8ddf1bfa0c947f146f3808e4ea22bac05129d913f677d95111bc90b36166821d0c8608dc3af875d03fe14fc3468643046e08743af875d06e60dec0ff862709fa5fe404288ef06aa0f4c17d89c88a7f25642ba44fd8c8608743af83850eba0dcc0ff86270dce00641608226859b1b9c27e82cd1ad513f6321821d0ebe1d7402380970d1a3492166cd590c6a0b3429f447f89c6147469042cd9ab208dc10e95110e8e35146b287490e7635546ba851d2a6908de23f86f3043a5f74a8082cd046e13f4a038e211a9610bc71646f3859a08dc308ce211a96109470d4501843a16b42cd84871a8e121227ec3730b360e042d4871d2d5a143223fc47f1c6108c61188d5d0846356223fc237059a38842188d4a859b08dc10e804708fe0b34bfb97dd0a023ae47fb809b00e201bc72f806d1b66168c1bd81a909fa39fa280c21d059a5f7402397f708fe01b4038809b1c360dec1c282dd084610846de8e691dbe0b240d485008aeb1a3431342cd843a0b3404d4507843a3f7c96a42cd86f611fc03685a300de07d40388237070a0b346d98e5f05ba0b2406d8b6489fb07d412e80db16850b3623f817b061601c4166842d084613f419d857506e60e047328e5b034e141a2bac25d0de513f61b9838109fa06a40d38e7b0a0f4ec419944fd846e166c2d48ff70a0e54041ec96a2859b11fc1bd806d0b4601bc0388237043a0e142d482dd09fa38c433586690aae0d541668e050942367a166c2cd1b4e36ac2ba8dc4859b184473a8e6f0a560b3463f461189423a2477e857584aa14ac5f545019cd24a0474244fd86f60e1423f806d00e20b74010821d0ebe1d740ff86270442491c5d8447f843a62d220dc21d070a0dcc11182290c920b0211bc237083611fa11bc237093213f475084991d6913f611b8443088a140413883e7043a1d7c2d683870b46166c0ff861125aa193cbee8fd925e25404150822f117a0c2c329867308aa136c2ba87a71dc63bf427e8efb0dea1c4c44f80ed274a105c70247a79fb2194c341805d25e2115410e92d50542220c440888f01da4fe42038eb11a9a3b849d284171c0115d62ba8e6f0d325de49434611843a184433fd2a91cb5184632d805d0d06180ea8d88808a0308dc10e837306f619fc2808e9d05fa1d2c73d8ead07a60f345f14501843a5f74a80871d201111fe11b8499043a35a46ac97dd2a0211fc316871d1ae111fe0ff82371ab2193c1178d510b460f9c2cd875f0b5a0e1c45e8d75043a4b5424c8d69070a0dcc23f8d611a9a3f7223fd50109b63f64329821d2fba0c2c21f8d6509fa35c437a87131142220c12c8682846f140421e81ff046e08bc20d875d0ebe0f9c3138673043a35bc6a8838506f60b7c12c847e88370874c5b42378a0210e421e81f98c9a1924309862f07ba4e5ca62805700fe01cc6a88d651ad635c46a0865b1fda35bc34c82cf03f2106c6ba41f983f21bd430887ed046d14febdf8d7a8a0338c424cc1ff0c8637e223fc2cb178d106e3ae875b0cee106a11ac05b0306126210ec23525920874710422f8ebe1d741f39904843b08741178d4a865b34643668c8a847b14fc78040038d52000c9f1422f845e08d413c8e30845f092c2188603065a08d41178fd90cf208f411d875f0eba193c1f2934f049610c432c8881267259bc28a88890f4a140423f93e91c8114062488e3688ff017c23f802f00621e9c07b85011b0a38b4a90819d1bb91e9e3d38d9710f236023d3c7a710f2548476c447f811a05ec0c4818301fa03dc23f85010f4f54846fd4501a91e05d4074810b1b3511fe6bf92fb1b010cb611a822f0ebe1d7432783e5269e09d474484911d02548407e8d88845f10c411a8275049622d41178e7b1d16140410d8215259600d444192ab1ac6115407e80f71b124db46d5422f916a10c432c824b08fe00d46e0832d1a7a08bc0c487a6865b18bc01a824b0a020cb491b8dc1006a10c432c81891a721e9e965888311024aac99c90191ac659bc26584ef089a1724a6545018c9a1d7439084db25964a4c80c447f916a3a9c23f817b031e06240c18e9d1bb237d428092e288ff22d475384310cb2017c125847f1a7659ba23fc82510461e9c444808d01fa22e40188d8b1d463764196847e9a77145445a8ea7046a10c402f824b1a7637d47808ea927d23a7407e8d8b0c0622243d2808d0062376419694989e031d743ad8ddb8cf21ce269dc51f10f23a7439e8ea8916b386c125823504ea22d4218865900be00d480c8d6309ba5064440888926721e94b3784991c2a08d413a8279030634ec22685c90e0e216c3cc92710e461d4245ac62d0862505a426c0512a0508d6708821d046a352a24fc423271908d6780823501da220424f84311ffd127e11a80ed11021f9c9558f01109a092c6ed901120260fb445a8ecb093e110c9815011a022404e80982fd2f31404e3ae83270c9a1c8426d9013203318bc21e93daa0273a7445ac44511694046bcc862b0c0611146a68ee09bb708d407688811e02196c426824b0e96376c341862b0c5a3be407e93ef1b29376e426874b046a03b44408f010cb60bf46ed4eb1a5f24ee476a8eb12a4e36da7efc055070a0dcc7ef50098c5618b477c8d4d1dad401e317875d064e193439084db07ea) (ReplayFast.packedGroup 6 0x19a43138019297a0b0476d878f1d020f4cb46478f836e000c10e88970ec23b5a0dbc539059a000c2808237043a1d7c3ae81ff0f1e1e9c32186691a4a189c00c94bd04521b841c28373058206dc22d89e2836f00642cd81b7048a39ac12b8d6b2e9e49949b047a78f1e087408087a71a8e363c24987b11af91e9e3c782cd043a1e9c2498dbd048a39a412b98ad1ad11e9e3c78101059a1ec42498659046e08746df87a70cea09c41378d411b5650dca898dc51b3e51fc43c47b1859a087412287b1009a1fb413897031aa11fb612c82cc8f6309646c347a79b7a09646d3478f8a72000c2808237043a1d7c0ff84910f1e3bdc6a386490d82364c22e87a71dde1964a3d47a78eba278c34695be8f1f12443c781031add1e3e3538491000614043758047043a0e141b992b52fee124c6e182c10e7b01b4023821d0b364d84932954e8a7f0c2cb72453980063a6439e8ea10a7e3a8c37085388a7f000c74c85390a7e1a9c10e873d1d42190c0ff875d0ebe19a431380190452089c1228e5b1a4a0b340018501070a166c12b8d592a9e4994b73453f800614fc74c473d80063a64166821d0922124c7528daf048a1e9a29fc4931b5d14e62488ea487eb1d7439087470e761d241858ecb1db23a0427287b085fb1d7c3ae853e859b08dc10e8be4858b00ec40d41b7892636fa001c237043a1d6c00181b7115e196416295111c364cb49f2888101da4ce4a118dc9059a37a4a238dd300d608cc9a982c70a2a14e46f286cd18050b362ac84070b4616a4391851d0a9a3002162c8af0cb206dc0018237043a1d743ad81ff05fa0b34753868711024ce4a118df5058a139c6ec87ed1ab24fa4b378ea90a2a561c69d42c58ab216a42cd850905890b3645781b70006370432c8237059a138c2728d711bce1fb49968e0711024ce4a1142cd800615642d4859b0a1206dc162c237043a2ffa0dbc0030ab20b3411b821d0eba0b141fa8ea11ad2017c39e864d2a225e046f18721036e062c272832703621e3c7428ef304b6511c734473d859a0fd475082c51ad2000c11b821d1de2138c9d58813102e4ce496f93e9329e3bcc6ff944704ae39a21fac2c507ea09c46ac43f5859a000c2ac82c5043a1d74ba683f50c9a544423fc3272f021c821fac2cd058a1964ba6862f046e087423f86490aea09c41fa447f80060b1432c847f04e235c223fc47f0ec236d46bd447f84e235aa162c2cd043a11fca8883d91c621cf4162826f1ba91cf6166847f07b21cf471842c5846e0b340018e310cb20b123d8c18d0a3a1ec43c7447f859a11fc71847ed80de08740cc954e88ff000c2ac85a90b3614240238237043a196417e847f1d4e1fb4a118e07294e11fc41047ed846e207c95594691bce1fb4410c26f1d151fb610e884c88ff0bf432c8003046e401423f87ed04b209bc72c47ed8fda09646f847ed808e0874a5347a784b2396a23fc00305fa19642ac85a90b36142411b87a708fe508c41088630fda138c75486f521f91fb628f85a3080e15642d4854d046e348223fc5a3080e000c2ac85a90b36142417e87a70a9a011c11b821d0fda529c704847f1be91fb6001855905fa1e9c16687548f4f19640018237043a50dca2387a7284609bc6f947a78cb208dc9df473d84de39ea379c1872951000e0018e2c8a6314546d443f1a7121fb211ec8831102222495593390f4a14c2001c003115e0fc411b821d06e60dec3ad83d51c2a09bc722938917e1000e1f880030e0e0b343a885890afa0dec1b983f107aa22bc1668e451c2a08dc10e873d047a1bccaa988248e7b168c1bd81f11bda09bca35400380060b343d38edf1de21cf477947a787e21e9c4508e3a8a63196401a93db046a59bc1f984cb0b92113429848a18006228269ec05f006206240464d3b81da1d7c3ae875b12b2300c31386790ce2396c75286cd27a5228639e8e408f4f08dc10e837306f63a0c4508ee887e3000c720874500060b3476f8ee70cb21cfc7728e9d1dbe08dc1f887a71bbe359411b821d0b3616a4a8883250a123b941388d3997fe1c445ec47a79d3a08dc10e859b0b52011c1ec85091dca0fc43d38dde87e318bc1f8484d808e1e9e19281a52fae053224fc015002205d2001c7a7093e386c3a582cd1a72068c00184db109a38ec2748dce800734ec31782cd1a72068c10e86f30e96198c1ef82370b3616a400185750a2234f41facd711a8a0fc640c938c800718bc11b821d0c261924a8980031ae23be473893db252653e2001c62f0dea1a0444192ab20320fd41f880031ad534ee1668d3903460874379874b046e166c2d48ef11ad234ec69e85110aea19247758d4d8ec23bd269ecbff010a2a9a69dc4db09d221346f14d399c6208dc331862f0d02220499c88791bd922e69df8878893f0b3476f87a7093e359411b821d04e22f923d3c7a71c5922d6b2b8d8e8fdb1fb45fd47a78f4e22ba24bc497100922be1668e308f4f22bc31787a70cc60b3411b868111024ce443c8d392e991e9e11b821d0eb61e9c60188b51d211e9e11b821d0eb6300c11b86632782220499c88790c5e1e9c45c876b1c8934e610e86f31bd922e645a821d1dfe382c73c86f3048a35ec07b8dc6916b08dc10e837306f61e041ea8bf0915f0b3411b821d06e60dec7508e7b1d5a228613783d3104b0f345f847ed8efe2fe23d3c06b115d))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc49d84930922233a315c5b52c6d0f4e3d3853f12a2245c26289e32de225ac3e48e450a7e16dc315802107d20fac2d883d30bb2416406d893a92a306f448b47a793621e9c29fc53f07ce45644a884210cfe45b23d3c9b10c3e0f9c1f28bcb17ba34e489d9141086210b47a7913f0f4e17c443487c324a63a5ca2488f90352068489690cd278a4484b9d83e51a720f9c89d89b117962f748a0842d0f4e17c443487c31d2e10c47a7913f1a76494cb4d94490e0e23e40d4912d034243349e291210626045c13b983d066a0aac4b048f98042006404a47a78f4e34e41f283e7227626c45ee9141085a44fc2188f4f038a0c2cc158a031a8a23e48494d45805200640d3814691f304742c388f89a7734e41f283e7227626c45e58bdd228210b489f84311e9e008400c942f0f861f2c43488c727fe02542f89449212606a43d38313225934e64d88d259a4a108c5ee91769a4b0f9c8ac4bdd87ce456429f802100321094210916d1ebe1d1c3a69181012e44e4125828504fe44748958041279a4974a714bcb92a226c24d1c3e707ca268c89d84292281268e20f8435229d25461f383e52292107c8ac48bd887a5d7a45cd28b287522d640d9768915f07ec0fe836891430e7c8c744df89be201233fc67f22c521361e081f0904b0f9c1f596909043163c2f7481b816a558a40cc3e522791fce3e2884509d91f6e43487da8fdb0e7c1eb47db8b8617b23d8c3b3079d1e9e37e89a28f1f3614939473d8eb6175c939467f9c8618ae2f985f51c8a49ca301d7112d3514fe1f29148847b10f4317823c8a7318dc3ed45078242047456d450197ba2b4408f8a4889fb01c4a04449980b600cc0c182670119123e3a18fb688ff13a49c68313252d11760cf974488b73ebc1328f6288370e8cab443d38b6e4d6c1c3c5d90bf50bf67aa80f720a10b9e22e8edc858b18d41624225844a45948ad842922990b3616690cf0a42455a166c51f0a3a436211bc2372126138c84f423789ce13948a2422f8926415a10ec63704390896112915d085a452a112c43f084e453a10ec2a904c24cd2000c001043a389a000c507000108761128001043a5f74a80822f046e04f404d423786e60e0438e8332845f0004a8092f1044a087432785a907b215d4a0981a9013508960818225043a35ac6a381011a7d089635380011fb21a3411240038aea504a000c001020600042578501000608dc10e838506e607fc117864309323a546ae8047256a5fdc1738ebb0582116c17e8ebf0e7a0b3217ec75f0eba19a44f1862685cf000c24c8e950c8600042578501046e08743af875d0eb607fc6a386e11b1a3afc22e8ec913c6189c335965f1d890b3624a8db2845f08bc00086a7044b12bc37841b783520262000c003046e0874713822f000206dc1128eb91d4235a431a9411116a0f4a112c4991aba1b941128ebe836f00041178003059a3ae40db80031cfe190c11b821d03fe09b417e42cd80020e1c24c82e71dde08dc10e838506f6106c1668e68870f126412b841b1cd10b9e0008499045e0f9c3af875d03fe19cc313864d1a9a3bc2000c00105ce000c71083d3070e35ba1fac77f18210f4ea208e3685cf08bc00182e707a606de0db8ec10ec23b221e9c003046e08741b9837b1cfe09cc1e988251d910b9e000822f0c5608dc10e82e7255239bc32d825f00ba180ca7c42cf84be0b3a173c75f0eb619cc36f82c7083609c411b8e11059f01746ad41b7843a1d743269511036d089602386c3046e08741c285a306f646dcb8180971cbe36cc173806f059e07d406d8b68800308741fa98b707ea1954117862b046e08740008d5904e21a1444080ed0cfe07e6165848e80030fd432a822f0c5608dc10e965708fe089469f88971ae2206411b821d271a35142ba81f9267a000445f92a91aa1089611b862b2cae1a9c10e82712836220c955895109b6089444b8e3b046e4e346e78237043a0c9469c4225846e08741c28373058208946ca938d1afe0c94aa0447f8cfa5d3411b821d0eb6300c10e823707ea0e141bd86c30d9a4b2416f8bca87eb000c710422f800608bc75d821d1a8e36341fa8d5d01e662b46d943f5843a351c07e8d8c845f087424c822f1dd6351c6c780fd316e35a2117c22f070f4b247f6422f845e4b2412c8e10845f0e1c11b821d070a0dec0ff8ea31d4a19241178e5b059b0b7c166438787ce08dc10e875f0b5a0e1c2d1859b03fe0fd47e7941b1a8e19246c9822f117a00ec73787f31dfa401ca5a8efa87eb22040768883255608dc10e81ff07ea3bdc6a386491b2608bc01d8e6f274a381420b8ee310224cf427e43f587ea106e10e92a887eb0e141bd82df046e087470882cd85962f2a0dbc74b08fd000e00182cd0a7206dc1fa8ecf0f1e3b5c3d38237043a351c324827104de09646b08e811cc6011ca1b857508363b6429f8ddc8f4f000c1fa86eb036e000c166853907ea3b3c3178659046e0874138826f04b235847408e63286e19d476c9513117237ea3c7c27104de35841ec8e8087eb06dc29c8003046e0874321878f2a2237741fa87472f011e3e00181b70f1e1b8476a821d094236dcbf581b700063b5c3c786e11daa14e41668237070a0dec2cd85a91cc60b7c16582551d0253bc6ee851109d2324a3c7c0030dda06dc0018ed10c8608dc10e875f070a1d741b9837b03fe) (q (ReplayFast.packedGroup 6 0x26dcac998730dbd2736131824d04ca3dba4dbc0e50c4618643608d890de225263a6809c81cb243c4e08019004e03944e68913019602d43c784bf13912496a10927091ff27f45068a0711fe37744a4490b80423a7c9398373070a240e00082ba88af5dc41f3891b13ee278c4f984092129039648789c10032009c065845701ca1e3c492802700421b6407494770d8626dc05a89031216037c2e8925b289524964fe80b51249039622b84af004e0064065802111e612d44fe86d91bfe039404a98b091e7243c4e0867f8b12362222bc67f121e27046c4858908ae23cc25f88ee88af243c6c18457121e27044f1853f8f0214fa22bc38f037227046c48559097e387c3e087c5108a15f42c189eb13ce047c2e584cb08ae20126c1c4b5123519fe48789c11b121e0433f478f9b123fcc2fa85f31b061e3a744c9e70ad223ba6b7cd6f13913a163c198ea9d070fac7314e81a3de48242128fac9b6736cc9474e7987d62712738c5e3098d256e3bf895a921f0fac311861f121e39c437186df07d61dfc73193670c3200644ad82f712f20e8414a918f1ceb08a415e4e7187d6243c731958507d639c4487877f12b639bc21984bb004200647348099011624cc37087471f4a1d847d44e7187d6243c9b38e629cdf1dfc4f74e6b88361b7a734c77f11fd243e48784bb0c3e188c1f586df083639a2732c3e707ca3992734c3eb0d8639a44de89ee9cd34c4c1d989bd139139960438e5f9f1e397c7cf4e638efe1e144ef4e5f88463f0272dc3e907ca650a700d6112c1d0d261f383e51c0108c611883489cb30e6415581cc9c9b1e9c4924e3b80020e141b982bc9c6f16ecbe74e2db21a4944b2649a393460f9c1f2913d2296108c8ae4e278f0a42ea692d93b2fc9250e4a189d4937b0f94692914892970efcaf3494388122722499c3e707ca26f48f28423108f10c47c0482587ce0f948a5913d084a3d4a1f5c94b07d6209442385c31266250c25d80db0762079492788671c4e15642f54e27886627aa499c94b126636241d885590f0a539a4dec3e707ca475445e91fe92770fa41f286e50dc26332499c94b07ce24cc3c291589267102449d43eb9bfe26f44998dff004e008407383eb005205c46a8815711cd26f61f589bc9c43522c2f54e15aeea047caa248258b022092708c83310d9382e2b18df3321938263c297309c0f0f0c6ef4e05a63a0f3a700d6771a9137f62b485eb254e5dd24c0c5950a21255e1e282e4929b37cca25494b9bfa211c4ab8021004e039c4a548dd91ba2534a25924f10ce17ac2b68958929700844c083bf301e25744a549818db2386496382e092bb0bdc178895c929738044a54957908e009c01080e71bfa255c17889810db2187c01093df05c13806176894c9bff00a401080270bbe04941e29877302d37f69b389ac908f009c4234dfb81ba606a6fac5eb254e4a3a6f9c7cd0bd537c60de85bd24e537b62dc85109bd30ed4c964de78e861bc26f2c39f077e57626e3c71d0b0e56f2423c5df1b8d13bebf2884709dd0fae17283c507ce00a401083eb0bb61cd40b785569bc74a14af14ddf8db20b8a6dac39f1b6937762e881bb0996576cc864dd9a58a0a3a6eac3c52c59374e8978f4d086244d26e4c4251ead371e0928dc5878a59fa6e1ce4d28dd36fe20491589b7b170c25995fc9b6b0ef4aec4db3a54e17c26d7c91713c602e44b549f393e6047c479491f87ca4524014801902921e9c48f84e9214536ae7228e4324e5369ec0d92ad0f81367e35794dc921f1e9c4874d9b90d2494cadb4d97898217ba6cac5c52335364e98785e89b1f0a141144d8b804200649af8e9e83cf113425a81e68e7b06f42db873c9b1310cc4d84d7d8e421d626acc44d31dd354606d903e979717542a7435786ae0272219c433179656144ecc02100324d9c04c4819877a545a219cd7d1ab20f9421989d90ac2159c2b689d513a223aca5988251226277c3bf87a6886710cc6be88191afa10cc6a88d59085a10845e583e7004200641f283eb004e153c04b809502ce24dc07380db0d2e41a26a8c5d5103310244ea4433886620643738d891032354404e4d89979620646c492b51b1635f41f3869712ae09848874d89979620646c78d89057d363e40c8bcb0042006414280969b1720646a883e7225d362601086972d4d20661f283e72276356421c8d888867356421983e71b16356421388189b1b0d7404a4d8b87ca44ea6a8cbcb050e35426becd7d1aa136261f3914e9afb35645e583e71afa0a1c6c484210872453a6c4c3e707ca4504216913a9afb35f46ac83e722b20f948c84d87a32245626c0c5d91aff16dc2fd4d7d9ab20f9c1e6912f07ca10848964d7b8c6e3fba219c3e7084210cc8a54d599aa21a5c6ac4d7585520de26b8c3c12c5935be4e683ef13a135a62ca923e9acb62244334d5d88aa131a6adc255226535661f2913f1ab2108c8b24d5987ce45326a8c0190042025c5e54d4d854e40ca6a3d42909d935168f8842f088a10ec8ec4d3b8bb616c25eec421085a3e12412c5db10492f2e1f28bcb17ba10bc2108f4e9a7310e47ca4bdd97962f741f383e5087644ea5eec3e71ea12f2e1f383e5227e45342128f54940716049c8496182ae4222467c49122f50f4e29f87a707a616dc48b43d387a6458c1f391591c8a1e9c29f895107d20fac39e85b10bb2) (ReplayFast.packedGroup 6 0x114c2814951a5d60044a3349438bb61cd43ba47958c5a1e54a38493b8cae3faa49bc0471b1d24cea7a83f2925713fc97e49278b8a24da48fc04907fd246e0858199008a36c248bcb2d198a60ac691491380e209fca05490f8cde09fcb9d490782fe29fa47cc095008a076a479c65b293923be06d8b4e91d71964a4948e78c6a0104154964691c7011403781990129237e25d9240904b0ec41c7990303991e9e19f8e2c8cff13342bb85088a4f047c0e4450780320b0415e80a125a114061be836f065d125e02a92d5298652ba22bd0cb1e9a05f484844338a0e14021f5c3eb0866303c2b18c0c886715a42af8c1287d7294c52b855b14a90f4ec6a83d280b3006402c8e9e87d300549d043d39a26345c2af8aa0869331842b48a6a829305247ab8257224d052613882591e9503962ca9264805355e4926944a804b149c24d948c803300644e083eb004a398c4de89b0804f211441840218b96132c2f48867119221243b7876d0a5a0d9c24b40198cfe009401480191d06270200cc02900420064013875b0b36168c04a8349004a27bc3c089c8804f36240108019004e0f4c0a485b30b6a17d42db83e901ce15f4072809508ae12c441243d39b12008401385f30bb2039c1f44149a4e606f447c89b7069205244f389512d1223ba014c3d30f4e237c2ac8433122e237c2ac88e31c6e00a446f48e38e0e0fac4718e09118a20d448585c51389238e46f85590f4e009447589130ac615a41f589d513a2277cbd08e370b8a26543838397121e1d8a46fc025135a39e446f82f912c5237e17d8e8712a6239c439880f10d2494c1d983912e621d941e787070d4e0cfc724899091bb219c46495788f633a1c98e86108e7b02d47ed462ba8fa21a2311c38d067e0f3a30fc5d70ee9039601289c901ca034c3154611871e1ec21f4c3e901ca18422d2c2670b4918662cd85a30bf905c61dd928c804b56149b386230042187c01292c502e227041f58619003202741a7822912b639bc46f93368c474d9c04e80210032024c30f8025258a18641a7822912a6188c3a68625aa12273413891a68c4710cc1788982804b564c01243e58b8a365a012c17113820fac012877f12f20bdc9b3895a804b05c44e083eb004a5f1cac283e5095e39342e287a7120e0e6c2f7886924a61cf498f87630d4e246c72d891e853f1dfc98f40298ab210cc7444025804a0e8cac283e513d605c44e0861f0052008400c83eb0c4a188c2de8df1012a39bc219858b0bba0a7c46e847d0dce076c0a682f7231e0d3c6ec895a91bb0fac07282f7141e256a311c6250c46186436088e28c4b05c44e083e5095e189447988c5106a4902312c025074656141f2861f0052008400c85bd012a237423e86e703b605348c7834f0c4a4b14aa9828f124d237607288dd0dd1249e732895891bb561401083e513d637c42df817113820fac25780e50c3e009c34b985301ce4f7c170829f05ee237449348f381ca188c30c86c10dd2027446f88f291c705c44e083eb01ca39bc04e86e911bf1d3421945e18772398214fc8df12f224ac4b5877f077215b4a734025874616ec95081bd13d649ccac281711382188c010802707d655a414f8025074606f41de85dd26de50f41c44025938217840128e6f0af210ca312c8df05da238a1f3d18504c2099412691a8804b187c31186250c32009407283e722fa4564250905891ff0efc3bb48f392d64c7c4f146118c22457c250904e87d303943088491092641521f2c1711382039430c802100320fac1f4843307ca56143778e690d2e1d34113809912b6022c25b88f322210f9607286ed07d205c44e084b70d4e0f941f484330ab205c44e085c30bd221a439ed2530eca5a6c1cd890687cb0fa421988ff0b7a0e8c1f2893300421cf2499c1711382130c1f5843312661a5c3a6895b26ae25721f2c8ff07ca0fa249bc7970ec90f961d185bd086605c44e08021247e4ffc25b83e707ca3a021f4c17113820fac47f83e907ca25ac4f78e6f0b8a0e6c3d38917319a1a9c3b2890f918a20d4485c4bb0bdd23fe072968b0dd923ce1308f788f1f18d4b2b473da7fe48fa0b8c1711b1217d439e453f8852110c7bf41719b1214fc2f98171004e006426280cb121612bc2c489d90f1e0d246d7461181ca0f9c8a5904d092a454a29fc0e50a7e36221a4c3e707ca18441a492728293362401480190b12160c0a44171837a05c49398d890be61cf6072853f92921bba118c583029905c61d1837b07ad0396311861f121e2704072873d1cd6243c4e080e50b6e05c42fe853f121e270407285b7037a05c493988f30462272229fc90f138203942db81710a7e1e046d5453f81ca243c4e0873d0b6e06f40b8927311e617f411889ee87a70f4c4e0417193ee243c4e085d511e600a401085d902e236242f980e507ce0f942c189fd0a7e24dc475894302ae43a487784351ade24ec879453f921e27046c489fd0b0617642f985d511e6039439e853f11fe24ec4d1453f921e270429f89fd921e2704072873d139218ae31589ee93ef243c4e085d501ca1cf4506862b13a927ce26581212b8118ae3c083d284630f9c010801907ca1b9404a823081cb039448789c1098a18ac35e83e507d216d4be38486936f160c6c440e581ca26dc48789c11b1217d42f98d8b24e627ae1bd837307ad26de07286230c3e))) (q (ReplayFast.packedGroup 6 0x49ce3739178a4e301ac937c0ed27721b948bd481fa2ea207c8ba8667049a081c11684310852108c2168f5d22c2451c8b5926f009216bca85806d0fb2415c0769450a4df45d4103822d1ff6207c2188423085a3d748a3916b008611e42d78ebd2f9254342dd83a909fe48fa40fc66700d60934a8d86312791204e07694d925f2415a31bc667049a124c82b863722ea18c4a5b91f1110253647fd4637849a124c82b806d02023fec02194d90fb2204ca7e914727de526c8bc82870c6e35ec1549137007a0834850831128ae45fa298c53121421674a5c917f0e8e45aa298c91b103e14c49a94edf849a21dc294806f29b6025c04a916b050e066493791368a53455c1268529050e4e648b58e8f8aa60b346004529a1b218f41268e3d226e4f343f38e8f25564bb4292852927d635d4a9784b51dbd49bea5c90a0a4d7415c03b849125d6455a933d33926a5498ea1190d8a4bb428448d888281ff03fc2d28ffb0096428292dc18b030a428402590d8a4b31a44bf3525180224b6a235c6af08d54936051846f262d491e0de85db099a1204a5952378ea615043ac5223898a17fa23ac401080611d423684f30b6122b601a843b1159486e084817f02b947ee02394de80070f641408002a3e30994a5051cfab6e2b1a8d8cbe115c2305c60a8a591fef3fdc94751a987661714c114489857e5f74244519b8762188a8c8c70711765cc28c7c38f1012202c92787c3247606049344d8f8ab6363a159c001056536ae2ef8daa8f4f0e343d34e8b837e49aa5eec42f17b908d61398234917b10d445e46558caa4a1a6f8c05d1be1362e2bb8d8a9d131774745477d87861df24e4c0151d1119fe2d9867e89fb09ec27e493786ee2722321c643126d461635b964ea2fb0e74c0249d9818227628b8d7552d9d26deaa889b6a2bf0e54bf45153a91e5cfa893d8bd2b2d29561d38a54a24318fcc26431b80020c6a88fc5c92dfd393e2c38e4ea22f177cc605109800259aa4e4c385139143f6433924f301143be09b96baa1d3202431150e3877e0b92857d6e32c01422e14a9630a0ab5cb496a8dc69c0b38142f6503dadb2219a81ac3970ec940ae05a8602a0470f0c1c45021adea202a809c06727724e948b850118f86402643488dea00f0e5470f500589b255227ffc4f326993fe637182e09ed73dac1298f949fef1f0c4348e829fdf15847364fedb07a1f3a7f5c409221d0cde19b874b065d3fa62eb95f69fc73d2c1e74ee98d4e617a765cecb1ff20aac1548fe886333ba41b283189fbf054c2974fdd8b8a1dc27ecc7451ca5071e05981c69f9f15a42f64f6f874e64c27a5c80d1e0320d446f4eff8efe6452144c5c7264109861448eff0496080400b801f049a09841318f4b223e0d6c04c4eff83fe08041258017003e442412b8eff1e910a261449367002e007c77fd58501310a2610081ff129e0d641444efd8dce62aa77dc4cb056d3be6200850a9def07c41e080e88d1316d43444ef581b6416276ec35d1db93bce2d995ce9de302541464eef87661e04774d5b724ce188a773c1bb0ba23b7a772c0872b1d3b8e166914d22d614ac8694edf889a53d276ec69730413b6e1ca98289db3176cc094ed7861e4cbc0c688549dab4b642a94ed181e23d7a767c1871ea93b2e15582a7222d3b2637298aa8efb1b643be4ec5816e02d45794ec19d823d04871818921153b067608f2f030642ba760c17f02fa3de24d6c2e3135a0b7275fcbdd1efd080e171820313a93af600d801101953aeeb4c81e29d73371c978972c9d6b171c2b68df48b2309dcb9d4527823e149c1f787c70f8a20cc42284650b2213b2758c3c12691369e6d38e1e9d5b172425c840909553aa6b6c87c09d4f0e3c46688d10f861f540e680f32d3d3a9626185f09d43055c2b196189d3f042c91f4dc58bbe371236ec7330dba64a272dc3c11cb53a762c484ee9d335ffc74ac7cd11bd079e0dd81e69d23495cbaa89bc9d1713540b585509d13008c00e8a0c9d07158c7364e81ae8a0054a6d4e7d8b8a1dfc3cbc7972b6d39e63c186229bef1e0c6fb47798bae0efc3bc4e738f86494cc024e6f8a1a59c428441f38bb207ca735c6cd262539a6927923a9ccb176c3ba4e6387660e343c098289cb717649a4801903e13936bd281e29c6f16dcab54e038f86494c74b926f0ec537fec92944a9bef0ecc72b44ef8b6e573a15bc12309dd0ace15982b70711241e18789069be3095c9dc4ddda81a07ac281845101d1012e050804b0031376692b836b03b136c603c92da9b5f458482b80f91eb9027e74b809f285d36ae3ad83c524e9363e26585c10a5d362e2ea94429b1355742c193049b07171cc5985ea90f321e429593e08033006492c4d6f80325b6a52ac01931d1283600c98ce940f0064c8e4205803208124fec01924fd27de00c969293df0064bea49eb803250524f3c01930ad278e00c985a8db7006436d49df80325ad24ecc0192dd9275600c96d093a30064b5f49cd803252224e4c0192da9271600c9262938300646fb49bd80323af24dbc0191ce526c600c8e02935b0064b3649a3803239f24cac0192b7d264600c952a93070064abe4979803258ea4b5c0192c81258e00c92bc8d2b006434a495d80324d62313c0190c4d00ae00c802a92b710dcbc54959a5b2186c2294953a5b24b6c30d85490a8611c420098bd0026) (q (ReplayFast.packedGroup 6 0x44dc141911b03fe540411684db09fe0a0413a916b1eba44a4222805d2a3e22fc440888722f603b496f92f901fa415c7fd95270096496c1668570850744dc0fb800328ae45fc316805305060b24068912904f63d7401984f709fe4c6cad9845522f235ec15487dd25da224444186b10c0e1a1227bc28304f63d7401982c9000645ac27b90d900b6061407e8539103d13de100805302164dec0cd807b02ea00ac2ee84f709f24b242a644f780a64c6c9bf932685930a0c139827b1eba10c4249428381a244a41418f5d0006515c8bf805309ee0b2427f95b30a9345e43b09182859307dc001805322d60b2486c92a926f6544c03d861327b2100c2ee84f9201913de0bd8db92552455a164c445030a293a141c00309fa09ce068912883ef000c12581f7226e08b488d826b04a63d7427e9128845b193c2ba41f78496000c029827304d209747ae911b225247ec3279501027a08a202ad2c9225100c64418654800708b48ab803122ea0a0c8b5842d0aaa145416481f72236193c02a90a12a024bc427b84db000644dc0c685490ae209dc428926722510a0e1419057059207dc88d8055006245d42d790a08aab0b240fb911b00aa0a0c82b803122ea42842aa85afa76245fcb81828104ee536c89b9129278a43620adc24b04de056a2aac22d22ae00c48ba916b085a196416481f72236193c02a81ff0506415c71f8e412a024bc426d85b909ee143400191370de643642a48277225201ac45b917b0aaa01b46ee45558e2a26422a4d2ff045113de0fb911b2a02136c1169157006245d48b5842d0506415c164806d0c9e015427b917f0c5a1d5414094a70452026486c830b02f6214a116c2c903ee446c327828320ae00c48ba90a11c7e3904a938555083245ec978867b225209642a49161045a45ac21f945522d6136c28a84cd000644dc0c692e1260508b632784190cf644a42aa865300da01541168db10132145429e828121b24e7489b45498c9e1554978806d00aa5c0c2368281012a515411681af0a921334281941285933d740fb911b020603f48b095211ff507de1419057006245d4850803d04ca0b2433091790b5e220c976950b03ee3fec150804f09064db22d7cf5d22ea099433385af22ad199e0689655225119867ae80d1225245d4132803d1af64bb444185af2caa455a2d7c43111d50b26068912922ea09942d792ed1106595416491568b5f0994a8581f71af63fec150917909064e9a164c6310cb21a0a141c283223600c48ba90a1007a0b22250c01125890b26068912901e63fec1648493a592455a164c65904ca18c49f79179293a35ea141c0f71eba0b2413b807125520a0a164c0f71eba193c06a803122ea44a416492f901da220425091570926458443f80f31ff5128601891752252096432d864f1c7e390420c80730ce645ec17084a10b5e1a0c32a862d22f2254c8bf45afa26e44a40189175214243640bf93c514de45fc9d881ae89430a04c5b4283a7be455c33a81e8806300c482b828322ae21dc07b8f5c850700c482b828304664582141c031045d08ce37281e9894245ea018c03100da07a2018c661223600c414281e99eba06de119810322c100c6330911b006245aca78912900aa462c3a69183013244dc04e8f5d04aa16bc1e68a4c82b706dc89b4031a5d6455c330911b0cce3d74a78912904ae42840c5803100ba1564b47881d085e436428a808d0f4203b46f8917b04ae017404687a101da4f4c163940d03d607a4370805502b60a0c0da949082b703b49e982c7297a5fdc1d293f32dc6056a333c055050a5c0a330c0d1225219848b094fb1ff603f47ae827f00925c0a330c0d12252040c7ae827f29350a1e14391368b5f063c0c4916b280e4282173c199214108b62bd8db0841f0aa48bc40d18cce3d74107915710ee45d432d8631049a0344442905681a3199c7ae820f22ae03448a38877009201cc103822d2e06363414540d181a216bc8b040d181a2415c107915705ce549c8bd42e781a2415c3338f5d049a198493a82e71ff6010ca4a8edf22e949d610791570cce3d74039843524fd16be06890570082199c7ae820f22ae0934a72944122ea45ec2d781f70fb24bb407688832026506c86c8439299e45aa2d7c2a105520a9c8bc8ffb08fa4e9a068c20f22ae199c7ae8073040e08b403192751ff6010ca20917b25d645d42d780d122d549fe9759174a4eb018c3338f5d041e455c12694d70fb203b49dc926fa88245ea333d26f0cce45d2937d26f228e18f402e865b087a239c45f810322f245ec938c6e322c149be02e820f22ae0934333917524de4ee497c917b2a4e415a937c0330fce4bb4a858d7b103f3fec9f791788f6753948ab4667841e18de8ab853181ee539482b42878e9a45aa107c81f050e083c7ae842b084a45848a38233a9f603f47fd420f850e207c333806b049a083c8a38041084245ac9cc913704661f9c97694e30a531d1c8bf423384665144a6882c720ae4364036942d29b5083e40f8641050e012420184db049a083c8b0842722d6536c9cc93b1280e436489b917f214200f4084817f0f65083e40f806b049a083a143c81f00d609349388f5d0c6e45841439147041f598ca7d91791ff6083c93787d8850f207c9388f5d080e09342948531226e0a1c0cf809aa4e3040c8b08033103e093493887d91af6) (ReplayFast.packedGroup 6 0x446c031c0d1225219ec079939720ad00fe6b481f0806b00cc8ba803f1eba09c4034888101da00d48ab803f1eba00cc8ba80f720ae549c9cb917b0cf607e4894403580c6000c8a3803f1eba00d401991751c7a19646e092cb22d6220c44092ab267240646b1966f089a172426588050e9620b48c1917f0ec203f4ae44063a26e000c8a3803f1eba00cc8ba8e3d00d2222403191570f4a08d486c84170ead01a60019147006645d4317937d0d0e01748ab40639b8208f202ec03322ea196c02a403f811a00fc894807100d2502c850806300ba455c01991750006451c965888325564e348bf874b226e54a48c1406980c600cc8ba805d22ae196401f91290006451c13b827b223644dc03492cb29464972034c27722364364034803322ea1964001914711ce01043178e3d2596220c44092ab25da4ce49f58dad2a160de42088455089a132c7fd82a10b924e9c1178932811b018c019917500ba455c32c803f2252000c8a3916b011a09dc13d911b226e52e496590a11106220448d933924c502368b58063006645d402e91570cb2000c8a38e8f0a264f948504063806645d403182652235018e125805d007e44a4038803322ea000c023826f02b644dc8b583d9294e13f4166850f046e154c690405f84ca056c023911a80bb015401fc03322ea096401f9179006645d400191470c5e01748ab967322f649c401991750cb6000c8a3862f296e220427d88131ff5017602f805d20ad017e0019147006645d43178063117e49ba02ec07301a2446c023803322ea000c8a3862f2a4e45ec45f941b00ce220c86c92ab299e45aca3482e7012900fe068911b008e07fc01991750cb6000c8a3862f0d0a220c44092ab01da0b147fd803f22ae62dc140913725f2509c82b90d90096536c850881122d500fe0019147006645d432d862f0d0a220c95582c51ff6204c440403983423a02019c03322520b24046916b0e9a01747ae808d22d6534c86c805f214204240019147007e00e489b817f08fe14a202fc03900be00cc89494ef226e09545f2408d8ab201747ae88770072023403782cd0aa63392046c05d1eba011c02f80968073017c02e8f5d0006451c01c916b084221dc8ab405f80ba3d740198283225100e602e8f5d0072446c023805f22ae01cc33699110131017e02e8f5d0072446c0238003228e107c8b086e52e0606da02ec0332252095c02f91370006451c0199129011a03fc850818b00ba22b424840ff80be44dc019912929de0b22046c28700bf00cc894805d0006451c01a8e3d04b600e488d805f01fe1f9c3f592ab0f4a208ca6a808d22d605ec0c481832142436408593f50fc6455c8bf93530c7217241f993db089a1374492405f8006017c8a340ff8c6e00cc894825b279900e613980338006451c019827f1eba00e402fc4250c6d00e601c90a10006451c0198279223609fc7ae803504fa44dc100805f22ae03f47fd81e90f464bb410e80ff22f2458437088ce83d303dc24c81f681ff000c8a3803304f2446c13f8f5d006a09f489b821d24e5017e019827f0a623d7201cc003228e00cc13f8f5d04fa44dc13c911b049600e43f087a501ee415c3d984251a7900ce07f911b297e3d7400191470066428407b826320ae53948ab842500be16942ce8491226d03fea5f8f5d01ee464c82b403984ce03ba019c66f00665cec7ae40338072020c019911b29e201dc6d740338066436401c916101fe08cc89b40ff8006451c21b84990f464aac4ad91790dc245ec24a8003228e256c8bc86e124d645ea019c0330a2a19bc03d80ff256e455a07fc07b29e2446c98391370006451c01c9161086e080402f80ff045a415a0dbc1e920ad00e601c916b0e8e45fc37385488073124c7ae80330a2a4de410082cd036e415c07e8038892700cc28a891328a645ac28982cc806700cc2498003228e4c1c86c84f7102e4b7c3a6874922d645fc21d818509c615c227bc003228e1d343a4916b275645fa249c4fd1eb912463a4917e8467000c8a3843700824c1c86c874d23061d248b585e722fe061494c422d81f24582019d4bf006636bc0199057036f08cc2494033a97e3d7489b8003228e01dc12294f122f609b488d803322c25394373915722f2109402f865f1aea4cec2084033848a45ec2488492800706dc7ae803322ea000c4879128800708b4001803322ea501c8b581b71eba13dc28982cd0aa6034488d94ef226e09545f544f7806645d40db8f5d05070a14164422d836e3d7443b803322e906de01981b722e9083e029946683ef436402590568073012c7fd40338006014ca2b917f0c5a07dc116828300723d74107911b0066538c976888309ee56cc8bc865522f614e49be84f88a7310c427ccd9d22ad13de107911b045a000ca2b917f03ee00e47ae803329c64bb444187df11460c4426d84ff0f2a11148b5420f8006515c116833b0cfa540427f875480730a0c001805300e200e488d864f2a0209dc114813d013100e627b916b050608b40fb800328ae45fc31684f90006515c8bf831129c6083401c8ffb27de083a27cd2ed110621ec24944f78006515c8bf822d03ee18b402984ff26365404ad98455223645e41548311041a1f749768891110659243584283a252000c14184ff2a020b26068911a850708b419d867d0006515c3aa422d83ee000ca2b917f0c5a)))) (q (q (ReplayFast.packedGroup 6 0x275255ec3e307be0f840dd87f51076036c2524a55a7ba1c4a503c9530bfd271640d8953140d15ce40d857312a62714503c5ff095e27aa4e2c9c52c024b0405583dd0f02281c49c8929096211aa503c3dd07c60f840dd85d30fee21644628833263e1194258896893ef1e0431149efaffe236a4d8c81b0ae612fc4f583b31362079446d49b18aca021c4d849eb928e279e1d881e493631e044d889e72f4226ea4f3c78107660f8c2e78e510fae203cbff8623125d26c61ee83df1d8e3aac4998d769307203c308481b8bb215cc2d989530bf515ce2b98983103515561d487c9017648fc0608554930715cc4c1895308aa36044f387811361279e1ee83df23ea48444f1c3ff07fa0044a6249df87ba0f8cadb8711268527561ee83df010e26f67aa913f126645324c1c5731306206c2ae856b0bb2254c6c085fb0b2e268c46b89212c66059c4dbd3910a9e1cdc9cb481b92a636042ff8915095e206a4c1c57313ca254c4d18d81123915ce4c189b70ae624fc4f283b3137915ce4e283e107c627540dd85d3100a20b42db89530bc60f742ff956b095e119405587c913be15742af857293bf5ee44b949d58b6e24e42ae956b128127164e289d513b3268c49c49d583720f8c1f085d3100a1f04b8f49c587c60f8448081bb1383174c3fa87cf2ffd26f625f81e581b607924dbc98312a61e048b6498393da251c4c189b19346248a4c1ca0513da16dc4c1855d2ad6282a4c1c1bb140a27b41ee83e307c217442588805105a210423284eb09da02ac38881171ede26924a9c98312a6160c50289ed0afa15642c488fd08aa0f741f183e1097e258c4a78829105e210c231876109d524b61d783b1125926a6342950e934712fc40d49958daa187a4c8d3c722e2523c98b49838b1215f42ac896b130623940e589ba9307175cafb897985e624b24b5c3c5278e523c07f496387ba0f7c043844692a7160c4a9495ba99613b24a9c57d0f0211544a7c3dd07be456448d914892670124492c0730129072e2e688130396643248dd25107fd244e06f81e491d716dc1d487c9002e48fa3f9c3dd07c6047c3f9977691cf12d440d484b8d0a212c29748cfa63e1abc45fc8c3106611a245bc84309d922c64a39853124522b62da8098911317642db85fc90370f741f0881b2e3d07961ef83e10ba24b340f248878f36128a442c3df07c212d4252487ba9e6119240fc5cd03760f8c1f0855f0fea207a42bc3b110a706ec1f183e10b261f5c0f148518fa21e644094823af8a078c1d889dc903f212c40945f98b6e17e22b9c781076206ec1f183e10fea15cc46687cf30c656e22b9c1bb07c60f843fa85730c1e182c466872d1d6503d60dd83e307c2164c3eb87cb03ca03d40e6481daa7e216240bd56d10b5204e1f183df02ae14ba3f1c4af0bfd1f762ee95908fb302141a081968f67086434982908f4b10440fa47a38cb229c2158d66102860e9ca8c82b1065d1e863d091f9084a48623d0c43d086247823cac5bb04c21442379d1cf15791b6e1f2869da54e401a34ac2152e711a1e3bf83e48d0b0f841f187f48b1b15a4adb95c1118a163441a8fce8ceb11340f287cf0fa620bc3d6879b08ca041421284a48ccf44b489a8423225d198603c92608cbf18b4b64447788ee62f232cc3b7097639aa32ac6bd253918e6290851d21c118de1d481d88c4f16241c345738ae6215c4584607a1c2439c28e90e48b5f16bc3038a2302462a9a303c11d02422caa2d7cb071506047c66145a5a7726104a07404b84ca4bd40254571862a15c22cec6f5290d15c69a88210809709941084017802e012a2aac0171cb5152600b8e908a0f005c2834019802e006229cc0171add14c600b8df88a53005c52a4513802e281a27ec0172cf513ee00b89f689f3005c4f744f7802e27aa24cc01713cd125600b89e28927005c36d4491802e277a23fc01713b1104600b89d487e7005c4e24379802e2702173c01713790b2600b89b6858b005c4d842b3802e2652143c01713210a0e00b898284e7005c4bc426f802e25aa130c01712c5094e00b89a2847b005c34a4235802e189a015c017005508ce159822680cf019c9e8422f889a447a100c6a72e1107fe2ca81f0803f366412b826320b5005e130801705f626a200bc94f0402005c00f81ff1dba1a5c778422d8dce0af210ec5b72be507e6353860283ef46340fb91bd04a23eea0fbc26b04a63dc20f4d60f1c02489c21e8fac836f17542be8e9282b7560cadb40ff8bb23fa4b3f40ed82ae3542068d34d0b6102662ec808d898a17f2034c2192a65018e82c8ed11ff9014696a80510a1d017e7af825722550176ad3942b0ee90156377869d0de100d610f820480670a3c023828a8007015401991750006451c01a843d1eba108c8ab80730872017c8b54055806645d40019147006a108c8ab805d0c5e222c01991750006451c01a843d1eba108c8ab80552236510421c916b00c614f486c9013225219ec2c84063806645d40019147006a10f47ae842328aa455a02ac069226e00d40019147006645d4211915700ba10e48b5843d1eba018c0d081a721b2428499787d901da534402a4063806a000c8a3803322ea108c8ab843d1eba01ccba48ffb006645d40019147006a108c031915680d300cc8ba8003228e00d421e8f5d0846455c039843922d606a4ba48ffb2b02) (q (ReplayFast.packedGroup 6 0x207449c88270abe5614476481d8132079425889130aba2074413c4b1122602641ef83e125d20f54793481d928e204e1ed89110ef107964898099102620740dc81e5135e157443d81531e4e24c20f2c9af103a0ee440985cb013206e434287cf1cc2079442088270962244c1ee83e307be1574223887b09da020c0a9811711ca0d6c0d5481d9026172c04c8851103a24542ae885903ba235c42dc4c5325d216648a891307c2240442d92e9109e03543cd911e903b21442da881312260264c29881d127215744a7481d896206ec40e48519026244c04c885113c224642ae85b730a6253a428c8130b96244c04c83dd07c621440dd8859105a20c4424884510b616dcc29945f1272045c2ae84ec90b7244c04c83e307be2454480855d1fbe3c9a42cc4b112260f741f0846308ca1abc055953d120a60444804851902612c448983dd07c20794416846308ca1a9c35780ab2a7a24141d0881fa95a603a409c9130fc6204c49088510fc6244cc298941037616dca2f81172a7a02ac258809907ba0f8c1f0885b10b2211441984ed08ca156491189f4902712c448987e307be0f840dc85cf0d0a20ec25284a301aa1b0c366898b07764afcab444b1895e1f8c25889e9102627b44c687e313d2172c2ff85590b6e2454c97892290271f8c25889e9095e17fc2ac89130ef2501439185b7122a06e42e48812896312bc04c87e3096217f4a0285d9123a282c40f8946923b12bc258898d1239253e489809907ba0f8c4a7498d8bfa17642df85ff0ab2244c04c83dd07c664bc49188d7129f517c08b84ed10820794499c1bb1261235e48088d7037624ca491c09907ba0f8c1f081b910b62114276811f11c924763f189ba896312bc2ff8559124616dc2da891d095e17fc2ac8913129e172425889fb12c71de43918812903f207cc9788fc929f1f8c25889f4924716dc2da891d095e173c48980990fc60f741f183e110b62114276892302a63c9c4a78921120264bc0ab88d6929f02641f183dd07c2216c42284ed023e64bc472492381321f8c43d8921325e047c47b491d837212c448c49118d861c8c45843d582a603546dd41e587c60f842e58804813302641ea89cf0b060f5404c81e513ba3bcc4e743d583ca0f544dc957312462444ac288fc922306e44f687e314161594aae85bf0bb224cc4a348b187c60f7c1f085c9094658bc296481387c60f7c4d443d583ca0e8c4888813140a1de41df84ef0e8a0f52409d2e7074616dc0e283df07c2160c27785fb0bfe22c447e89ed0b7e12bc2b28813109e1e6c25280df2ad22632414c5f30b6e517ca9e81bd0eb620a41ed49118b6e517ca9e81bd03ca1f8c50589ff0eb6175c1ed940509de20a692684f483cb20a404c81e5139e244404c87e313a6172c4e383e1123a24d40dd80db129e447a48ec5831b01079641481e50bb2614caae891c83cb0794498494f8d0a20ea0f2c1e50bfe160c4dc41e5895e0792499c1570ae521463f185cb0ba62484c298940905320a4ac289129053244c0dc87e3105227fc4f288f5125a172c428893f1e4e054c2b948518b960ee44288e60905355742ec81b90fc60f741f183df07c224cc4a0893911b6172c04385650fea20a425c844692670f8c1f089c0922702644d5487b8b9615ca3f1c57d0fc5009e232802709d920761f183df07c2036c2e8881c8fc71f8c2ea809910f61f8c2ea85fb0132271c2db8911097e24ca43dce9313951f8e2ea8d7f0fc621ea443c88710b121ee871891307ba0f8443d8f172aaa22d41ee83df122a247446b80870ad626f243dc94f0b9e21ec0f2890090f70f741f183e1037202d443d494f924624ce1ee83e11169244e2ea85fb0b6a244c87189fa922717542fd85b50b6e24640dc955513e20f8c1f085cf0d0a164c3e787cb2ffe3a6c3f948f1a8f23a5a0f2c3b903c9212e4f892e711e11fce49e8f1711e115ce1f183df109503d63ad80f4839751dca93911681eb491cb0040998ae603d42ac809913c216242be858311e227d44f881cb0fe624f448c85d91112258c4a740998b6a026407a857d01ea162426289132ba62652489c7811266244c4d189e8932b27b425c89ea926715641f183e10b961e0448981bb03961fd43e789ee92270f7c49c88db010e12e490494551f5903d649980f52446244a4c3c5211d65244e2b989e111e227d448985b313e215744ca49138ae6278431389a3127903d62b989d501ea15cc49989c50baa15cc74989e1127a27ec1d895f7130e12e448949d58baa3a4c6bf891881eb15cc49989c50baa3a4c1d98391127a174c07a89e6938b175474988f1070e059c2cb85510a9e3f9ca2c4933926617642b98e931369258e2578963078a1e044fd49338ae624cc91189e0926705ec2b980870972279c49e84c51d2624cc2ea8565128124ce1ee83df126526c64f3893092c717244b149a3876212e40f2496387c60f7c1f0856512c6209c9568849094a5ba429749339f4247f449991e2932b0f741ef914d227e254e20a92db0c26004420048e7880219fa40dc07d25b115ce2b985d72bee239c40d857312a613ba496c92d0ad615944ff492d91ea157447b4909882a20fc4ca481b925a206c4d184bf03ca2402473c5730bae57dc4a98d811036268c17989089037239c48a457392a6206c2b989c5140e12bc2e78abd1272236c4ec89011362) (ReplayFast.packedGroup 6 0x1fcc49484c108d515ce93285950b2e24e43bf85c50ed20f8c1f081bb07721fd446687cf0ede1c8c2a88153104514e6499877f0b8a0f8c1f08805117656dc4cb452f896e17ba256c15d10a50d8e01388e50ada26ba04cc5dd099a16ec0de81ef24ae3764139837b283d009e013890d0132213c4dd836311ca1dfc2e283e307c252342c08e2886c726ec3bf85c507c60f842968363291a17b4436882b07ba0f7c29784ad310e24e2297c1170a5e0f741ef8e171c5213fcc4389e486c71dfc2e283dd07be17b4436882b0a720f8c2e2877f07c252341b1892706ce395c307860b0e5a22ac44785ed10d220bc43392ad07ba181430682f90d62221407988708a73621c4e3452f87ba0f8c6a385ec895b17741ee83df10320ef488180a103e214e4027913f0a7a44ea0e8c01703e1026648680270132270c0e884ad1412438c4eb44ad895a61b44e9452d87c60f840dd85c7291912b61f183df07c2176c39a90e32bee250c729897f0d8624d42e180df0376548c25641d1909e07442968941024a0bcc4c5452d8e6a15ccb3486c3097614b443392ad0a5d15ce0e882e5078625e2297c3df07c2170c251452d8f0a17c2276c4d502d604b4a2d44b18daa250a0e8c5c70ae505662e184a4804f24342968905004e074425885c102f60f741f081591396130427681bb0a5e17a4afe886912ce20bc1d495ed08c914be49a877f104e277439180d30d8622c2276c5c10d0a50e20acc5c1001a00241f186050c1a0f7c1f083910ae61e1417c887b10ce21a4956884924a614bc3b281590f6a223c35884c110b203cc25244b183a202644fc89d709620be44ba44b181324b0450084ed142212c425a89b089db02643c089df0dfa2682275c3dd07c222fcc2f41d183a2213a1eac4b508c90746013910325ce074427584bb0b820f8c1f083d5124224f21ead45f0b2a0f7c1f0881d077a0f5492b44eb8b82440c05583dd07c60f7c1f084c108ca20b44188849100a21146c781bb09d6054c3838711103a52ac49741d18b8202ac1ee83e307be0f844f884c108ca20b442488050a5e06ec0a98798804f0f741f183e1022e04cc09b813509da1f8c05581d1004e170440b89f10982119441688050376614c49f4817804e17041e48914804f026450089f9096a009a276c135026e02642768a011342275c4ef8781142212c440b44ed826e04d440f8133022e0f741f183e10b82240427689cf0f0a52341ff8e1689db17041ee83e307be13b44208843109221a4c428723104e13042f448278f0a1dfc49a8e5313b9207e04c89f9139627c448c899a8fc704dc08b80990fc627e44f885c1104e06ecc29893c8fc70e8c09a8137022e02641ee83e30fc628044d084ed0e22211446093550ece25d4353881e8fc74a842ca813707c60f842e084c112461f8c490c1bb1c411f8e2e0893f0fc62482491c3bd03e2066ca8e49219296251a48ec4eb26824d5248cc78513bd11a61ee83e10d5e11a441988c3263e0a7c3c289dc919f0f741f08935125224f43c288ce922712cc2f54817928a172450089a10376205a480c1bb0ae62402482c52d109e17044828919122515ce3c28572923306ec1f083e30fea21a4973887b0bd6130c4e34913920a43bc97388d7126a0be449448d7826e075c0ea88d6920b24142de8913127e490c0ea896f05f2273ca2f92a1024e02f427b888705da2622489c84f0b8216f4921949703aa244c48ac3dd122a205c3888e1724be38e248ac3dd07c6264ca2f811709da12ecc9949138f0a277c17c895e920b24144274911ae2a219a482c1bb0b8216f4a4b83e107c61fd4434887b1202517c4dc8117104d24064e788171325235eb00836d017a568427b802b06d6161c45bd71d03d9221e1e0841103d9205e1ee83e307c21c4440b482787ba0f8c1f0895a8a5b14b4472457387c60f840dd948c8a5b243428a884f0b8215cc29689ab07ba0f8c1f087850722523444388271c2e38a40bf84ff1b95221e1f183e11c0a0d9ca464799903a24fa296c15302ae1e642e0852d28ba24c242cc3dd07c213042f68e1108c914b61ef83e101aa12ec29685f08ae7213c42c890d110e15cc3ccd8530efe61b44a34573910e213c42c83df07c61704297879910d621ec2e083df126a1dfc2b989dd03963872443c84f07be0f8c2e0852f0f3221ac2f6487b8f0a17b242cc5c1037615ca428c26127f5213e04c89be8a930e8c1de8548904f02642c58e28903b0ef40ff945e90271e0c1e747e387ba0f8c88181170efe13b4a1485e88a5b20e425244b181a61b0c729872307c60f7c1f085c90a5a213c3cd94750959079620e91588133244c3f181e5103a02645058921104e1de41df88508133079404c89c2804f0f741f183e1004d026604c84b11026244a428c7452a39026640e81e501321564413855d13da13bc48a4827903a07943f18a0b09de248240ec1e51226026426d87e3103a27a450585d7077e209c2ac892d0bf657c4acf85b5133e0e844fa956112e5209e40e81e50fc6282c428809907ba0f8c45b882690a3244c04c87e3023e048c47b95f1133d209e413881d0fc6244c0f28a0b07b61b0c258883b07be0f8425385d101aa51dc4a04827903a1f8c48981e514160f6c36181b909620f8c1ef83e1110d20760f2881d104e270c2e681b912c6244a413c0990aba26ba40ec9130132))) (q (ReplayFast.packedGroup 6 0xf8c1f081510b860744402948d10ce15646cb823713f507464278151069a170c50282e7000a213c0dc83e307c20744402948d1176139ca24415182a24f1c0f28e52846f00141ce82e7109e06e41f183e1100a07443e088671176045ca1785ef28921d9405584af0e0e1a9cad8415182a224c20f2c2e707be07920a8c2e7109e14b41ee884f0b8e0b9c00281b907c60f841c5839d0b261fdc34287d70f96231443481cd28921d942f780ab2d66054435384af13e256d4afb82368717213c2e382e7000a06e41f183e10fee23141c595bb08bd0e2e42785c70715117e002839d000a06e41f083e3109e171c3fb88c505ce5664002884f0b8e0f841f181b90b261f2c0e680ab0ab263d4173868510d217bc25787f7118a4c04b4d8005109e171c1f083e30372164c3e581cd05ce1a1443485ef08be26d21eec84f0b8e0d34173800503720f8c1f0839d03a2164c3fb86850a5a045c3e588c510d215640e694490eca17bc05596b30e0e054435384af13f656c4502438b822e07421b1c8691b2d0d3642785c505ce00141f183e12c7221a41b185ee85cf0b9c4e1877f109d0b9e173884f1356438c4dd838b0ac60d321c5c005109e0f841f181b921c626ec2e0880510ce17ac1b1c4b7135d0d36ac288e485cf1e144274237a8962622109c58706aa371cb96871d0c9e1d4c3ac82c51d721a5c368918525a907d639b87310469074600281b907c60f8447841cf877a17740e888188397075405e802709ee22da04cc1cf0282026400b82e700f21f72074c5dd04e607d2061d0210c45001642780051219009e05e80c3005500260eb836b2c59001601380e9000a072c00482130ad2158c50290e313fd084e47e88f521c6156c47b40098396183c305821311fa23a447a855b11ee1cd44ab88db0b8e000c39487bb0011084e2b48563140a273c4ff87350426394c49f42138f0a0f8c1f081bb0b8e0ec440288531012061cc6541cb83961e1410988e90ada271a109c21330da23f20e5c1cb11ca084e2b6856313da438c4dd41cb8ab2084c11b88fd039623dc2b088ec846f15642b6856313da27a40e5c5df0e6a13340e5854c84274d1c1f183e10426251c47e89dd134a06ec2e383b1100a43a2109d347046e3b6410981530ada236c47485c310ad08de1f183e1069a06ec2e38805101208dc472434d91b6158c4a042378ac6274c8cd899e84273b640a985c3138e215c49c400d8b8e1e141d89900800b001401380e9001a4d1c4dc400d801a11541098707046e28144a589cf0f0a11a211bc3dd07c24b049739601015608dc4618833069908de704935512cd084e006855904264b0497381372c025bdc28780ab20c20e2c3c284eb0d5e4e1c4af421388aa0f74502899d1296273c3c29149080a4c6c9c34005804e03a426d800506c6270c1f183e10bb637544a58735126a06ec2e387f50f9e1df4a25897e800b009c2b38785000a045c09a899707ba0f8c38895b7268213c2002c02701d200343c283910ace136c22a83dd07c6182c1f080051176230c419821308d238e48a28237100a10142f2911923e21192234c46908d7192c1fe446987ba452211bc3dd228a4c248b942138ace0f741f183e10e22139c6e588050bca119405595e1132d001626d8455000a182c302931f0ec656dc38384e7046e1014847821325da220c340930921350d362608464801b0d34234834d08d6003425689ff0ac2279229cc6d1058912b63c283910ab20f8c1f08dd5127e06ec2e387f5100a202c45d873531961d8c19d97f0801b159c2ad89e9069a11ac3c2855b0c1e182c6ea873500061ca445994010b8605ec1f183e1001224f4a4b892f2b6e22ec49988048013003400483b1095911ae1b184691baa11ac2e390e3126911ae6ea85db07ba0f8c1f090e3139e272c49a85bd292e06ec4c988050e6a1c4442084f1022e61fc91f4469940a159c4f6436386c6252c505855b14090d3697381d72c020dcc1a689dd1396491c1c5c9d30ac2271a1a6c1d7071604dc2ac83e307c21e141a681bb0b8e0ec4429880502a62024c5d81ae869b580405581d706d64b9c960834d2c5a251c07a88ce869b170c3c281370ab211a40eb836b2c024b041a681d5017a0fe423589411416177c27b81f088d715844f68379127111a61ee83e307c2385c287880523210d361ee89fb127a51dc9b6804f229103a601380e9069a158c2ad846b0a7211a44f8884b2582272c17c896c88d30d3429c85610ed215cc96092e72c0202ac23489688ae70d342b0855b13c914e62b188e488d70d342b0855b0ac614e423588ec8a730d342b0924305f225a2235c9e525ce271a1a6c77f0b8a0f8c1f0853913a611ac1a692a307ba385c23c857288d714e44e985c507ba0f8c1f089f509821a1c4338869100a20bc70b846b08ca23dc05592e72636440a29cc46b0a7227fc2b389e88ae712ec711453991ee4b0417c897288d715b44f4436393a6156c4e7434d900a219c46f40e986c61dfc07481d72dee0e2c38387631e022312074c3630efe1714013855913720d340b3962d2c660dac1d683c108d601e407480a103b2165c9c887230ede3c04468446b8efe17141f183df07c2154c391876f119a38743fa434d8ace05ec3bf85c50ab214e409a94c1292e57840558573069a06bc0da815302d2010c01580bb08d60ee4429446b87ba) (q (ReplayFast.packedGroup 6 0x13be0028790890f0bcc17c8c2284930bcc64d4243952618141248cdb162e13bc12188ad098a3fa424388a1102e1f0492787731715149e33086ee8487181458b84ef115a090c3058c412d72149a121c4c5115a16d41d082432f061de43a29944848703ac1d086bd0dda1bc40b986690d2e1b7c20a824301361a8c91c808131620af406280bf2ff25404181802a89df181458b86551fd2228427785291a5e33245d19839251d13be3028b170caa5da405a87c109de493c5c58fe90ee75ffc67d46558caa33b2294c3bd09de603c2944655aed202d43e0924f09de149c5c544ef8bb20ef46da980f2aba033c0a584ef1fb514a60598c5a8a4f17449908c7e89df047408f8ccc89531c443b3448791420eec1d086bd052a1954c0a97fb0de10da63a2809c85ff02d425f856b0a4d0a8e1e081bf0d7a0e9414a955129865a1c71d80c5050e5bcc10142498c0a14a4124953d09de02ac20d80eb1716036c0b9903f28da33ec04384b9050b5a7ca9b8104849314a43028b9704920a147f48d19077259e43ea88d10fa61e6c3d687cf01b6422c626839b0ba613140dd85b71a06021c25c82f7020a0a8c5fb80ab054e0da488882ff0d2e5c6437886c30dae1dcc254826f0e46112c9ae9501090d0a163028249098a14a45cb80eb19160364681808709723c7c04d8729189a1af441882850de109262948b970c0a342c1248fe91a320ee42e9881f10ae036c25a844d2cf21f3c3e9882f0f36606c25286c30ed61bbc37697191a061a9c04d808708c63eac21087411f41215e7f48d190ba60ee468585b7095e340c06d8675015602dc31b8c4c903f2e5c7f48d190772342c40f80db096a1134abb86c32e32340c04d80871f59207e7f48d190ba60ee468584af1a06036cb789679103e19d462687cf01560ea4929927d2cc21a9c81a8cba8493342c2948b97037618142db81bd1916036442b80eb2896174417684b5089a1f3c3e982f1189a36dc3fa879b0992606c25286c3065a1f9430f86ed0bae417c35a85b11b22092242bcc8b076a03642db84af05da340c62685d10cea213e0558636903f340c6858d1107de45243f1d50d26364c92294c6050b6e1764c2987e3078207cc75881f101c223ac2948c4d1976222425784c52aba342c68880b7089a1c44aa347e38c0a614c2ec85b71916222425784c51a06342c22682ed189a18dc055896b1a32613c41d882f2aba11941f78d108c0b33e454987e30c0a207c17c884b18821e14413812511be21cc407884f10a70ecc67d484f8f0a188c657484b85e631fa410c3af1949207e40f8cda88cf1abc05b88c3118a20cc41a882108cd128e364876d0cc6128a413c29507520f040df95512d0e5dcc14382e30406038c07088272de5212620897bc907b04943064831818e5c9a413c59b0a511f8e40f86050fc62a7c5148827156a0bcc0928a78904f1e1417c8a6905e629e446f886910e65f8c40783a50c225fbc54247e3903e181441387e3024a4f1c1e285df291e59fa3f1c60d162e20f43f1883111be21a43e197e3251e0e9466948319cc6237c43497e3074a32ba3f1c60d2c6a20c446f928f0fc621a241ec60d107a0bcc17d8ca517a217147318c73042a60f4466880b10d236543088e871f9e1c8c19d8559193e211634b92fe907b183468c8659191520c63e188690bda15b46814827904e0494414c7290d09209e30688272c523102413cb2305f22bc240fc81f19f12096c27883d2af1208ebf19008903f1814c298a9309760ef43f68b170b8632bc6fa856d19c920763bf8658902f585c9478c328fef376cb0346058c0a33e23f9d7170c4518165c58e270c0a336a3f1d70f19751eee34b96208f6b1c1c3538e4918e51e6641280f302026262394c2f931391a1661182f3189918363bf87851a31181667c86050c1a1a061dd86d93252500c04e836f2b460b7c1ac92c68c1b18343028681156a1a1420d8a288d0b1dfc1dc97f514d2640cb0b468188361a1467d460d8c0a290430683bb0db261ccc94940316ba106c04e836f073e2b2470395a305be354c5bf80b301ce4d14b4e811d002649247ed460fafc621a2306d59308361e62302c60530e6183453c82ed14d11836302986d30e6182cc399403073e18341768aff18e612ec75a8c948c1b2bc46118c3305124f5c94746058e52183c340860d0c091e66c878a4115922eb45ae877f2c5615b45cf47298d021ca453c8ab50efe00a2394c6810d0a329459d82890f9e1f0c947956f19a51a161dc877f2ade640c58b928f195d1a065b7809d06b20bc45a4464f9d2a0a22307cc7f0c1e0bc45f5460f874660ec67d460d8efe1714306924f0faa219c46886870bde578c25784c30d861bb435e8d1c8c1b5a1463f460b96ba0bb45b7460598820bb463f44efaaca54f42db81bd0eb6175c1ed8779280a13bc92688292bba16c22f2c3c11d6207c40b084108ae71b34259957a8a5b1ccc30f44eb8d2e1a543ab44ad81be40fa234c5c50966117e226944b01be1b34abf43e38b6e189a1f0c21530790f7e2c18e9282eb04440ba4201924e0804988417580f605d21eec28705c50e2e259834d8d9a3a12173c29507861b6470c928d1aa61c0433c82b324f908de98f92a51b2d088e9538d9683cb03ac82c40518446552c02841d18f8222ec72c969a82a3134c11a4005869a0b9c002884f0372) (ReplayFast.packedGroup 6 0x1be4c138313065a178c0bd82490ce20accbc384c501d6216436f8615080220543c08c8b21ea2e5a40ad6eb210e420c40a906a84931a5cb8c86e9098a1a9cbac80b50492342a3e8c35d0b121a5c3ac87570df21ccc1f982b309f21b4437447bb8b123b341f944eb89d62fdc1798bd089d70bec1788c8a88cb34641798ca487e70d7434b875709d61d6437c981f2e710cb659182f315fd0c4e2c48e9d065a360423241018b8e0ee4c81942f020203ccc7341cb90be072c1f9831319b60be45788b5d0fa2318a189c1cb07e6027c41e8cdb07220bec1898b3918262eac37e83b119a259e4b9287cf249e34b440486bd118e1e043dd8d36918f0e44bf7964c86270bec3c290bb0f0a2b245a488df10d21f0c92997e3247a38241d28b7f06ba0c4c89c483d907a345c6458b23172e0bc406c828917ee1f3c92788670b8e1f0c07584bb285e17ac05598b90d2e340ca2a9053085a413241ec2f315fe328c5b787d18f0a1e621f9c1cb07e6336c17c8b5d1c4e318a394c82f2ca50fce67c8cdb05f60ea41f9908b037a072c3c282e70dee643c5f584bb0bde219c43487d124a61b0c375d85f0d0b1a9c34b8539898e1baa173c2950eb60f0c173838887e71ca434281cb07e60bcc6518e2716dd0fce0e5809f1a2e322c5cb82f10b8e0a245fb924f10ce0fcc306835d0d2e12ec2f585590eae1be439997390566086429c86e88a0f0acc37443f39a2e2e5c2e39243311617ba0e5c09f07e6141c0e588c705f22bc46318971107a049463283b30d0e12ec46f931310ce21a436486c51192494c6ca8e0930be1bd43c8c6330f21231e68b8c4d164620f4b1441cb8396049467c883d118e2c5a467c8df10d221ccbf78982918f208c1c888df10d221cc4078853079e5fbc6574823874a208a0e5cd17164620f446f88690f865da40e545078e521a1446382f305f62bfc6518bd10f0a141c65288df10d221ccc1e880f042a1844bf78c728a0f1e1428348c79a2e322c1788bf7118e346430686588d0f5da49538686918f0de41ae8697113a6122283c8df10d260f410c837887e7027c28383f305f2345c41e96f10397072c68543f3813e141c3da83f305f6318c4b88bbf107a12ec46f886710d223249298e0930be18cc353812518ca63ac6ca86c30d921b1437a85290d2e22343758d5d27f11ed61e08295075222fc01f8887082213dcbb59256807f0584093803e87e7345c626908b07e6342a283c09f0e52231c17982fb1946308c5e8878524864b042838c9b193e3294343886924a63824c2f95b70f69231e394809f1a2e322c62682f124862fdc68585071a321834412450787520f142ef9477278e5eacb3f975502c2074c44e80a50a0e066c0cc8efd051d2306b03875890eb0e540e6484f809206d241dcebd26b520863538d28903f0e74b9244658b6e20842c485ff01d6131443a8781194a34bc5d682ed103e213c342432d8b6e322c2c486270bfe17ec6818859095e13142df832d1a16606c22682ed1076313441792c10c6e344405583ef08c904ee09d81ae90430ecc41048bf875261e23c8c79127f122de1ad973c91674a14adb48b187421e2e1ad935689df13bc3c548918db20f0c14a8d532985223e34886e883970f04092883d2c6a12ec46f886924a6223c6269627322a2c8c3839497197656dc6888587026e58049c784d10395223e92987c30782422c35e82a3164660f4bf18cbb1d2e512415a836d3056045c3838d110b0e5df4ad0941307f20fec20884cf050e4aea442c5ef254a4c7a1f9c125107a34641f288690f86494cbb4931f164631341d483f303ae32ecadb8d1090eb216482c48618f86492a42fd585013d217634b9847284a1d5a42cc0db01ba2dba42bd77f2ed1212e35e97868ee75a143e9879b309d06463619718813f2a4c04f824305f2310204fc09f04860e4430281911fd2490c3b987811676131435e92230de215642c18d270d2e34cc0438c15068638523e8d24f119221d4b3c8bac8ee71814121809f03223fa492187730d861f4458b8b8b19f63a9caf147d18486181404f81911fd2214c92182a3162e3b6c65747738c0a064426290c6894718cc38988a30c15065e043972e8323027c121860503223fa437b84a30f0234bc5d68197167602d440f4197975a34bc37b83a901b6174422684b52cf21f3c3e987d1105e1e6c3df84a5103e349c055808724fa64c41e686a7022e118c21081968947090c0c88605013e212c7f486f71c860bec58b84a317160dacbf187cf0ee5212e7f48ced07521bdc5c597151176617c353927d0156207c2e98ce50f8b036c3e2481f9a4e036c2e887c5896a19d237bc3b307622eb235ac6f505931cb4431860a8323027c1218605037e17641e085551fd21ad43c08d2f16765c7c05a84b50f8e1f143d688330f7e572435383cd05f6305434b86e90da60b246938cd3010e047408296e903211ad60df83c10aaa0bec7f48b1710a6128e14a8edb19f6128c6648c0709bb0e94aa882c92d0e1a5c35a82828947173c76d81b92e3e02d422684b50f821f1c3e5860311924ab44028833118e1ab425195b90dee1194a24872d09ba29522aac5b70aa91e464488790813f212c1214005800a027a40bc0052b29003e002800e8f1300143c4400b800a002a3c8c00510b91e2e00288608cab00149f1460b800a217a294c0050f15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac92b9819018a23f404d82bf2a021e3c47bc98910bf1a3437296b08f1f052c2d78917213a424c7ed878f1d091fae2ac85f110e6203c2c085e3098e1af44ab89291d0a1b0c17d86e90d2e251a2a0d501057d12164b385e3000e131c35e89570fd6121442f89a31342150449798032625217e24286bd12ae26d42a0885e890b059c35e85dd07824c8c3dc9319090a03143d245418d221a342a086e5272246140a8485f8dd20fcc3618e8512691fae4b3814b22da1fac85145a78ace2a42242cd35057d001e4b3848512ce001c42f8967000e58b42d3485f92ae26841d683c12626217c361897f2889169e54e898c800f259c00384858b02262a003c967136258cc6b887b909aa259c4ab89b502ce05ec0ee97a93232053c24285670be221cc40788f703625c0c12582f3000e1c8c6fb8c82890b169c2cb89790d7a25d4c6c848491ef23dc4ce4975b25625d24bfc6bd06ee0dac34b8691091239d24bcc9ab12f20e342e2899f0bde204c4bf97ef10d126d60b389170b8a0ecc74285ef05e61b0c43388c90ede1c8c2a992c918f20f0494649b18296263484b87eb8b5e159c2b68a908f73059c2ee89b6800f43dc28a92210aa64b2400391b30f721fac03349af8c3a184c39b87210e9d26ae1798c709317052c8b1898b214526962e289a4918f15e44638901124617142f788690f862c3cbb48e971536047465b49239a0e2a8c65f8b270ada36ca463c8c70b8a248c26185ef10d221cc3e1880f12fe5c7c30882f32fde31ba4bfd92b05e624b634b82fb159d248e49182f33119248e2e285ef10d20bcc3e18a7315f24a3c63648c7b23225fc491892d118e0e441e748c7901620343e188350be215b45578a89200e28b2080c7cf249e2024463400d93560034c15810116f10036583800d158526ae5958101173926a66879769164d26962f7892f1ca9268e6808b1d305632d24d0cd15197e60ac59348f7867623da4cfc5c5101a20d42f783e509862ca41ce90751a3526761ae893493372ddc5ca858d1471265e5d48b810b1a290a244c0c5303212224cac4c30ace15b455980d7147d264e5ce8569147526360a5909922b6262e26185ae931326244c584231b91262e8a7843d1ea1262689d914108623d3a4c1c1c12f4d25fe68382f3192d25e668a897585e63282333cdd30092199a482c905017e00aa4b9d5012b660b0a4b8c75b052a408a4b7c3a90626257409981da92db037cb0d496b8b8e625a4b4d243098d259e2f1924312c712ec4afc4c722c51a8635080a708a5256e1798a76929f0854922494785e6291c5e7858d1789251618982c08d7f1afca5949418b2e531a49fc4b331311afead496f684430884b6996e08d6f1afc35b8234920b241401540818136020249ec6df0dd124e61d98e78926b0bec1798bd492670374647431d80020c72423d1e5117a211c8ea4931876624be1db8c76925b246454b4929b2322a5c31182f318e9248e26184c11a3d1e961e087a49243134c2a84919867e32ca2c6c1210b191e863d08e5e922b58f48c24911899a13e40fa890d87f248a2482c95d289d240626198c2842f0a5410b48fda592549c946485f8cb2217a47bc3b30722204a10bc3a9042d231605d8162801b56dc45d88c5249e20d4006416382d2058a189c0bb062523d685d8cde81af171cc7585ef3132002e433886901ae494c4648eb3249e48ec704985f0dea18cc00548f18b8e24442f7485f98d6322442f8c8691db3424adb8cb691d701a414348e990d2494cc2f8e0905e61a9c3838b451c922d8a472c56922d9236e04a94db00da07ba45ac3772eaa25720b5c5dd0782495c0f8816b0821217eadb92a507c9212e26685b91c9d20f63bf8b9882c7058c01548298efe290a2b9c3b501be15ca40ac163024e06ba3fbc95d07111f4605d80a90b3218da3ddc581117e58cc0b397611d124e4403c85970056028431b479f80f200aa3cec54f2a9a15423bbc3952e490a262e3879f05111bfe00e801102991bde16286d511fd1a2698687d8892f14a4440417582ea0b72232c0dd1b4d0cb6162992886270304015400f8f6e003a15ac6ff022613620e5c3b12e4906561a0819482bf3b4c36c83c30d2e58843bb872f0565027e04f81cb02be56144148313056a3fa42c4869706ba092437c87590eae1c6c14182870dde1314b2e873886270bec17b8c4c856b2efc17c8bf684931a5c1ae86f90eb21fdc3ab415f813e561412481cb013e0cb417d83910b123fa418986f708ca057c3448b49182a59e4b9287810f9e3fb460397e3098a1af415a849732711a262c4869706ba1d5c3918689098a212a344c6f707221a243ce97251a5d1e763c08ea71d651a2637b8bad1746173c3c0971f0f3a1dba0afcb3b15922b743c080db0d2e0d740af4465862616242db924304a61f242fd85ff015616fc2578671169230042328c068ce308e40479846862716242ec87b507823b3475885ff1d2607c407084af09ee13ac56e8c0d18020c4c60344eb8d2e0d74c13432d8396092404f8fe91a32173c2c4832d172e0ee4bff84eb0f9e2c8c3e1839d2e4a50bc68580ab098a1af434444eb8b12490c3e485ff1a1602ac2578d0308cb036c33a432d8b1217643da8ecd0bfe3a4c5918d11095e340c6858313889a0fbc45a4249813e072c27587d108ca1eec1ae85890d2e1d6438387570e46) (q (ReplayFast.packedGroup 6 0x154e1ad835901360d3c1d090e305321cdc4d7874f099a154c26386bd0c025f4a2a9c7370dde19cc80685530bba5e54c624299933e131c35e86e90dbe185414c82c1057a031411449bda2ca096489241f583ea13e43a949bba9d215324dcc1831e5105de0bb8f291e9a06347aa47038b561c0a4dbc7c324a6219c7e549b595ae2ff43438c029363070497249ab842a5b4c93b49a58e323be24d1cebd2e91268604297ac933f1bbc02a86de8aeb001c04e80072b0a0d64c2990e32b2615d249ec5690ada1dfc6914575933e1af4b5d9631106215d414c94ef0c2624f24cfc0eb0136178c4cec4c73189266e3bf8b72932f171c4a649958df235f24c9c77f192d262e3bf8aaa93071dfc60149678efe29624afcf1104b23c1a4a3ca7f152e39f4548492f97b2300c73e8bfe922f3c4c7dc490d898224162618ce091cb0b0432482ba8e0716a43818388815300ac18980a88fa30a5c3e844d389a61c0cb85823490f300449d18ed48d271a4cc2448718ace3492411c3b90eed118e22688712512118a3f5c77f1a1d122634b835d309111ee3bf8cbe800f11ec24480070f471dfc66f4689824215a434485ea88f712242ed95f712ae0b944a1892901d61e8c23d84bb125d11ee35e837706d6176c3ad86e51c5e0b0482980c508f611e4237904b1306108c21e8905209a01cc78a47a38bb657dc4ab80eb091224a42f184bb098e413a244c785000d0f862b68d82832f113406f8e0e800f065c1f08007074a1fac35e85b91c8a12244bf882324fa11e426fc4cd0af2520a244c7eb032e12240034197800e5d9448b84df0d7a001c1f0898b12fe177443c85810f46251c486819690f3001c1f0898b12ce239426f88790e46257a472c8e50f45259e64486591a29137e1f089671316137c5938d0f11be263695397689317255c4bfc0eb125241621b1d7e306c525e62ee81670f4925d670f8cd692c7212c75c495f8976269466f44df897617142f7886710d21f0c417865909bd1e8e3d18aa289bf322457b84df190d256e7e792a71d35251e64286591a0d24be075892e926b336466b83ef19a924be827892981b603745b34917aaa20a1c48b89238d7a4614374868d0469245ebb29551050e39c4488c6ef0dda1a34159490dae56253c1bb96e291ef1c6c3488758908b0d4c42248e9a2ca44fca5d914c90f34e4426981670aa6250435e83550ea61d5c38d868d25d608d4008918508061b9491c486f87fa192c89348239c86554437691630da61b5c07d89d105b6416238fc71f121901f6266854d00fa4ed23f5c5e312c512262ee81bf0af21c7426694130b7248a44378e450a0a24543f543e187c2122441180068f330ecc5c743e187c212243cc8007061623a446f43e18912237c43487c3314a02ac1f08295000e0e94b33816a87c3122446f88690f865c7c439880f071e001c1d2895732320f3c17982fb06760f8435e88608efb1c1c72443e187c22f32244c967091221e400389670546255c3be487992ce237c43492532176001c43c973130be1c1c3538e4905f62ada43cc0072eca259c46f886924a6255c3be82950782554414382e31dd25b9a3bec77d0cb22bd23bec2f316011dd62e1844d09661292379c0df313114de331887889bf06e42e180b5089a5db426f8870891342ec55f400d87662442003c4bb001a178c4b3800707e61dd424484c70b720fcc29b90bb0b8a17bc43492530f8615e48be86f28eeb58543ba85ef10d23a6492987c315821a1c8be85b917251dd665f8b2711be0e5c4348e730f8616e44d4448987e615e429b90bb0b8a17bc439880f10d21f0c74286c30de65c7cc52861101564ca407584892fde2dea379d92b05f61a5c55b4537a1762b2c1c888df10d21f0c739971f0b722e9a1f9c579099a176c39a8ed91cca49b42a6400d8976259c003800d0ab216041f99163124617c443492530f8614dc74286c321760bcc2f184c70d7a1bccc52923d015603f415f877524fa0dac94691b71ebd1dd65b1811d146514de85d899687e7259c2c0814b0bc639142ed873505ca390c4c5877521460dac1bb84c70dc61b942d782bd058245dca80846f08f6452429b842322b100364b380070a2a23dc0bd83f3001a268c4d0877d0ace45b23bece99172900368b6877d0b8a0ecc2f7886910e6203c006856701ae0e445be8ac712235fbc409477d922e159c85d8ba889131af42448295288a1a5c4bf97f71aa60afa1f9c5db0e6a0b943be877522c60dac1bb86e30dca0fccbe9874e91ef259c003851511ee2444491c9231d32266a488d16d132a42ec4c948f78296176c39a877d22da428c54e85af0ada159c4ad48c78aa215340b4943e800f12ec00347eb88a209cc3eec5790f1e61a2003c007099a17740df89670af21fac0b387b927221f7439b954d25b2006c00888f70bc6131c06598b08fd713342bc85dd037e1fac1e0925711fa153446388f78b7224543c748c78bc6257a3f5c9670af2255c26685dd037e391446385b9122a16c4228967f06d60ddc3c7986904e60fec06298650a151e3e2bc8737122112162e298a2800f12ec2f18007098e1af44ab85dd12ce12142c0878f134626843f58295078205ac92b9819018a23f404d82bf2a0223da3f5c5e30b02131c35e87a3125e021c9898f5f0d86283c04d478f8b02178c26386bd12ae17743f582950782) (ReplayFast.packedGroup 6 0x219c4ffc9f30bd52066259993a8ee312cc6fa43e1897a0f82233c45f14610ede3bf81d0853f4a3c61741d1853e31ec2338007053e0744871936705d2302a0e8c467000e0a7c2e283b713fe2064c2993670ee20ba446481d115b127fe1db80290d9a28f4988856d1735119e14f8c7b000e0a7c23388efa1c633c2233c007053e119cc088c3c88cf0a7c1db802917361b3425b9312853f12cc1168007142e438c14f89ff08ce309a14fc007045a285c1f2886924a6219c9278a3f145e0a7c4774a2f87460ef42ee97890a925ea49b68a2e947f5bc43438ae2942f196400390e3045a285cc2982892de22d8250bc5e3019e285a51aca111ff928be6da81f126e6074a50bcec5098e40ba508c0b73191282e98f8b609413219c956898493ff4c7c61349f38ada33a240cc81926ce57944f949e993d2290a4f9c2cb225527c650b8a53024629224f5c56d0ad2324a4f4cacb1b662e024efcb1b28763112477c8ef2d3e2d3a4ddc0b5016e2b8a4c9ca7d2896290a4aec5c31b2d204ea3a89848c5705fc31540a992ba02a2242c783090919261d988128467192411940ff878a03fa18cc33f0631261625989ba863b0ca418e497b8b6e571a37bc61b0ded0ac61be82b0924f157c4f947b18f061ec23ccc3b10f312386116809e91a701b4ba748aba5060a541dd99210742264a40bc39d1ce51cb631988168de71e14c9546b587623aea010c55b004111fe15c847e8d2b38ecb3a457384d23b5a101c3c1040511a62d98d8888671dfc493434d82f610ca0f1c5cd1c15003e1d78c7a800f078c3c2800f000e078c25b85c3154a32441a68b9b289600a49278d1f10ce0fcc7e78d1a869b32441d785c30bba255c68f957905d623444698c53106a203c7e7862305de346c6608bfd099a15e41a986970d290c061c78e0484030e4410041e39202001a007c4b3000f001c3c28c77000e1e1400740378b8617aa007c00713be003c01b883c815f1dfc68a40378fd611a466f400f93be003c2ed87351706171ca258197249e219c2f5856907e63422007ca391536003c2348aa2801f176c51c8735032d001e4ef851513d60d344ff800f006e001c2e383b10bde21a44399253101e188c6418e85090a1974057897b18de617cb9880d78d521ab435a40af890a3a1432e85c70bde21a492985152f4202bc4c28c9930be5cc434c870d0dea205cb9140af890a3a1432e83b10b8e17bc433924f03c60554439880f0c4621a492981bb0a2a0e44c2f97310d521ab437a872d11560c0432a81fb1005001e5b58b730b8a22140038b4e806f29f406b8a32801f003c01b85c7076217bc433886910e6493c3e1880f03c6282457a403796d62dcc55d83b30b8a221476d85ef169e2d8c4348873101e1bca007ca7d14660ec42e38a7511c2286c2f7989910ce21a4439924f0f86203c0f1923d314a18440848061243600dc057800e869b27c41a685728de70e944f486108ae727c42b989eb13be1bcc1758b610b860ebc2f782ef140928261c7923d02fe5932500c0291a1d15ce4f589df0ae61bcc51e838b148515ce4f589df0ae527ae4ff8a010b8e0ec450485ef10d221cc929880f14de0e44c2f876331961a9c383834318f622144f58c1b1c922f1a504ca010de627fa500c9df170e277c5b289ff13be0ebc500924105de2814503c2eb16a528161c8886910e6494c407985f0ec6188c353870716ea39245a14a0187220bac51882e50b86365c1ba83f310d228fc17792532b6e28bc3b18a3506a65c024ffc9f118ed27ee2e389f98bde335c4fac86924a64c7c61c49f193be170c2f78867249e27bea258b8293db2a6c4428a6093cf314459388b91a1d277e4ef878513be279c4ab8c7b0b86001c2f78867119255e41758c5c93cf277c003895713ce170c4428c1a93d7188c63449e9867621824f3c38b05d631124efc957000e277c3bf89d693cb1dfc6834573953629c451c85731545278660e80b7190d277e4eb8659183a321c4eec5c311092766bb2871b0469275ec798c8e93ab0e5c9c549d3872238124d7c28b051e011c04a49ab805a26bcc90494990d221869298860829325240a44501842a37bc280828b00e2283405d89aa8a0301142809742939f449412b8f5490c3566443047f786121fda3dec7bd0f7e210c43595c30bd5272e9788ec30579271e1388257237d27161388263234d270e725829504ea08e44529533062660b415949c18d9a369a4dfd7a926c126ee2e1958a936b00b494f89af8d4e5aa24cfcd5b2249264e88482ba9293553c99b49478eb634ea497c5952779248e52c8a170d0e29423d7c5f10f5e0412486d331051d21e626685750aa6025234ac2150d2a0a2c959854c8aeb0124022850a8aa701bc039959085330864146422d800e564c1168007129208b42c085790ab215d400390e30742178c04e834f06b21d2c14c861d0c26154cad386ef1246131a2a9c6130136178c4a38553121a131c35e892f1342021411497a9018a21e46d2492f829624bc21980871e6e1d8479a490d81361bbc37886730d7a62f44868847136a0bc44c945538296154c4978433010e3ce243cc0f312bd154e042975c845b001c116809c89a7036c06e8b72845b001c1ad8359069e0e842f1809b0aa61a44346874309a60f5c43c80eb06ee5fdc11698c489a70e840df85dd077a134c300c9bb0aa1))) (q (ReplayFast.packedGroup 6 0x158c1d985e30d2e131c100438b87ca0bec260809f03c60e2c1d9886924a614044138a048a032f1c1a986971c121c1c2804537832a0f9443487c32e3e0be457381950016027c08882fb0a6d182e3c6860a8d5308dc62045378ac63a1c43483b30b8a080e92983911c121d9470287070d4e0cec6e1990b15a504460ca83e510e6203c49c82f9185206541c8819507ca21cc407893910d21f0cb8f9253105e219c95684c11d0a1b0c005809f090a1c9c392856303c60ecc2e28e0505e60d0c4d58b030752263c5298c6917ae10cc3b1829507824aec10b86970d4e1aa435682031c96035471d80690a52118c4d8982d139a08bc3ba88810f264f04088853721191db62f187538b161d4a0cac1950eda337a3cad63f126d1db60ca876d13ea0f923b6c00b032a58d43b6800b013e24142b187951706209c46e47958016027c1f2886924a620bc26083a9037a158c2f1898d1952249c1cb8cd908661d8c353870711ba0a541e0927d1c7602ec231838907da541c3ca80e32eae267246ec8dd18ed26364f3809e8edb06540e6c687161d06563b6800b013e065426085c1142d065600581cd013e614c0ca898d0fd906562e085630bda21ac3df819517de60544c6c3ad1d422e3a0cac085171e32cc0ab8194839b07340678ec51ff907364708563098217042f588690f8607341de87ed1636401c65941cd91c2158c2e084c12ade07344f4476d8eda614c005809f120a17142608a7930a6002c04f8563120a564c2e285ed10ce2324abc8b648edb13044b585c50eda27742e28563131a17b23b6c3a1290a1db24b5c00b013d1db6005809f0d0e25aa0e6c5630bda21a43e18ea1053e2c6c4ef8a3f06c2320c3b681cc93db55e457a49e7920a2e0a4eec88515cd25ae55f890587723a8246ec8dd0bd90a7e1da8ea08017002c116829f05f230f246cc3b319e1230e1c88fe28e5b1bd4396972291570cfc656462ba49e5b720c3c38f0b8e0ec40c385ed1c0a18acb0c482990d221cc3e1880f247a18440c68c3d1cb210ca14fc00b19ae001e003800b1209001e003800b053e580c678429f8efe001c1dd92b1000e002c5479603045a0a7c599962918b90a7e450822d0b8a17bc43487c3053e589c58947bd90d21f0c394ccad251e2c4a375cac5251e2dea14fc29f15d90d8e53296271449002e25d800a81af152c29e874e8017035c003960306c6002c2a4c77f11710d8e00380d72c06002c11689fb06c615242e185eb0ada580c3c28d068a931ca4434400b8016001c2a483632c0608b4c298ec51142367c586844d2a8e0bdc383871115c22cdc34b83590af21d622a4c007045a580c62283638efe035e26089dd045a297c06b800700164c2c361947701aa170c5048d9681af12cc06b822d06c5035e06b82f901ae0f9443492531d0a1b0c11685e305f61bac5da40d78966002c06b89dd30a608b461c40d7845a035c4ee80070016228411681dd0f7a15248088a408f7b08b42e285ef10d21f0cbb48ae68f071a84524845286c7170c50b40d793ce17144428c388017001c3de800b06c628e406b87832c06290a06bc0072c061ef40058363148628e428a84b30722171446c84851d0a17bc32e886924a61d8c06b876486c7002c3de836321c620a21b1c0070f7a002cac98a310d5e4c7c46188330836285405c93ca8017001cb01800b0f7a0d8c45588b98f0a2a8a455c00707764ac4516959314d602e4a1d87c7106629ac35793ca86c71dfc005c7bd06c608b40058aa305f229aa005c22d0a2a13041dc85c70bde4c4c4b5800b13d90d8e3de800707764ac42e388ab145a22e41b18a6a9157001c2e388ab046e297a455c3bb0b8e0a544ff47bd8f7a22aa51ac7c71066594a505c78514a927ee3bf878518a1257636b97b2915722acb01800691572574455822d0982282a455c5c71b2e22ac116800710ce493c20d84c12dba27ea50bc885188922ae455822d019e28d2455c5c71156365a4d4c0b715cd22ae003822d1156219c43487c3306e26a417c9908915722844558a16950b1e143d14a0b90d2494c50585c514f322145a94a599b7a2d4a524c29d05bd1ef63de8a48907b1e1441e4a498f0a29240034a558efe2c9a524d6030f45061e1c78a49231e59343e081871cd1294e1a18a04949348f41c7918f031a5932523d5fd16a91ef600383bb25621ef2517c4b31b0522ae43498bf1155277e43487c313bd27fe96788671b2d0d8e1d083628f7b001c3de877f21c62c6c3bf90e313fe28bc6cf8b60945f1dfc4ff8a2e94834a3ca1d8c3693ff171c45090e3147e12cc4ff4a3f90d21f0c51ed28f19651ef600390e30f7a564c50b8acb1572171411b4a178b8e365c4349253263e2b9a3dec8a121c622e43de8a1716c22d442e28223251d285e45c88a10b8e365c455c8690f864a3c61447bd87425f8c434895c8edb02ac45543b78ada2cb20e8c5c51b261db2003c00721c607441db8c828a9308b45b08af3077a17741d185491b6a4d8c1a48c61186e2f0c09087110f7a1f62477d8ff0bd507460e883b711de001a0e8c00721c60edc0e88a17147a20a4c08985314d6367c5164a3d942e001c1db956f14790ba6c29936705d22d3251ed0e3097b2e3c6748cb330a612f42b68b1b0b8637d2403ce9b1d2e201c5d44a2fb022438c5c74a17800e438c1db8a9721c6171c259944b249e) (q (ReplayFast.packedGroup 6 0x195ebc38065141d187ec3899508c1b12fc51d46059b7e12ce25984148bc362f498486f08ae329bc296c2ed14bd13be36a852c897b28d4a1d440594ba602c53342c3880a0b0a259cdb108c512b6c728d451d7d121e2ae975a88c719cc96482e0821302dc05a8a18800b0424002440d81a6255c2db840c87c31cd430f434f86261f22025c34f001e012c1f0440d8bbe0f143ad899087c31e1466b434f822261b418cc00f0f0a012c66b8111069e012c2f18125063231ec1768c3c869f04441df87ed0016012c0888ced0ac617041cf8cad16262e1c0c98df51bd20d042578c7b17ce1b64b8c419383264a3a007c5e3001618140258111001e158c2e08cd710f6219c927834f05e6049463d434f99ae0e7c91d8b86801f003c6f28110801f002c088804b069e0f84656809f0ac6170466b839711563814092800e869f0d3cc2983e0881718ec2b843e1801605cc0258ced21b60e7e0ab8b86869f012c0058ced0f7a3a0a199c333161204845974333823a047c6634203881610342774111809633c43bf804b19e20444025800b040633b42b18e831bee21a4392872724a637dc39183b326220c2c2e2804b00160e44704985f1c0a1c1c3198699067626cc294889f0e26136c3b642038096080c7418873101e24e465642038016012c1d985c519920e4419f83331c090446088804b19e10446088804b001633b44828cd730a62e1a088c1110f0a0444025800b162633b467883911d0621a43e1928f2eee494c2b185c107661ec46fb931106861c94393834f040620a21a7c99908661d8c34c84a285273a1c21988690f863962088c2930222012c1a78db519ad0e660598c3c869f0d3c74188690f86012c3944369853600aa1a7c1110096002c6978d0b0efe002c0258b310b8a0d3c9478db519910d3e3e188690bda0cce2b68d1c82230444149c04b0efe33c2088c11100963a0c149886710d2493c3e1928f06662e1c7418867249e178414f8d0f11423272199c6eb0bc2332a149cb33120a2b12088c00b19da012e08887850095064e08e81928097012c44082928633394c06986d1058a1a4439786d50566131c37842e987425e0a149c00b05d2027c2f1804b0526386448093950392131c868429380160ba4149809e85d3012c17483a30016027c20d85630b8203ac18c885302e6244c2b185c110ce4ab45b28dfb01ba1b0c82188ff0e8a5e0a18cc157077e4d8c5b282f116850ba66f29873019e002c04f856305d205cc8698fe106660c64508433386d2386218cc0eb095a26ea174c5630b82055c55f877116e90abe2048cd48527158c2e084b308c617aa0e4c157170502e6259894c809702e402598530391012e18c80b9009607263d18110809755bc00581110392643c3bf81730ac60e8c20d92b126ce02741d6986f06760a4c0ab83e121a6393486487450e9a1d2c01e800321aa435c32b862d062a012a149c99b05d22d820e4c77f19f502e618c8111001602e4149963503910a4e0ee81111b6a1dfc25e40b98632044400580b9321e07264fd8a550c1a50ec2b1881881730444005877f321e0abc24388a1069e1fb41ba83ad06662d845658b730d5e02e414997590e0e0722199c56302ae28ba157cc651b3e2cea0e4c399073e64fc1998207022e07243e387ef055d14de388960a863314dc18c981119bd14de3bf8110871705cc8694319801604442f1877f0716181466f83a92ad2002cc8784bb0ac617ac433924f06322e3a1c5c77f321e33ec3bf838b19be2284243c563096614dc2f5438b8ac61dfc1c5883d191e055c1da8a2e8717158c48983a110ce21a492787c306322b2c1c587ed069e0dd44034319b1a23982088c00b02220c643c686a901a61b0c09284871d06219c95688128d531aa42b18e8310ce493cc868a588d53170c354478d8016044418c878d024a034c1bc86c30d22027c2e085630bda219c43592ad0f7e2274179898505f603545e38dd70d2608640a9833b30a20a323c6c3190222002c0af89030f1a17042b185ed10ce493cc868b6492070ebc17789030b82158c14f8a050bd9240e0af878c86cf17042b185ed10d21f0c1b3415f82be302246ec5df078a5af4a3b431982220c64440c12528610c66440831912d6158c26085c10bd6219c9279809148d220618c896b0222158c26085c10bd621a43e18867249e2204bb48ac1037a0ea4173897e91033a846bc83ad01aa24a414a8dde8633002c04f84c10b820c6453c88538ac613042e090fd0bd50d861b08e1e8f271d148b6426384c6468a3c6cc7f04022e2a231c867249e27bc63b427584ea566a1b3cabf251e2dd218cd873022108062e3903d1b2d065606f98908223002c08884c1013e17040ca8a1683c70be46224195832a002c04f84c103c60804088878d0632209c5c7431989823974439880f10d2494c41787f910ce170448c8cb307520e34311836506ce0c64704876519ee1c1c353844d08c616eca99880507da081c26498350a211e361798c828d5b170c11b420182220654005820119f6277c7414201840233ec2e0856316360e3c2f68869074a1ab4bf199188d5b17b4439880f10d20f3c1a18202840308042e085630bda14de43487c3147a2c6a100c853040114061d2829512063a2a1c5cacb251e2e02100ccd31db62cea088c1950016044417c82fb0a6e0e2c5da800b013e) (ReplayFast.packedGroup 6 0x76c05e802702c606c40478bb0869325b401482eb06912616bb283b50b8e1cd425889491286156436882350d225b0419d89d292fb0cc44a68991130a1604425894912fa23842e380292896314459387cf249e0e6c4db4985930a26340ca856d131d264619889852f4225f40ca8567131f00a4683498d80522a8a4c2c9490ab206524bec0291a2925ae3c28b82929b253404f495f96b6159c5ab494d835622d24a4d7650e6a12c44a186d113b208d449fc6910e9d22d65c1822d3135195606f893e86630cc4ac288b518ee42ec32a4947874a252443d465583562d921a3c655068d01861aa84b100c2250c36889d8924f1604b0240618b023892002c061000a49a23e6c5630f990cc61988c688f9b1f34c044331aade0cc445ac78518ed0cc653781ab06622d9463b818715e90cc69a389eb001e490c5b29347066231dc2e385ed10d2494c1d88ea1190631f44be8c1b1bee4c44c2f8e090cba1cb6355872c8663003c9a38b652c3e490c63b89eb0762171c7508c7f0e6a0b94258894313a61b4419d89d906611f363e6803690334a9cb0b447b896e17bc110c81710d106ae11081ab1b6a31a20d5c221035631da110c221035611ecc088ca8821b06fc45f83a9007e5eac45a81d307122064086447b88f6561411081ab05da30aa23dc88108f52466204988692276454a248ae491d323a488948c3af526542453cda92e8e517223dc1ab044211ecc0888a685170a2c019986a914f06ac110847b1226229c17688c2914f0d6417888a6922708840d5809d08f5230e3bf8c36914f19645f0447b997e11ec32c4221914e230c11088a711863f2445388c306aa0de447b93c7033a5c345d84903840a5eda47fd2a5328d2086a17969b01562082461c881114d22ae2ad85611a01229e6da81ab0f46196445343318ea25e3419848a79b6a337a003c007039f16f4a2f81cf03b115362ee81bf0a9a1d7c22792f68f2317142f6886924a64c440dc839d08661d8c457879090c3158c2b08aaa90a7162c3ac4113860604c40899412907350ec534478f852e513a2a6c5dd0e3a15e43ee84cd0f1e1d3c0b692eb0a9906362e293112e363f740c6991290534f1c0b094771baa177c3ad81bf0b7a235c6e280a70b62136440cc61706f106ae179881918d21e144148355035623841aa8af5074a21844348fef18f108862ef835506f21c6cbd58220835704d4af09571018202ec2ca84f703de5f6c0d54837806e208e41c8eac806f12ec01b481991021e1440c8a6f0cb22a5a40cc81907221e14007882306760bcc64188371d06158c43388690866232417c86a71836642c92189ec906f2384414c2f91835208e3c299191185207e2b68ea490330bcc63442d5837e1d6c1e280d31ca651dc16a93c68d931b64377427192be095c138900e8d8b1b1436486548ceb4e1433a481386da0452403c015002205e216ac2d52fb11ffe84c9089030a3ca23f7cfa3243a10b47c847cb80a610023dec49f27010b0ec5e82c28f73118c96c4729acb2184222fc5d308bd1b5626689468ceb4184aea848c8ce71ee4b19465786fa0c144d64405889a1012301c129035515c60b38581036507f63e5955e83f707ec0fe8802855b0ab4b2944bd81ba036c5194467873a0e6c50c44058b9257ea1a3c7ff068d0f6e3488286870f1b6470c87332d6107e654a81f9070e564c547981107b610142338a33142a03741ce85cf1381119e2e983b90daa12d422f440587b6604407583a12a7a02acc07837708ce28da1edd811080a12f42b88a4314660e741ed90e301ba1b0c394809e897b1014c0884bd2ed21f049278a6f13265914871809e880b10141d6980e8ae361cc51644bd943628b425a83db089a174432b44678ba6113425a97ff01b61f4c142879b1396613c252904b084a29ca202d53d0156614cc36857109a612d42e8867515550e1e0fc8a95070e299404e835905ee29421c3c60308ce228420d80cf02120e1c50c8405104629721c3c4670836180c45084bd070d18362ec955c870f042450e84b5089a594caa3882d0e22493c51397ff0b66160c1c38a148c07119c20d8fe9155e19cc535446788ce29941768a7488cf119c06781090c06183420282ed143628cc35785d91b6a5d64aae8a6d0e2229da202ca19146217646da955d02961012306c3b90c1a1b5640f8a1a8c1b0bb442b8a188c07042430183db00ca1b54440860d1fe5119e2db98532ad6027c3de85cb08ce0bb453747bd8daa15c2233ca5b096a119a36ac6d530da180a36ac1090daa50bc3e0924f0f1b512c53746d594320bb450d460394d60bb453e4571b0a661b452141f9952a07e436a8a8b151e15c43b8878d0b9e1e041d98a370aaa287c05a971f0c061f0435388c90d53571450745718f1a1dc43c08391076615c4257844d0d510cf6525833d14fd1e367f48a968ee30bec525476d8d221aec37846d58daa2a2a394c5c91b4d0ade38882b68dd70e7470146d585e629ba2b8c7812f0e5c6435386c30ae1195e3618dfe8ae3378cc2f41f9952a15c40fc8a9b05f229920fccfe903f229845519653105a20dc92787cb2ffe5da451c86d5144107e67f482f914d60ecc1c8878105f6291422684b50d5228c436a8109143207e432b46d5878217642db8d812ad607cc0f888a722a64c92354d67901b61f3cabb92530d86284a339c4bd1459)))) (q (q (ReplayFast.packedGroup 6 0x51ba00cc03506a6006416640358042006438e85e300be638c2e184bb2cc2131c01a405f86160a7c1e081ed06160a7c45080210032017c34b800b0e3a454c0b587588033006401085b906160a7c38e83c1037e03a40a1841106061344098811303d614443a68e4507f211d423886f0828716e41fd8145255e144424f975081d30c2c14f83c103da0c2c14f80210e3a00641a9814907825ec414d94a701d206340a196df3151063606498b881d30c2c14f80210e3a00641a9814901d2529c25983c12f620a6c1be81bf0e9a06340a198a904664b5437487a105a626c45f2418d819241640798ffc829316e41fd8145255e052200cc30b053e008438e8019067203a434b85b9037e0634208830309a204c408981eb2e1a144401c8e4508ea24320c6c30b053e0f040f6830b053e008438e8019067203a434b83c1291e05d49b880c924ae167c0b5811328265d1443e828e82d700e4c5c401986160a7c00c802082130ecc0c640198b721c741e080190286587c15884fb066a5ec496a82f4803316e438e83c102d6006418181f105de221a00cc5b90782127ca47810901920df41b796d32f6e5e7c96a80192f2e12320b5c579131a05aa180d8e5095a35145ee8d3885eb5f042884109936e10442688131060103a638e83c1037e17742bc81131c8a104407492f6806b003c084402186160a7c1e081bf006a008414a84dc80430084168c30b053e22840078a8b04db0be452f409384761a3c1474035806a5f5c185829f0042002c25d809308ba0b3414a9743110d024e136803506160a7c1e0809305a25d5a01ac02106160a7c092800f078206fc01a82cd052a0e94413869522125a1c49182b30d1a26ca16cc295136d017e007832705ea0b6201ac02100be12ec1368034864f2734522403586160a7c16680e301c20e9441397af114a00d428042cd801e0c2c14f84bb0016228404f85c105990bd617a8a8a84db0084005830b053e228404f85c104d90b6652282fb14c1017e010805f004239c2168c02100160c2c14f88a1013e17040078295059b297c54582f5001e2214528426d801e1c1c2f7886924a6382454541498782127c0f6405f8bc6002c2c5809b001e027c3be98a0806710ac905402186160a7c1e0805f0d2e3914010961f0066562404a4033ac3e0d4c1e081bf2b560a44147823b047209b40a4402186160a7c02f83530bc60084019809f0b1612cc1668993012a00740378886859b0d4c34b824b024a0c2c38d8717050e5adc4d780950476164424f80490e720b34474403386a61a5c1e085dd2eca05ac92b803313260b64168823b13b209bca70402186160a7c2f18e4500be0d4c34b8125078206fcad58291051e086ca80823b259205ac4c4809f0b16170413687550e461ce418284bb0bc6162c2f7802110d205dc19489ac84db1c5c1958362829327244248a0c80bf026c136830b053e0a8c09285e300be13b4b0f809f0b16052419394bd04ca098a193c9b3064e089c4b6874e82930c2c14f805f09da12cc2f1858b2c3e0e9c1518be507d61ff407080e325aa3a34289405f8bc6017c2ee8917013d017e185829f11423d7c13683c124ae07c42f88149260e017a2f8c4bb322e17c48b6841710d21d348ac87c3132245da48bc58b04ca45b21f5c5e307d6162c48b426d931e44e4b9785e304da0fac4eec58b22d9263e185829f05462284276809b22723d7c1369917097617c443487c3131e021cbe689cd85f229324e3cfb71e8614ac7c949c58b2e56ba4e0c5e30b164744132c55b0ac62a420a4c0e3078206fc8bb814904ca0b44884911c93731d1c19a49b787825ec40f649b3938a5d8a4d8c9c72eb9240e4b696c706fa0c14aba82e289f70e9c07080e309f6240a4d6ceaf1621024e049954f2e09266622b8999133705fc4dc4999a1ae43548678f3b0cbe4222010caa9154e0084555499384365c121b1d2d31399098e1318fb88213033c1b181091fe50da61b4978e932310c44c7ca4f17e22ffcbbb8ad689270df4182849305bd05d61be817481d31144074498d899a5f0a276c3c109da587c20897bd01d126163bf8ab292fb1dfc54b496d8c2e561a4a6c77f171d0c06c63833485df167c0a283fb0a210a7eab782ef0f0a0cc4100829f05de0c044b6856115191df62ad8a9086030a7c0d58a3685df2a2c14fc201066206ac14f87850ac62e0c1da81570976360a14fc29f12920ebc2b1804b0b8225f49a38e8310d2494c177894d0d7a0c04b98877d156d25f64a483af0ac6012c2e08e8310d21f0c4a6924312fa0c04563497daeee2afa4a6ca07129314544a3c1730392436a18cc319155922d62e3944b096e37ca100d56f0401212e34b87588fb71bb437786558d1a09ba1a4c5b9102e1f6a100c09f06920cc40d582010f0a08044a386551169080600585811292080411682ed13f508064a382011095251e179800b0b0225245c987eb140100161ce85c72ca258642f692a700090c06180833b128d212e116988e8693027c19883490f0a2384425490d921a1bba425c2ed18710d261a4897d129a0cc44c2898d109623842ac89490722171c014944b0f9e493c17587c324a6219c5798fcb18c126364c28559129225f4198894d11c20bac01498fe930b25f44a6896d06610d26470961f0b7a5e841d3897d129a0cc44c2896d0ab20d24a608355026a) (q (ReplayFast.packedGroup 6 0x201434d86b1111a224c29487891002194c2078057068a4b6489741e982d6171c0b282f92c562284587416582d6059485d81e903d6027c2ad8c3e83d7438c61c41e9a17622840cece9918a105960ce9603013e156c0b2419dac5205ac450818da1763a64593416b831a05ac0269629158e159c561418d809a257c0b5c04d157e05ac0bac5c32c5505ae0268b5282cb58a458a414985f60be45664145942262bc5ac413fac522c3a09cc4bb11e104a638398d2809b049402640e383424f1a026c3c10616006407194972bc204d4932962d0b2a07fc92b936d274e013409f835531c606d43a39149223a45dc885953929764562071c3c100320d540b280e3025206bc0b08139012213dc208829b2e1a0b741ee82770e2e0cd209cc01902ca04a407183c12c5a027c1aa9055040a1c6ca98913922da44742ad817504d2093c8bb890f225504a609481390332221a071c16500320f04b1681450b8615640d381a128aa07b40f885ed01c2038c2cf8149012205ac443414990d21f0c00c81a706aa025cc568149066a07a43a396c30ccd059600c83c106aa06fc0b2818d036a06cc09c84f705360c74ae5418d82ca00641aa818d06a207ac0ce8417230244e47af90a322b21a5c32f917683d7180c443418d803205140b283550b861c6c38b8747031a0a0c049826e82cb00641e0814506aa170c0f581b5036604a409c816508220da20f5c5590bda21a40a487c303d207ac89c8f5f04b6099c346869122564474a8a93de83d7442caa992d5255226220f4c1eb285e0bec58e418d8e3a1c1c2f185590e8e17b426398db10d207a40c64205866a011c11394bd12da1d520f5cc3b01662c420c6d2532892382458e414990d21f0c0a48bb482eb237c43487c302922ef20b5c20502290526b0b8ad2828b577c00c405f816a0e6200cc019000a051200cc30b053e22840028019146e009685d8a8a800b00140258019045a05cc02f85e300320014470802506160a7c14a815f0d7a20f44a780350136055c1f8808b1e750096002800f24860064002822d02e62384185829f1142009400783a502d602ac0a4815721b5052674188690f860524c528abe82d70f0c1d28295324249dc16088e5057625c4b4386b70636195c249821f063e0c7496b9791047e53c44cc4149afc62b02012c00f000a0e94185829f0032228484588e10ac6052401287991d410526002830b053e003c47085632116228422a8019170605245c740258b8e17b43078b0e800b00140258025028b0c2c14f88a10f0a2a2a098c78514710096168800586160a7c2f18145114200142ac80250a920f0cb0193152bee38642cf873304de588c162871f03190096185829f02d605140028025151a15845494025828a006401293470b7204c45218a2d1556171c23d41318b8a2a342978869102e287a012c005028a169c546400586160a7c4508145000a05ac2a4400586160a7c0b5830b053e006445081310b8605140ba934709b607ac012800482eb178c09889dc804b2a4c0dd85ed10ce493c1dc93111cae5a7c01297c482630514185829f11420064b018233152e171c2f6886924a604c40dd851515160e44c2f8e09115e05d2119ca3105f228e20f5c4671462290c51c82931429001655188fb145a0ec4002418d8f0a0f4a0a2c30b053e05140b5878506160a7c45087a3028905ae1e186d91c324c54399826f2c46223c1964145828a15a42b6816b268e338a0b5c16b028a15b40c681871621063600c856d170905ae02f81450ada33520a2c30b053e05ac0dd85c7028a0ec41c8887b13a63a84434834324a622bcc2f8e090d4e05d40f186d92616283c5f541758c6637dc988865d0dea1a64164414580be0064185829f028a337c36c930b02ab252466d414582d6171c2f6886924a6219c92781bb00be0ee448293111cae5f1432e8155028a4d1c61c89a719b20e6c77f872d0865051618592530f8630e45878145285e0a94b4d416b80be00645a982f900322e0a0a4c5c50bda21a492987c300320ecc6fb985f1c124c4432e86990dea2afc72c8790828b197492994490dea494c1ce969b289222bc40186330d32182a0a1c00f151d04c61d88a8a815f002c18c88391451008689289bd139e093495a911280330c2c14f80190042228409282a3015d00d63c289e480430064185829f006a0064010830b053e0494450854913f615342e184bb013e158c0749347141503a640c85ea815f012c2a4402180320c2c14f803506160a7c01080e30922006402f88810a9227ec2e184bb14160e746fe82f9015d017e18588a1053d00d66da803480430064185829f07821fb4010803580961dfc09288b880430064185829f07821fb42f1802106a604944fd82f707e1008600c830b053e0f042f18021074e13b404f8125006a017c34b885280bf240c3a940358fda178c38d8717050e0b8c49b895d0d1a0fc404d89c080430c2c14f83c103da495c2ee849f291e032499998b880330c2c14f8021003203a400581bf074a0a5438e83c1006a0384071805f22120aec0988eb70a2504c69b08145093e013c0f8859f1301017e07180e100be3adc506405f874a0a54bd7966700bd00d601a835305b100d6005871d006903a6185829f0546006202fc3a5052a0f040df803501c2038c20889fd06060004b994035852a0f040f689b702ea) (ReplayFast.packedGroup 6 0x381201fc009007e01340759345027e06341d583c31c32390c18493d5040104fe01f800930e24ddc0ce813f040a4d14026814f1ffa428c091820284370ee41da8c8e840702cc625413f833a04fc574419da176080cb14819c840700245a9419d85f22b9a094c4c1025105ae46687cf10d205ac2f6403f801200fc0ce8ef5040508160268226833b3bd4560403fa17600fc004962916a500fe77a803e831b0024102818d040658a40ce418d831a2b02102c009040a42ec5a94205ac52002417c8ab91d322bca101d62916a907ae0f58b0c84031b642c395f70b3e165419686912c7e1ba20f5c20915c105e61c786b50a421ca20b5c9872f89046636c86c902d618fc19640b1875e2d92056c86924a656dc58a403f957e0026004803f015a161c1ad80b0815b00241e285df007e02b48578009009a0eac0568179308604647294179a8ee00220b2cd29257104661e2875b037e4dac06940b1a4b20de2056c125001302b408c803f015a027c2ee8167276e002405884bb0e46121409f8c3882333c5c04f40b1816202b404f803f0976002408c85c302f22bca08cc0b1015a027c01f80092c520592058c03f015a027c0b381bf0b7213342ee87dd0d66113c44d40ad83d6046405680b1007e4b9c2c38c390402130461e42018de60bec34b8bb483d702b405884bb007e4b9c2e082f913f106c62c381370b764e3c285871931f5046662280ad007e02c497382f92de2343a058c03f11ae02b625d80b1023202b42e08179009a06c436d8c3c83631a1c6174179809a317461b81298d3a17ba08cd58502f102c6ac28204815b12ecac281290b8217bc439880f10da20ac43492530f86219c0dc81b1007e16e422a84db009a161c4ea942f24d202ac05680b12d361d8c37586a70c661324694880507da1a6c3588893114607ac08c97ef0e1608043088c38840325dc62b82030ac203f422341eb986e30ac38986f5090904a60d88af309760134572803f03d62ba41cb858706b604a457541eb8b0e1bcc34b8148836356140d841298b82158491b81290bd106c625d81798b82589c100416595e65bc4599412b910e04ac0d7415b889a551a01fc17902b637546798179007e1584671403f807e05e46de8c3e807f05940ad803f19d605e60bc815b1baa027c2ad85c10f2e06aa0bcc12502b500fe01f882882b707ac0b2817902b622dc0d882f9043507ae0bc815b18c20bb465041b199120bb462541798976056c0b2803f009a05e41cb924110d2494c3b28ceb0d5e30fa0bccc312de2331a0adc179036207ac0ad809f02ca58ccb16836b2d2a165c78b893103561714501872311661dba0adc4bb0ab6056c0d541eb836205e46b8809f0ab607ac2ad8e7c83d705941e085c5097617a443492532bce01340f588ed263e30aa0f5c04d03fd06c60b285bd007e07acb19962d30860dac0ec802700da3c5c0d8857083d705940bc809f0ab600fc0d584bb02b717140ad403f83aa00fc0b0884909ed00fe1e0888703e2049c01f859f102505e60f581791e2e35c44eb417982f2027c2ad85c10976056c0268c371b7a332a0f5c1eb013e35c4c7841eb8ab6170425d815b009a0be461b417982ca16f40bc8f172c6658b46b8858130860dac0ec80272f7606c61ae8bb082f3027c2ad85c30f2e0134659416582ca05e42e08957013d05e60f58179035608cc0d88c4b15de0d6c89c97ef046f21a448541b1ac5207ac0d8823382f207ac11982f3184108ceb1482eb15f907ae0f5895702c907ae0b2809f328e21a43e181eb2fca087e09281aa82f304940b2c17902ca58a461f421b8cb230820bccb1502cb059410d982b02f2087c0268f17044f58a4615421f809a087cb148c32843f1714026855b2c5630a20bcc04d02f21f0c4349947305632fc78b8cd28437059410d81ab20225f9210dc1650436027c10f982b02ce013417c84bb090a1c8c17d85811d122eccb218978843f0134808817884370134ca388690f865f940ffc2f9185105e6bf29617186d059610d81ff0356170c0bc8f1702ca1e5a10dc1ff0792637a102cae704030be458741ff9ae207ae2e181650bda21a4929804d2b6e2c0a0d8d585164106566cd994682f3637457441658ab6027a09ac55b02b5039649b86a4809b0394185804d0356044cc4f40e581ca04d40898019009a084c185820106620bcc455413583d6044c185804d06620bac1024113ab0a0062072c30b009a06541984057ad725912026c01900ae41542c3871d06aa04f402689630ce206bc75c811302f1015e02b82f9009a03945a94057809a039400c80572b0a2d545ca813502ca2e5c2e08237292e2e4a0b2c0e5009a006402b958516aa170c0d88237172504d600c8355026a0e9c338869702ca07fcb0a8b99046e2e4c2de81db017a009c50694c10e0e2e5c47f8efe81cb039417c81ea81cb015c00c9585040a0394afb42059d32337a0b2c3a702ca57dc9ad9680836316041aa94c1026a0e9c0d841ff843660920f5d0bb0032561461c41b1ac3e16f4bdb81db06ea0df405e802702c65d5c0d841e99896156c626416b8db21bb20b2ce071c320df41b7829d2f460b1208dcd0b0ab6342202bc30b003205ec0b5816506aa07a4450805721762ba202bc5c70bda21a492987c310ce06ec85d839d285e25946258e1f24d21d8c3b280b1015a046c386870909c2))) (q (ReplayFast.packedGroup 6 0xca2119c0b70f8907d606f809f03ea1dfc0258c452c2e1f1c419965319e107d62bd83bb0f160d6c1b7822b0d221a5c34681f50da65ac2115c7590eae1be438c849905050466ac2877f0232012c58d411981da046402580cb1315078605b86af0b82594c77380db105a20bc927886903c214642f540df8f0a037c103c04b0f45046695380d881bf012c06f81112b0a25f206fc0df24860462098d3852a82076a08cc13111c2037e025811901bd0806025897c8263012c19495850efe012c4be8ce9098602e208cc04b05da0d8a076c04b2c2e4a3c19340df8efe320a06cc561006d032e25d80b8817f03745b640b98ac617046fa404b809602e4ac2888081030af415f8651052e013c23c80ca80af0e5418582072fba650417a404b817208cc1df804b0db2500c1b793672d61012e05c90e3013e012c05f8173010202e4c3980eb00ae03b4537405781b240fc0ab8a1f00ae297a040c0b930e6020205fc0b90b8608cc025830b06b60ba405f80df0d2e08ac378979b0dd212bc36881190ab2265c2f588690f862bd4b0b8c1a82331d5c3ac864d0589037e05c82e901be306c17b8bc681bf0ba417682f1176902fe05c82e9010302045b2404b81720e8c1df823326c604642dd804b1c321b64afb93570e5e1d0c374859f070e1d143ca404b8172252c871809f009602fc5b287cd14dd02fe04087cd0a5902061768b52809702e4075811921c6170c04f83bf07464d8c4a5823302e65d04040804b026229bc0258a3701be2a3a040c0bf2d76098420a80808263012c12685eb10ce493c3c68a36823302e487185c3013e0efc1d1894b046604c40af8e190db24d5c39787430dd2046413784af009608043be85ea8403012c434882f151e594c52f41318172438c04f894b026208042b1855b14ed080605c90e3013e00dc4338869249e210c10087cd0f190806519853716d904c609880b921c6170c04f83bf07464d8c4a582650976265c5c482ed14621a2459f4131817203ac871809f077e0e8c9b1894b0402012c0988a6e8403178c06382650136162cc7b4131813e012c1268a370efa265a02fc05f040102e605c888102610c0e04f8a8b0ac631dc01b80dd10ce4ab47568cd482631e1405c81312c060c0c5c141318f0a170c05c8131060608b461c82ed18ed0c0e04f87cd151504c625d813100962e442b68df51582490cc4f40e38ac220da05cc5e30172038c168c3c31c321b6436e8a0f0e5e09bc263811881c702e41ae8697054a0e4c44e835d0d2e0b44071828e85a30de4349869706162302152c7352f0902e605c822d2c062ec20a8c9430da212c42ed869102a20a9205cc0b9013e17043c282d1024a034c361830309762f24c8d8bf101ba208c2f54303824a0da2168c09f06160c0c0af8e192bee16542d08675107e2f8c1688c39055e335406d82090112417493d8f6085a32e441688b5487271e14181c09f060625aa05cc0b9072e027c2e08393024a034c36183990ac21e146428b0f08ca335a1ccc3970f0a24042f588690f8625d458743938726057c3c28b0f19ae367c61c4393968a1e141cb8c77076a2c3cb928cd68173027c05c855b0bce15641c9815f2bee167c3c28cd719b230e49c780b7089a1c1caa343938f0a0dd65f1836985e231da06fc1bb28961f4c3eb879b01bd02e605c815f0f0a30e417b8be2859b25ac3c282cc817302e43c2890081730da404f839306ea1e1405c4393932e25aa1bac78516cd0da60de875b06160de42ef83c503e2185c46e97e107120ea45d8432d8dba03941964345863a262c1a2898486c71dfc622435182c657ac0154345896e21c217ac7fb3245037e2e080df05e90ce63bf8ae086571dfc65943298efe2c6a193c77f14d504663648119053a1a5c1c3422baf360a2c89084a104550c7e2b18a1e83d71dfc0f5431d8efe28b218dd2db2a7201e40f643198ab60ade26582b6860733542b088b518ed0bd672885170ee902e62e08cd7017231da177c71129990b6626582d387de1c4448e42d184123faa0d8c1b12c010b360dd8cd7080a33620f5c1eb15e50b2619f83af13a50b0e929823e801b219c464800d2af22a8c1618a2c801b21cc4078869072e29c450d800d14f90b0e1d782b1872a21a4b258872854b1cd42c088c712850a7ea8682c285373a7420642938ba237fa133d8f113ad096e3c091a8800f0e8c003424d897607e210dc3b10435073e1d181ce847f1e14c2f404b82f6012a119c6130ded08be1508008800b05ec002422786160a7a05fc0bf0f1d04460bd8110801f05ec007420b8752270a0fac57903e900f601e840a84071304b129768840326a4589419d833a0aac801419d9a9a467a0c6d541294a06d2004d585001104fe06d822e8013063461c86ad001103d62e085c7172d00260c6800919ad00fe2e2813e8013063461c88df033a063401f8009009a219c434924f24a6080410180f50b8e4c842ed804d2bee32a4adb8c8884072ddc1c995b70ec65be45ca4201813e219c9278201009a06340ce886924a600fc2de85c1264232a463b839b0ec606543838cd9026e161c98295f6840300fc4349253031a00240268b77072606543b28763172a1c1c38581370b0e143c5c890610ac2468486182090416102a0cec18d0012237c433924f19be5ffc5c1418d91be219c92782f900125b745a9413f8766) (q (ReplayFast.packedGroup 6 0x21c62b4061804a0184065c8e104cd018603e81ab072e009401b80350b82158c74182c910ce21a443689db12664ab492987ad105612ec3b187651a0e1c2c387808708123ab4c438105281e1b1c0304037806e009454b4037ab0a0bcc03e81ab006a002447081950b8208bc01b8455072e03d40128b2713b634540dc85870b7224cc46f886924a61bac3b1876509921c2c38787f50d36341c35880e300c322343658528806f01f40d580f5019600dc04f85c100c20bcc090406180c201f201bc035004a032c5168aaf006e04a2090c035004a2c9cc6b8d0f044621d207ac07d01ea03a401282f330a62a8a07ac07d0356009401a80f501da2acc0ca8ab5000e2a8c175924314d503d603e81ab004a00d4065809f032a2acc17988b71a2901f607a807d16c903d603e803501ea048411381350cb2009401a8a4317024a3c3e18869103e2e8209ac025006a19645654121903a048207ac0350cb201f40128121148603d41768b6081eb009407a412180fa00941799585173103a601a80e8823705e489941198b8e00d40b5407d806a3a6403e8113804a320a086c3b9006a04e207ad243022102c601a890a80fb00d43274051866200d40ca8afc804b009410f803500fa01341d2805111221af44d582e680a3009419882f300a203d203ec025043e00945ba8e2700fa02c4012805116ee2a043e69603197502c601a800902be01f6012833105e600d401280510c9e2dda012c03500fa046419f80252c06386404f91390ac61e4a012c07d02f6220408c807d006a00940c380b11db5009601a807d0b1a009408c8113004a027c1f9810c823300d403e817b00a20464b01812502a9046601a807d02f60144440897e822700d42e087a70ac60b2455d40df8b8200d409a407d80fa220403e803500120de4092889d0912037c17982fb178d04361798afc81bf0de401a8009024a2274244802500a20e5c34888e10b820f142ef8b0f032a080c66c858724b21c6419d9875046e1f0c92999230ec6045c186850f00ae0fe43128bf281730ac446f407d80fa043405c815f1c4e037a086c035001223840af80eb20b2389c0ca80bf0b0e45b42b080dd16d101f60288025006a25fc0af800914c258a4510402580fa0092074d2c1001100960748025006a044c08683f3013e037c19f8563227245b43a28e193135037e17c80de822700940af810d05e62d92086c03521760092074c30b006a03a42ed8735045a032c00485bd12860b941b58865247e1bfc9b9814d021e50fc2ab40e9813e009401a80e9032a389c17c8b5a81d3009404f815f006a065471382f316d901f603e8880804b00944ab80250bbe57dc012807d00a2034c361830280fb0f142ef830b0eb600d400487b5021900960de875b01d200942ed87350196133497b857900fa1144130885109024ae2012c051006a027c089817321b607240128a38822703a401a800921de057c02880351202178c0758929098e41ea074c05101d2580c07ac03512fd03a60288035013e03a44a38a8a81d303a4076c03524860022074c051006a003c06580f501d221a492980ed0012620a076c03500a2032c04f8901032a2e540af8289191103a6065809f006a651c2f784c11a11037e01a80091461032e01a800b045a002205cc035097a0792028d86d0172014444040b980a2438c05c8035013e1a04075817320b2436c25e815706cd02e601a98730099018601a98110011014601a9873001100d6030878500a200d405c8b8280c302e4542403581722a1425d803502be02e4065801900c2027c10980df01d21e140f481e1023503a62e381dd017217ac166886681bf00d4afb85a11c321cbc39186dd0db202e4065801900c2027c1aa82130b8e09bc19688f70ab21e1466c82af0bd6132c6b24035897600d419887850172032c00c8061013e084c455899681971e1405c8035195102e608980b9006a0caa05cc051006a02e4c398019019629745a890e30f9a027a065c0350d02032a05ccde521c6027c2f18051077e603c01a80b90662037c5a884bb132e158461640df806a178c05c80cb85da0cc205cc3bf05a21e2c1b7838680a300d410f404badba337a01bc5c10b8a2ad201ac04b150a4d9c06f80352b0a02e41d1935700a2027c470800b0b7a0e8c19d98530196012c25d85c3127a00dc09086890bd6260c43587bf1dc900de02583f5010a12ec01b886d10d61eb43df87d9022e076c055810505ee036c5ad4051ab0a02e4c29804b00a2080205cd585006a02e404f88e100160c2c0a5804b013603a40f583390b860c7404280ed02421a2479584af30f903b63bf8b3681d3170c0258345127a12ec6fa40b98b82561401a804b068a12ec05c83390efe1a2459b4035806a012c54240d984123d22065c04b064e0bdc4b3403581be106c01a40518f9a253201ac7850096014447080e9141600d40658548806b012c470858701da1fac80387c310d2036401a40ed8096238435e80350976158420480d910d221b43e1882b10ea648c05580fd022e111c1f6816481d3564c06f4051840e037c025830b0232027c0fa800b01d20c742bc822b03d60ce4028809b010a3d8c2b682f715d503a602580ed0f8621a4074877f0b8612ec47740e98efe03a2115c57906b208aa074c04b01d108ae34b822a81d3170c25d80e913e625f20fac04b03ea) (ReplayFast.packedGroup 6 0x9425d85ef11b20ac2011c00700a2158401a80090ab2003401888b1000a2c7425d8022806301442b08005004a2cb2011c6f305f61a5c56b400b800a287a003c035000e00fc00585c5004617b443487c3251e00c405c961714bd00c62e280350bda21a43e1928f2fde1ec4545402380161714003803f000a00d41cb84330bda1a9c43487c324a61d8c383803711c2027c01884cd0b7215e4bc9922920c2014c0a38023019206745734037806a003400285150c0a2c42005c007007e00d402b80af017200dc04f83490015015e003803f015e015c47080610131015e01280351fee2a5a01fc03f006a014473688690f86648c92997ef22be5124383830d0b0e44cc889835d00ad00fe02885c1001a00d40048295000a02bc01f83bb074217b443392cf303a2afa01fc0af00a217040028035072e17b44349253161e1d8c01f8df705f61c1c2c3833b0e462b4c34b87548173003401a80cb11c102c6941800c815b04ec0954037804a00d42e08ff72c5629aa003c00d006a001c2e285ed10d221cc3e1880f006e0e5494788752fca02ac548800908665fbc3538611253a336201bc005006a001c2e280ad0bd9001e05c8037000e014201bc0370b8602c2065c3a10c1e39b205cc005004a00d459b858d032a014451640b191c2014401a85ed10d21f0c94797e52c56299a057c005004a2c6a01bc025006a3fdc01b4099800a009401a8b2702ea314201bc319156500c601a800f000a014447080ae800f00140128b1b063233da002c031004a00dc088800d2116001c00281fe806300c4c298037000e00146544031806e0014003803116e901f60128cb2806300d474c8025006e001c0028cb2800f009401b8111001a00d4003833f013200c403e80b10b8a0ecc49c8809101620344649253106a56e439189d32e623a0c2ac8707013e61a4266816d04c2504a058c00d004a00dc088908b00c2001a018c007006e00d4058800d004a00dc088908b0062001c17c8b608133003401280370222422c0038035013202c67a589388133009401a858d05f2318203ec0e12f79018601281e2806300d401b8007067e0e34b26880d106a171c0584007804a00dc08885bd000a05ec006806100620eec1d1908b072e026405c807d013e001c9b185790262026c065856d16ae2d1c04280d8819700d421991a304c60aa459f407d8172026401b8031001a0094088908b07460eec2de800502f600d42b18e8310d61efc0658b5326c604c403e8b4281970e8c2de945f2e7a21949b2811706765dec44340b9813200dc01a858d0062614c5c44099821a018203ec09b017100c60308025006e04442de800d006a0e5c01885590ac615b404f80cb099a237c74c886924a61d8c38392290a1a2e441fd812f0bba01f43d24031801a009401b8111072e01842e285bd02f606f401a85ed10d2494c3b187070196391406f84bb0062027c2bc84cd2f2617749148141025e026497b8879082211b48164031806e018400680250222422c0658397086600d42e285ed10d2494c3b184bb0e161c3c436882b000a30e435580e30496335415789a7010e00c2071c4bb004a04440bd803530ce026c05c8bf112aa021c20480318062112205cc0850171037e01b80cb006a037c04f857922d9037e01b8061006a279a065c0350b1a336205cc2091ecd0186006841b004a337a01bc037003229fc01b800d01720184845826c80c3018405c838d006e00d42f18a8f09820f94742886905f61b0c9298a4b0d0a1d9205cc061006e00d454598531d3228da03ec4112f7a09ca030c025152e00de01b806101da01f4006803500121ed402880b9019613042618b9a819717040068295006a17bc4348b7524a608fc17d86a7129e2d0a05cc07d00a2003401a80090f6a2e1c0ca84c11712161c17d86f30d2e2d0a03ec00d006a00243da88b11705018601b800d006a00243da8025171d00de07680351d3206ec0288035004a12ec06d88df28e6219c01b844d19e100de95685c1100a14940ac400d806a01f40d5800d026a00dc57a807d00c20ef4012800d022200dc01a83a30b7a517c9508007114e4d8c7af8085178d0186006803700fa06ac01a806101721714071833f076624e440587c3251e274c2b68af881730184006803700fa06ac0128035191e2c04c8c8eda80c30184071800d00fa06ac49c880d106a00d446f406180c200940654061801a01f40d580350b82158c03080e3067e0ecc4e94031806207443938497127500c6362803080c300d4012800d022200dc03e81ab191e0e3419f84bb1cba21a443987f9101e188c1b2826710620c5cb5d400d806e00345378051806a2384004400d806e0034ac28a6e801b00d403e81ab004a0184028800d11bd014606f805100c200d403e81ab01c60ecc05c80370b0e12ec49686f281c700dc63b40df806e044a028c061006a01f401b81ab01c6014446780de80c300dc03080e914dd018601b806118f9037e25d80df1911038e01b807d0356009465083191601018603e81ab006a065201bc0350cb200da003cf17000d00de03e81ab006a00dc0718061077a03d44708129026b40449474129804a04a207ac035004a3fdc07a812985da2bca07ac0350a2a05ec18580250bc6605417891b081c701f40128037022200d403081cf24864a8c04f80ab0ac612ec06e87af05da))))) (q (q (q (ReplayFast.packedGroup 6 0x14474e858900c6001c28a855507520a5412987c9258202ac338897b053e12cc2df879916ea02e405840af80a2018c2db8007196e02bc615862716ee036465a40af996e162428a83a9052a4b0465c829f196a12cc05740b199961f14662409996a25bc45bd4063800e57a40288e9d0b1216dc28a862712f617fc2cf85bf098a06c43f1809901921e6412480cb01622e2406f80e325b651546d887812f92018a058c55d22da1e0405840df8762037c07187811b0e45b2071cd2b0466318206fcd1b1a465ee462a40cb85f20bec5dc40c9813201444bd859f0b1217fc26281b1095e16fc2db862701922e445aa8b951726157416c40c999b2132c38880c9019615741698cd681b30ab409f40cb9ab233fa064c1bb1892311c2269523027d0266028897b0b3e16242ff84c503621f8c74e80070a2a094c33884b3013202c405cc78122b245248b682fb08422f92058cce919e233dc1f7855d227d02be1f7855d0812475a04cc93519b20abc66a855d23ad01f62ec85e480a3001caf4805080c300145f640518012014402bc0052b590146002805100121e04003815f19f9014600280070012014484595ac80a300140288cef000a5bc46214051800a1ed45c6800502be06ec2e68cef19fa113425a96dd009b036c3e787d329621fd43cd8523094900fe31588ba806f0d7442540238f9e1f4c929879b0ece6004c0d40078046001c01b95f518d100deac280232bea001c1798ca8806b001437e4023800a001c37e800b800a32c2003c00707c600140058c808033001467e400b85e6002a006c0051885002e0028007116e3372003c00b004600642c48e9d12f617fc075859f098a06c43f180070f0200345b68b69090e2daa003cba91742134c0038ba6804b00145c640238046161c012801880630014640402592f617fc2cf84c50361008e00580190b123a7417980eb1dea1e046508c9709a6009200cc00519020036179800bab0a00342c48e9d12f617fc2cf85bf098a06c43f18019001600c40118c88806312bc3888031183a321c4f0815a806363cc0f3800e801713143f180190b6e0ea491f8117001500660758b9117262e544948006801703ac0dd8929001632246428019190d002e011800b19fe00962ae90508017132c0dd800b0f9e5912011cd1503ce342200cc55d089a132c177400f85da3122006d5850011002e388884324a61fd42788459095100260028cdc800f0fbc2ae9066800b002c00280070012003401a804d05460a5400c83c1037e0e94b439551050e0b8cb7386a700a2170425d85ef058621a2005c00b000a001c004800d006a013415180192bbe073466b400b800a001c004800d006a0134151829500320f040df83a52d0e554414382e32dce1a9c02885c1097617bc4349253047e001c00c80510b8200d40028009001a013415180252bbe2c9c1018cd68013001c00c80510b8200d4026800d2bbe0e94004800b001e5f8c4668869170639b4ca395b905f615645c48723108a2d0a007c00b000a2afa005c035000e013400c800d2bbe00140048051074a046492997e3161e5cc411f82fb0e0e1a9c7248ad2801300945c78007003200d400695df004a23d2003c0350046171400780070976589a003c0310792002401f8243006a003c01185c5006e256c01281110016001c61885b9185a088440f403f806a003c01185c5006e256c0128111073a002c00380050ac63a0cb15843310d221b461886a70f86494c4159269285e244c08b80ab0e0e5df41f68919185900de007800b0012001c01a962914b9002e0188009000e238400780b9001615845414031800e003c01881ff007d00c6007839d0372008c003803511c200c41d982fb006e3dcc2b18e83021237dc219886710d21a64393872503f6494c2519448806f001c01b403f800e00d41024009801a00d400488b1001e01440bd8007004600c417d803789760ecc1ce81b90b8200d474284850bde1974392886710d221cc0fd9253101e5124b4d86110c661a641a34031800e32a2011c00700f9003e00280071605002e47085630171001e0038035004600c4005800f006e027c01f85b9102e402201fc03711c200d4c158135007d00de01a85630ac200dcb148a62807f00d4b148a66806f15842b1803511be0e54006803510d221ccbf797e3101e19241d08a98801f002c0188023000e15640028035072e003c04f8e45007e15a42b68b2b0b72133446f8e9910d200dc561403f806a39142e28559000a288c2b384c3144e17bc08685b9099a21a450a8037a4a606fc2ee876325ee1c1c2278e6f0fb9003e002831e801700c4011803500161b6c01a8142801700d4007800a8063008c0038025006a00c401b88e12c5263fa01bc02510c100c60028025076e28b2011c0350012008c1ad80b08047008c018803700a2170401a80090d7a00fc1d9825b05621b0c2f784af0dd900fe01a8009001a001c0288561052a156402b85b9021a00fc5c840579156014201bc035001200344588035004600c44678035004600c436d8cd6806300d4004800d116200c4011800700a21584006803500120a542ac8025006e16e468390bb174200fe1e088df10d21f0c92986eb1042134426783fb07f210441ee4037800e01442ad802519ed00c601180510b8200d40048005001a00c44588120806301442e080350406) (q (ReplayFast.packedGroup 6 0x50cc2fd4249a386471c2128f7884870cfc005423f8d2e026a11bc68d0d22037a0aad81500c1047e08f8154846702d44d441f985da07e20f0c4e503c108be11791af04a2465a117c26b04be461a116c22b08523eba115c227006610fc2138f948067110c2208032844f1fbc90e8445085e47fa112c33d27062a02111c6392395088628e851f220d087e1b59720840f081c42388bd0a7d01669e18058842743540be909a84132f9c1a18cd6831f063c869418b81da04620c0c7ff030205f40c590d283033d540c08f3a840f211c1038437083e3e52103cf8508564762102c59928c9080e26684d50299080638e925483ff0d4c3ab41fbb17a150209dd63d09f104ce099800d15ce04ec0fd85590afa160c5ae82b716b507ee09d8b5715ce0474185817b0bfe131406781451fb63fd40a585652aaa2d7209dc30b02f604ec2c185b32aba55542ff859f098a027c0ab81fb07d239bc9c089a483f7033c57390d31fc21594b2d413b95ce0c2c0bd814b187e04740bd8c3b0ad642642be817312c23102099c00d0bb2557410085d9026604ec04f8957061605ec0a5855915ce047474980cf03f615ac0ff8c4a84031764099855915ce0474185817b1e4e55740a9814b0bf616d40679367013605dc19d81fb010e46aa0fdc73d18a504ee2af856518a904ce573813303f600342be85830402080c04f8209095e4ba406a8f2702a622b49b38205040e5c4c09d42098bb217f42da9367040a081c17f813b82762ef2103c13b1775081609d8bb8840706e46268c4b115a14dc6248405108108062c1811d067e42447ec874b213e1c440ffce6318c107ee099830b02f6052c2c1800c827704740fd413395ce0474185817b2132052c306830b026604ec8b683ab05aa02ea099cae7023a4d9c09981fb86820214aa28e96828f26ec0598afa818b115c79d8189211100b694f802d093a07040de81c300565fccc834077898a1bc202ccdcd1a9205f46f5402d86e20eec1e8802d0d4e07fc1c18371040226acc9082bd11a6225c02c807700f22284c9080c5005a1a9c1c18371057a07040de85ab058e5ff4bee8229028e07ec6f6862904060d344f842039ba237846a18d57059d08060de9291320e4a7a0ffc35b03fd07ee72381fb002201620ffc37126ad07ee72397f71cce359c12c8d4e83f30bc409941f58c82191c37841eb82561e04094411382263aa474b41e9857e079e26292f083cb09eca6f41e38baa556a0f0c439253620420edd1650a3e453a002c0051669075e00281f883ab0014b6641d3800a5ca20e8c00530a9073e002980c839b0014b9a41b1800a5aba0d5c0052d49066e0028c24832b00145b84187800a29ea0bcc0050add05d6002878682db0014673416b800a2ac20b4c0051a2505960028aa082c70014686415b800a30d20acc005150d05560028cce8287001465e4141800a2a5209fc005145504ee0028c4e8273001452b4137800a2f7a09ac00517a504ce0028bc0826300145a5412f800a2fe2095c005164904a60028b3c824f00145854121800a305a08dc005181d04660028ade822700146464111800a34c2086c005194d042657a984f162503d635d984a81db0ecc3c0927881d33af4b5340e38b6e499401340df8eba1d7c11a40d981b22b3405b8ad881b302cc05a8bba81970daca5640c990ee44ba05ec5b72ae102c60028cf48153001458c403f8b96046a013c007013e16040548009000e027c2c080a9000e027c01380632c060262013c007013e018c0138d710131009e0318007013e160406481372dee075cb0094b3007e0db402780bd01620d440b18073004e1cfcbb040c9800a032417c8b5e819302e400280c8807f0014383803f2dde313a01fc3910e0e0fcc06580b9007e1d8a065c00516be2ebcbdc8ba4819300fc17c8c352b6e317a05dc00518cd02e60029706816307540d6868b017a058a013c5bb026e1334b00857b0aea1afc40a81af02d2009a057c4792a19026600296aa80c75614003809f0b0202a4003809f00c60a5445f92430752160404c8737092a49f415e80bb015e131c6f340af800a001c04f8163102a06cc01584c70832023c3219737000a08946824099800e027c92183a90b0202640588127033606944a081d9062602bc4ce40b1917e0ea491f81d3118a250204cc007013e018c45f82950752075c2c08815013202ec31b81d31282066493e88e531561b9c4ca40998b02058c01597610366104c20c4063800a02641f180b1000e027c0318099092a58b41bb963330860ea42c097bb12890266003809f0b020264054c5d51afd0266003809f00c61cd41e384950e6e22fc92183a90b0203ac3e8816301720d743a180c90152026491f81d3035a1654a08854e81930ea40de801d06125c2c36f853881730014003809f02c620540d9802b011e59f2031c007013e1eec0758007013e22fc2c087d102c62504ab58005000e027c45f87d102c65d842c089412c3a0ea491f806300e606cc058c35d2cf902be0b480792ec102a61d481bd0266049c03185ad0fed02661d4859709aa25bc38140638266049c0544051abf208d2003c005000e57d437e4007800e57a402885892446014474e80630b6e02bc05c862712f6167c2df81b10fc602c45c08781013102c61d880b10f02452417c8c2f18620fbc61640b1999630dc05b80b08173) (ReplayFast.packedGroup 6 0xf221e8c2f905e60bec08d8bbd179e2b6c6048c1101da1e0405580b5305e131460243c997d20bec66c43c788de114a1dfc5d525ed0ee63098418876f160448d43b1a7fa019a1d7c0110805088e3038223239214ac8e942238a3e088a1d5c331138d06167a69133030a432a1d2c0dd16c904e6044808702710e7e2db80072b1a027a1ccc4952ece0aca175c6d305d5022e174808b1c290e5e018957900310d3636986d7050e13e449f41db854e0cc483741a5869a067c0d481a52446076a1cac9412b190e361c6914f22ca0c248a041db870e515404f8ee30e7e1d0c23481db123e0e321c9c04905850e361c68327068a44ea1c6d14d061a44fa1c3d58d0707165c4a0954d17950da6828904d0612412a1b3c0db054e41321b0c0b501b612d408287a90f56493c3e183612cf10d962ea854f0b2e17ea1b1c04907fe0d662d99830823f166408f435199120bc45fa42ad86ee0dac15641db83b643521a6c34906b600221a4c2fb00c100a621d8028868f10f40144345887200a2044c08900510d0e25f8028868310dc014433d886a00a219cc44100510cc62b28028865b1574014432b886200a2194c42f00510c9e2168028863f10ac014431d885200a218cc42700510c5e2128028861b108c0144309884200a2181c44500510c06221802885cb10fc014404baffe012a110c22105c90aa696b82a884bb196c12e41fbaa1a07ea17fc05d12110ad62a282b485eb190499f40a7814e1e0a177c0df09f90bae06f89d0854b0d0c19f8bd6844b0cf41128a4c84db16dc99280451195017602e83e10afa1cd4ab5824d24da250212fc4ab0b1e129a02ec95700ba0bac0a8c02502da050202ec5db0e6a1604afb82ef02a203ac136805d054a1d3c829904900c2097c82383d91e29090e121814085df0d7449342eba1c60022174c56b005108ae01485592a1a013c23c84030c8208aa173c7311241088611090ff0a5648b2172d0f32416148490b42e381b603745a0424d8baa0932043c08700510b6625c802885ab3ab40144147828e08cc60f418b83163c22169c2072a4e1bba168c2f931c10b3e0d68bbb05f22fca0d6c2f705f631220bbc1b502ee075a0acc1ad02b104be0978028859b0004978950108da4bda155c647267d0aa69bc941d05b90a9e204802884c70f0496b826309664e5cbb7419d833a46245db424984924004154902884930a9c15591988317040c07e9016825f0924b098f7508564702090c12f03160482045c08b005100ce0198028859307d420142c5931200a215bc0b90011081e103802885630c0401442a387de00a214dc0a70f3d0a5e3008756843b02d4ae441cb86be3d320e2c6bd00ed065ebd497028323165c2fb416b882a187430d816a830308cc59780b318b105ae96d801b003a40120acc18103ad031622b899b018904fe20f8028823304dc08c8efb0235047e2d085fa800b001409f8159024605aa002c005023e049a0b6c16d010a0ec43f9416d809a0f2405c815f82be015a042c035001501361798030805300a466a804d1622614cc368b8519d202149218ce108361dcc63c4085809a2c4461d802919aa106c1768c78809b013463c808505da30ea042c04d18f205b40148cd5010a1da4c088b852d0a215c3e78ce10f8616d426286bd285e1bb403b80ab0cd24a7c4e295b5122a1b7a042c02919aa0e840e2816d19d2438c717983f2b3e2f9404d8a8d010a06447938db50c1a1ef42d78f2883232a340b6877921c64e54a368f3a809b00a466a816d1fd222846748cab2b0a2a3494787c10f8e493c41981911876594c67088ad009906460b68fe919d200a466a9811009b5ffc5c24029809a33840b680290ed20e447f48c7903222e140698e5305361b0cca4829716210646014816d1fd231e427785d7096a1134176819705260bc461d872f0d862f9434b8506809b00a4ae9816c805305b46748781009a33842da8029170a176431383df151a338c77782f9195630ec17982a318f1013667485cf02da1e0415883912f72209461d8c79009a15545888e1f20561f0435382fb11921aa45f2404d970a01340c8816d03963a7410e8ce883972c441c781ca843b0e4402683b3043a5c94588421d82da08740038ce4805300a463c83b32cf21f3c927880905f230ec8458b1131965f8cbf783a5195501360b684c5095e174c0dd816d07663384226967901b60e443c096f10f9e1f4ca58804d2e4a39143fa8c3b0f361c8c6728b11099226ac25285d50b6e16c4203857d0fe1013625785d3037605b41d984c519c21134026967883232e1454682c506862f943c082b728da0644b0442b78f020d0c5f282b70322578a15bc16d0baa15f446688d10f861f54be2817f1d2e0ada162cb850ba62a340b683b307221e0471683cf2e363394404880b0afa493cb4f816d0baa174c0dd8eed0992126c3fa42c3880240e41ff42b78bf22c42158c3b319d10976a13825d11150ab6ace80ca852f172423242898afe06b203ad3c700ea51da139c27302860e3c0934273871a0e54095426d81b603740ca426581960b720fec76d050e24420adc14305f2056a02bc057001104ce099815a837306e405a81fd1ca108b622683d4844f118c20c4033844e08ac019822d1f25098e96b92d884c3433c0be909484b70e7c6764259829613d4aac425391ce19fc0299254849b))) (q (ReplayFast.packedGroup 6 0x63dc09d832901fa3f4a0a9c01f004602ec01f958501c600840a980f302060b84032815b9ff20a541324153811e0da209dd8f7027a03cc78e83091e35007e01184af017600fcac280e300424aa409d8103098a007c266890928aa649c6d28152803f00fcac2808f0176008c09d84c50042040c95485b3095e038c28585092a22078c4849455003e054a09dd2a90b664a7c259846305c21754266813b0cfd008e01f85b301764a7c01080232552549c03c80eb25b6039c96e85d5099a02942d8837b05bd008e06a84af017600fcac280e3011e008426280eb30e249ec7f4815305f60bdc0448023027a02d466b413d9e163c341848f0e8047038c2628fe90b662b045738b27163e06ec14a85d32d3e11343eb859309920d64284813d0e0e0ab4582885f0045054e5f18ad30f322f9c0a7c38f2e3e02d43e087c7255a1eb441981052e4a2d34226822d0b9e0c5c2524143b12a2f8c17c879902920e44b928bba826f0bdc0d6808906c22b9a05dc03f2b0a038c01080bb1076216c01f40bb807e5614071808f0176010c04b92231d790406080906720de0c3483e41018202418c1a2907082030c24193906881f7053c1518c8705f62f3205dc101007e5614071808f004202ec75e84c5318902ee08187b901f603dc05d8d5f314235840198f9106123e04027822b0c82100423983bf026b0a9c04f40bb898a033c05d8f5502473d441848f4e82070b8c17d8928820300fcac280e3011e3c540818101098a3af4091813500520ca4181906325d641a209ad067068e0c5c83e92eb20dd048ea7d887f0c264b64091907d065641ba091c329060641c2080d07700520ca4181906520da41e40279467036e649a05dc29508f2272c75e836b2f1d02e67e88fd5068a3f5a026c04d2062409c184901e809b013480e830d2049013619383452035012e0fc813505ee066a01fd585004b002402680090096027c0108035004e09cc04782fb0362057c05c8085003202a42e5802500c21a5c1ae815b007e045cbf781af0f9e054cae8404b811e017400482f905f6048c0259389017600dc34b835d0e321c541cc8282809700d401380a90042021401281010095048e01a802700321e0401a81a30151023eac2808e800f001c04f408f8b12023a08dcf8d027e3e7208cd1ed240e0c5c7d540a381460f1a07fd15d068e44f2074cf9b027e3ea2047c05701d2023c1ae98470b02161c3d9869709d64de420183d91e9e3d5c1868f5081d3162401a802701d2023c2ac85810b0e027c07f811902361c4409b4119806a0bec0b48711028503fe01a8f5b01120462074c5590e0e162401a80270b02161c04f811905f604ac0b48efb028503767f48bb0814361c4c5c408f8b12023a049d14522aa0c348b9408f8242160404f808f25b60a9c2c48035004e06a40d39095225e161c8ac83cd025605a409181428043024c2c480a10126008406e92e906ae065a06ec0a101ba024407f80930bb23a4c34b9455071a3b341ff40dd8126176407f809f1d2602841f1802101ba0bcc17d8acf179a02d4074945504dd037605081a50042024c12085d901fe027c74983e301ba2bdc6438bc9016a03a4a2a82a7202a095480540dd81260f8c1788ad50bb23a4c5f980b501fe027c050802101ba03a4a2a82a7032e3f4a0a7c35105e60bec5e740ff812602840b3838681a70d740d240a18142024c2ec83e300421624749835d0c4e3b342cb83d30ce6027c196818d137e0bf2050c093004216240d9885d0042024c1f18589036a17fc76681b302c21764749931b014206e4a9c809d013e575c1c686e501a60bcc17d8bd5179e1e04196916c81a72ec41508351065a267c89291690fca4532050c09d01fe0284069837900262ec437286e331fa053a0dcc57f252902862ec80ff078a51dc44e877b01423b24147418d9eaa03f47fa40ad8b661334ac8829b0b61024eac2809305e60022049c021006101f61c68053109d0086ac28093015a3fa41e0962d00fa07cc1f1809f0b12488c31385ff0b2e074c18d8ecd019e07b434686910dce217c9ef837d06de0a7449b81b90e861cecbe5818d1d9609dc17d8021065a312a0dcc0030e0a1d2438b818d04ee0bec010851b037109de06780d904df0a9c7f841ed871a0ff44b695fe83a716242ff9223078258b414a82a91d9a07ec42f838c812702b41e0962d00fa02447f485890d2e0d74049939e8347002cc1580b082b71e0493496eb0f821c1c46497df0ea902b6056958502430d2400440ad824a04846b8869706ba02b4070c95d273d02b61ae86971ae2027c0928121078203840d1829509d60aa427b80ad1dc625b40ad41a3ab0a015a0adc403071904866b880350782027c0039585024a161c18d812102b6074c1ee81a30e8a06a400181a19e7614ac7a8415b9ae2027c00381250b0e0f0418d81212b0a00d434b835d07ba0b64153914f1ea2452c0d081a70122131c0f681f1110e433c2cf811506da0c1c13b85950b4209bc246927d276254040ad91550622443a137c6bd051608ec137427788f211f489d93770c5e0a5412e82bd04ee448a1eec2a7225d0486ac2803501fa0224090835d07b104860e9812087b3020c34b82912a020f648a08317229d0f661958347227506e606786c104920bdc0d68c4b18562b9c26581b884932edc153824887ab0a9c7c943d386b6) (q (ReplayFast.packedGroup 6 0x165c14b40cba25e44b418691348187047404240b38166298205ed14b227a0c348ae40779f5a0c5c90440338282075c26285ff013a22b49b3874d013601dc37786b9289a081c019848330e262c2016c3bb052a0e849b481711aa600b4c38927d0576442413a40bb952e0504ae981d6816702cc51040518566014205cc29507821044725982d0a0e0acc47540a184860022045c08b025204ac0f581270766030a045c085251e1f1c419808b1cc60874088408b843a058a040c19505e204c203cc2f30f02043201dc78130550086010803b0a4214ac837403b9c6a4102010d0732102147c8224017803e008c010803b03ae021c7a68017068601e200bc017003e020401d81d7010e008404582fb01420e4456c82e91c29022e6848bf3163e0e740454079803e008c03c803b03ae021c7a940a1802e0204010802307a1005e00f835f0242008c03c98c50076075c44485b7010e62ac7a980bd2c1a0d0c00b825b1e75020600f8081017200d41af40818046007c01d81d7010e00840e58583004601e4c62801f0076075c04380210e3a02040c58f7b2f5e0cc4bd0809e81031c7418585830b66136c03c803b2d8a0204b06809e810301e400f803b03ae021c011833101b23e841a180bb05420b3a03cc023003e00ec0eb8087017201e4050858306be5b14040809f01b200840658be281b30cc48c4845b25524c1c3a183aa8103160cb62871d0b66080426697a109be094c10783232a86020416780d58dd208cc03240cb8b065b1438e85b309b60c2c04382f905f602ec198809f0402017426697a109be094c10783232a8602040a48bc301b203b205dcfb51ec618ec10687df25da228c44187130c121bd43418fb70e863eba050c01f01720d7c03c803b03ae021c010802301760f2406a82f905e60bec7af83cb1c2a032c06e80a1317a0ff438d993c81bb2f347f487811815032e185874d0e8a1d2c2fa80031eb63d5c316893b11064bb41068f4906424bc419280cb247e2b6206ac375003e02e41af803b03ae021c01180d5013e12cc06e80af10de4bc498498bd07fe09243748011048e268206ec2a7126a3dfa06ac0791fd2007c05c83c901760d7c01d81d7010e008c2be97651f7203740fd955101aa02841438f9317e64aa417094e52371037604382cf014202bc9789309317a0674c7b82450dd103560fd955101423e0c1438d0f061a3ecc7d7876b091d02ee00f803b03ae0ba41e440b98042007c01d81d7010e008c7a64079898e00ee0108023003e00ec09c8035039500ce01982070b06100a01dc023098a631401d9527036e149a01dc02300f22ec426298c5007600840468023318a1874b4b801f06be0c1438b80b9040e4b5405d8be305ee268453040bb85f20bec5da40b98e9a1d0c0c8870480f3008c26298c50042007c03c835f036e0714330808da25e44c418f8f4c80f3131486381c50cd2008cc62801f0eda01e404380b906ea352404640b9810e008c17982fb1a922f1c046c2db05d501e63b88a8a8043007c03c8a8b0046008405c801f017615f404f808700f202342ec817303923cea01dc7db07b600ea046c5b5011902ee05c9223004102e600f806b00420cec01180bb01721c7406a92f1066a083c3ac40d583ae021c33f809f06623d5205cc0bb003e075c043820900d60cec01198db017102ee00f81d70412021c03c806b00420cec011858331b602ec5fa80cb85463d3a05dc01f004215f404f806b0676160cc6d81d7010e01e40118255126a3da495482af1efd02e61e480a185d205a203cc01f05f6292c1e68023010e3d7a035c225054a2f8c9c18ca880770b4c37781f5050d008e00f809a804300fc0e6401f8046007c05d802124f64ca2011c0bb3156007e05c8021011e00fcac280e30176028400f84c500461b94373807901aa03cc06e813b01d65fac163803b1f263e0c7b68fb31f6201ac23085a5035a032c946403b9e9e0c2401d8f971f323e7c230940f0c6a1a64446889511324bbc36783f71f3a138c39d8f9a81bb4aa4a7282e11e4a3c6c78c82cb01f5035603c813d2552539417081031e0501e607e80f700f200a40b394e51fa101e607e98f7203a53940b040238142008c07e807902be054a03cc0290606407a011c0a10286063401180eb02060372011d2a9098a3fa40118079014b3f041a28f8e8047056c0114079895e0354a938079272e039c33b80a505be0eb40cb819b0ed6053c17d98d704e1066e7df83451f19065e7c483451f79053e5fd8c0b029e2b820a1c14302a63e0c1868f9282d30a8c7c141438286059c0b44143864e0c240a141699efe0d147ca416781fa00a4194901a82c30c5c812415f81fa0d1c80e4153a06203f47d741439f0a03f480f4137868a3d3a06ecf1b068a3c8a05cc02124f6023c01f958501c602ec05080b91762008c1138166817300fc262802124f60694047958501c602ec05080dd0dc61b9c09b815f0482040c1f38161017104de373927b316e46dc7fc810302010376010927b011e0afcc5b91b702b6040c1b440a1814249ec0a940a1898a028406e9895026e050a050c1e7098a0afc050934a82bf22941b592ba82a7598ca4d807103d2008e5d8989505c2131409b80d900c9007e01180bb011e007c0a9813b827603dc0af415382a6007c0478167921e0e320b0cbe305e62f3405a8ace82bf) (ReplayFast.packedGroup 6 0x155a011c3a90046018434b84950e6201a2030c0090046015411c821700760ea42aa85b700c248fc00485d5258601e2030c0090afa008e00487c9001201540308555007605cc84581d7047608e410b83a9052a0c4c0368081006a09f44e58022810300247f4823b03ca09fc9cf406d84720a5404084d7060e01b49ff8114810308ec159953304f201a6034828280db135c1838705305a0b5c50786970e966182030c00921163fa411d8239042e00ec1d482950b6e06f439c896d0d2e18843ae870126f20e2416b8a0f2e321a9c04a81270be6076405182ee80ab002471b92430012155401d8173013e01b4030805503ae0204004803b03ae15540b99593013e018402a815703922dd419f81848103020c1988f4280db002401d959306be018402a806c80f3080c2a8406d87520a5492189cb001238dc34b84b30561018600480552b2600ec1d485b72486076491f80c10b060534030835f0e8a1d2c3a68299051a60cc15c828280c3075c030984500d501860438f4c807f00242c183a9007e014c063897280ab002401d809b0012085c02a803b075216dc04a923f0012007410b803b0461015600483a9052a15542db81d92f6a0b741e180090aaa0ea42db81d92f6a0184036953305020152036c0091ff217fa02ac00900c20ea42db81d9018200ec02a809500da1a5c0704061801200ec04d40558012015401d85d500ae0114101879c80af00241d495a480ab002401d83a90aaa16dc74f974a807f00242c1829e806b020c08440258f920022011d2b7056100360918f55229a0c5c89f400b854e43c2004c009001a60440049367006a002c01f8022801b0024ac28009001a00941d095690102002c0a0808501520024012928f0f82493c1d083d7075a59e2012c00d001600d4011c14102660bdc030400da6ce0022005c00930a6002c0759367004a003401198c4804b00249b398530102002e20d8009802e00240128117001622040d58035014201e440488c90321002e012800b022e015c09281cf0282422c0548085056e3b6a005c117078204940128141006a06fc34b800b098e1bbc37880550dae1a9c27c808b00ae044c0fe8217052a0ea406f838901721c0416e820b0ea101e61c88079079d045e01281510011044e34b86bb0eda0864bf684c682133cec76781848107020c0c28183031d040ec4092d881870c0c01491f8814b02947dc4077823a01da04cd23127fd017e2bf8386805b036c0164031aace0b841b7827b26ad00b6018800d098a56140eb8087009612bc0168285013100b60618031001a1314055802d00bd030e018800d098a56140eb8087009612bc04c969f0fa61e6c084969f0fa61e6c3e787c3010e0d8463d86cd21ea3a6c12f82d50e4633ac2038d8b19d9026658d836119e100c600684c52b0a075c043804b03ba12bc1d1953d2aca106c04e83d70156045c075833b075a036c78a828503be026cba4815706961bfcaaa8cfa805b0e840ee935724fa1b8c0164027820664da006d5850096131c0e896790f9e1f0c006809906ee0a5401882f102a9003602581d12cf21f3c006839b02821f0c01383a305ee0bb4030803107764d8a04cc6bd074258c416096d70151012e0258fe9007e012c7f481dd01321da4004816d017502667f4841b2c0602740a080a903aa027c19d80850662064a025c1dd009603ac02e890906ce027a025c04b018625a404c40c3898e030c35e804b07465e0cb5d883129de1ba436181170676058c25780310b7606f401f83b50526112c36a809f02820cc4c3d40c3832a012e06198730095030e054803f01860bcc0b681868187044c0618164832b61b404c404b81324d9c0254191856e0e5a0c5c29511fa0b72058d0cf00c7435418690cc807757d403140278152030c0e34019ae9223e2005c0850016058c004801901623bbc0a0400b801200d40058035004e02a40b18019007602c20b1c18b00ba058c01f858b03aa0e2a0c5c05d013e0cb40584171879a03f20b1c03f110105860b081628187030c054400f85a2003a098c1311f4d01de03b91ee8247048c01483292275010602083f682d319941d8416382c6479a098c13123d1059e9f6883e82c7480418b8fa482c3058409f831f1f0d05868ed83411f2d057e34b80bc82b71f2c28280e78c26039c00d92d882a7459c7ac830300520ca48b7914312a245420a7cf4f067a3d5a0a4cf33063a3cb20a1d09721360c04794413b828604ec1a0833d1ef9050e8e18f79068e473209dcf750602471209cd0f9068243b209bc2a3227904c618b8341240504a60948fb082571d344dc4129863e4832093c2b1269603fa090d0dd1e8a094486f411d823a04fc18f8f8e823b3e7c1a091e081d303a49028fa9062e47aa088d22506823eea086c33d068e3e9207fc0ff021a0c9c1958fb0821b3e5c181920c820755cc3a7846912da1f2a07fcfbb24560ca490940fd9ebe452418b915881f703ec7d88f87068a3eea07dc0fb23e60c0c8fb40fb868e00a491540f781ee3e5c7d883091f0d03de07b91f30652476a07bc029062e4832074c0e923ba0c7c7c540e9868203a2076cff11fe60c7c78240e78c2a0fe422940d581fe3d4a002c5e102f6001406a833281c73d541938f5081ab62f498481fb01a903767ab81371ea902f605e80dd228204fc8a740dd867a0c7489d40d98b2a)))) (q (q (ReplayFast.packedGroup 6 0x515c919406982ce057402a811d1c66649c975801100d263620b3c15d00aa47dc0ca992682bb015408e8e332286016e4a980df00b60644009801125b2256430983fd0a06063a08eceeb1d461904298410780aa3e1c7dd86410cda041c6b68400820f19046b58e33324e4bac008840300d3068c236806880ab38cc33e80551f0e35ac0738fb105ca3e940838fc528ae3cd40ae806d08da056c96491791ee2047428a80df059a16c40fb854327363d1a0aec64b08d61004009801112a625640d4410781ce3ec41728fa51ad638cc08391790a8e056c33b883f00b64b64008819082b701b42368166820f039c7d882e51f4a35ac33e8e330dea041c036846d25923dc408e851501be0b342d881f70a8605a47a3411d813e54e42908f46820f35ac33e8e3325e23d944f184db259207dc01e8f3512a6037c02d40e78146047202ad143010e015202dc15b26350156180830300b6487c02a89531b6211e483f80f120650156181830100b6487c7708e3301be0b348cf826b00aa028426685b108da039c20080130022256202ac9e3259246ec057903301be14547708e3300da11b42d893ed0a8645e488080670fd21edc9fb80f1218241fc0298055272d016e1808e33039206dc05c811d0a2a030429d853d2a0245e487d9111323e4b2402d863104d646d403387e70fd24bb43db821127ee057418590bf020e24aa08ec05725b6072c20a40b9815202e408e92db0397184c1d741c983ae02e41db41b780f6031c236819902f214cc96d8415003a629a0a4c1491e5d05460a896648237046c7ce83271f7d046e1948303242d046608c811b06820c7c8ef41b586560c7479741aba4320c047cf400b8662002a0d2c781151505a637a81688333028406384f302f1062e9a681788187030c84d417ba592062a06ed04d061a414a061d095061a424a014c0dd00520d1c181913e814b0294061922f068e47d2064c2a7019105e62d8807f00030dcc000405980b2075a0a8c0130d3d03be7a08f3d067a3d12014c02901b9038e1f481588053459401491408123038c181832b229901f606f80a110f1017ea2b81b48083037c054815100fa010404880a908020ffc1dc805e80fb010403e835d015206dc3ab854b071903968259051068a414a064d15122b2025e3b0915480fb1a5c0204047846a0a1c0724041808202a4021c0df00de01cc0d5859700fd01060cc81a5015205ec04b80450082010c85690ab216221dc1a290b280871454021912d03c244ca021c0c92269010605481a5012e011402381990a2a05ec02092a910ee010c03e81c903960f9c07787df25be4594272817883970c3c1348855265d072603e91410ae644fa03ed09b21320d148494043808642948548345214d010e886911503c2444a020c047221e011484a80a903320724021804500fa243c89d863d01c2448c8a68ff1049e13940778adb0fc202d4977804080fb0694054807c8393037c05480a1099a154c2ba80968333037c05481990aa6526a0ccd5010392443c0cc81c9034a44ba0ccc2f50392453c0548049034a5bec31881c90332526c03890cf04ba448a0e4c049293d071e1868309245d06be19391f88353037c281405f835e13340cc81a88013017c0044027804e00220e2c289001106ee1c9800883730e0c00441b7870e00220d8c365001106be91a8008835b0e5400441ab979600220d4c3590011069e1b1800883470efc00440ad815a00220cece370011065e1368008832b06dc004411f823e00220c9c24d001106461618008831f094c004418784b200220c2c2ff001105b6102800882cb25ec0044163921200220aac8ad001105467498008829b3fa4004414b9b1600220a0ceb1001104ce6c0800880cb0194004412d9e4e0022093d03b00110496974800882473b34004411dad42002208bd53b00110456ab5800882275554004410baaba0022084d45900110386992800881bf175400440c78be60022060c577001102e62c28008815315fc00440a38afa0022050c5b30011022e2ec8008810b131400440838bfe0022040c5fd001101fe2fd800880f717d400440798b6e0022036c5b5001101a69c9800880c319b4964939705c1015e2c1800880ab184c201403b8012168c2cd85fb000300240308055007616242c1814b00020e1426281d713460aec6e78057066501860048589098a075c0438d4a80af08cc6c24055807600041c08337001216242c1923100124ffc2be84c5046e53fc030403b80120e142cd81d9247e00ecafa9347025a15f405784c5046e015c02a97c930b2018696d82c480af0024afa809b1c36352c1a38e3080ab0d4c23f894e807f00fc004403b8012160c004859b247e0e7c37f857d25b600242cd81d9015e0dec91f839f0dfe4ffc1eb803b058900fe26281d680771d7c1c085a90e9a08f40358068806b18640044023801216dc1d4923f0012008c01d959306be002401d80232b2601ac0048023075200ec01a975300c2015414a8057007e4de49ef866f058901a673f8d55062e39ea02bc0090aaa018401d803526ea008c04f805526f24b1c1114035a486002401d81d7001200ec02b86ff2b26008c02a835f00e201ec2c1803480c300241d485b7247e002402a803b00c2004403f807b0dfe080c2bb8bca80c300241a7802300aa007426a810b27be00242ea86790cf6) (q (ReplayFast.packedGroup 6 0x45400f80370d2e0d7423580d9083a0ac2015c009032a02a4020819f11c602740dd8017080e1a5c1c64009801202a401581b280372f8c3cc801a80570d5406f81650152042c0d881ad038a1cdc081401b8f022f845a68ae10eee302a002c085028a0192001c0830003028c00d8001000a1d34001802f00e6019a001c0050e9a006c001401d9ed63d8200dc001000a1d340738057003a023c00d80bb01f6028c01981a48037015c002874d0002006c00ec2ab0de1006e00080050e9a1bc402b95b30022028c04f92db0251000e05e80018146023c02b80c700f600040019455010a4b6c008816b038606f40e08059246200aa001c0050e9a023c001801b058a38ac02a401b800a023c02b809b06a60072001c0050e8a000c3a5874d0146023c02b801b007e026c1258281013e021448f809301861bd401e852b00c500f6887803d227500fe00d80050e8a000c3a680a3011e027c0d0803f04c20cac109401b800a1d34051808f00ae006c162807b018e127c0b9840307fe06fc30b846d0315006e0518038800b006c0428004806b09fc30f82e0803b1bfc9ff40058036007405199270e821d1c0368005013a023c040859f125e1a5c32a96cb00d602e4898401d800a0074017c2d901a9007600280a328aa02f200dc0050146023c0eb801b008a007401a807b005e515409d8183029e3d4a01ac01b0146515403880c7006a011400e801b011e075c051805702d6384c0c18d4880e303dc022801d0146023c0eb800500ae096c04f815717120d0c09b4035800200d2022c417003500be051801b24c2514c04781d7013a015c03c807b2462115c03a8ec0803b028c00e99270035007600d80050146015c00e80ef018e01ec0008deb02d5007600d80a328a9006e03b808d011e075c002802f058a032c00d80c302fe02c200dc08f0136015c9ff8099008a006c00e80710dfe02bc0cb402f8146027c04780050e8e1b9c34b809b005e03f41538096811b00140518077013e023416287470dce0322057d6fd01990236051808f29b6026c00983e9037e023405793170d3e283a057c00100f6031c0518057021e05e2046c08f047d01de047800500ee057c04d407780ee0014103874102321d1c07486f5025e1b840b882d9026101de002820700ee1d1c0748761005d01d634b83430411001609a80a3011e015c002805500ea023404281d7123e0312046c00100f6031c1f4840307fe185c23680d080eb001406380a3011e015c03a80b331b101d60478005018e038402b80af08ee540404e80a3011a03b403a80130022127c77b4075800a01ec051808f00ae100c92f83ff0ea211b44b68dab278e01d4c3b40eda4ae050410f8bb081c3012446d408d80ae54041484005811e028c002808b011a02ce24f81ef03e20f04bd4408d80ae041c002c057000a0b24027805301c1001607380572a020274047800505ea501c095869700d60232002c0ff02da023c04e80e700ae04e4027804900a603b400280fb01f201b405d848b0d7a1e04059413980ae0b2207fc0a3011e0fa402b98d901fd04d602b95010146023c71581bf02e60dc41bf832f1bd6373470689071c2500f6274803c8263046403b81310cba1dac0ba872b11a904a615380871ea104760488f5682233cc479983271e5904367a18f3d068a3d1205fc0db017d03e608680f91d8205f40c4831f21c103e608680f91d8205fc7a2831d1e7d04360a4810d21720c7c85e400583ae636c0028142821f1bec15a8750821b05240da8301216903fe05180ff00ae023c24f8173020f05541ff40ff882e02f2077c0ef02720d1c18090ea81f703fc0d580fb063e3f0207fd22724120cac7d640fb863a06aa07ccf791eee0c747be40f78116020205cd12d027e44ba033d3bb0ddd00be05c802f00ce058407b930900da636402780f881ef019c07b80fb063e0ca402b921e81f703dc017806724020ce402b812881ef00bc7cb80671f4a0c6409480b902c203dc027805731b103de07b806d00ce03e6ada808081ef00bc033816101723e5c7d283190252015c98440b980ce00bc05c8f971f4a0c747dd40b981720c0418f921281734894195920080cf00bc03380b901ed0156000807b018e53fc02984ff08f211b423a81790c2e015408780a909b103de8a8832b22dd02e601780b901ee023c0338085010e075a05cc0f90c82015c05c40f9a2ce019c194802f22a102e604283fc80cf00bc7cb806701ee03fc7d880b90e921d0c7e38fc522f203e437a86630a3a5404c6c8f6500a618ec79a84e7062a1c4c44f86e511524f9c7e140f9a2f2052c28e809e8173019c01780f701fe0214107817680d301ec06385b103323ffc30b83fc80cf00bc7cb80a302690156029810f119663b2017ce33005e0fb402a80fb00ce031c03d80691ad60214051810b02d501a61a3916e80cf0154017810d02210156c9380df00aa01fc036815280ab028cc93402f82ba015408e81072592059c03491bd04ae4b248de8e3302b602e420b92f3220a45e403387e70fd24bb43db80f90a2a037c29980c127ee1204a8090c5206e46949e7802f0c52184c10892d906161bfa07cc15b1c6606dc9128db101f242120add2c9237a01b4719922b06724894236815b22f205a4a9c809f0a4244120b4c6651c66145406f85b10a86441403387e90f6e218c9fb859d218a) (ReplayFast.packedGroup 5 0x25200ec00f000e187c04d800100260064113801b00164e8c0dc81148017003c003861f044e02140eb809f0662055c00580952e920fa40798fe4801701bc0054019800e026c000814d010a598c48f8049003a1004507861712da0d32009c013000e026c34b8001001e187c113808513460e349789663141e0afc0024013800e026c34b8001001e187c113814d010a004c00c8b6116aa1e048ac82a7003e007404f4019810a001cc2c809b0d2e0004007861f044e25740a684af05f22e4c22680b731de01343838049003a10043a786170e71004e03c800701360a5401183a906a608544a78e770031003e003808503ae03ac0098079001e0094013989f168a0ea40158019002201cc34b801b2cc6272c20086e90d46184c01086de8057003c0138b45004a001c04281d7010e004c0de80eb1a82000434b8f211e460c9c1a28f1d00b63c6a013c025000e02140eb8087002603ac000819d26ce027c04d802a804b003c1d24021800201740c281db013d003e016804b001e099c00983a90096003c269802d0436001c04281d7010e12bcb3c87d30f5a0084082400f801e004a010c0ab022d003e025802d0436001c04281d7010e01e425780db2cf20a1492780ab1012003c17982f90c6e045c1d389f71831003e0168007010a075c04384af01b60a14055802513c2117c007401b80021a5c0804013800e02140eb80130036021c0008f55134603cc7fa401b86620ba442c8113017d004e0758007010a075c00d80871b46368478a805b124a51540398877002603944ac8126803b247c060807c8037009c0558021000e021400d809b0092100407a801c80570cc4790402781d6001c04281d7010e3f344d18f14804303ac00d802101ba412a010c007047d007604281450466051c016800e8037001c04281d7010e03ac78a40098c3a206c17340078002001cac28697002d001e004802b000e1d5c3ac883f00be0ac2003c02b0012000c04f8007010a0d6c1aa835d003a0ac4052937925b620fc0b184152a7200443a7861d0c2608a439081230036467401085210112066a010d19d021a0c0c090401d80560024001809f000e02144a98021003a009c1ff401d8e9e4bc41ae83550022013c02992c7054e0074019802f0606483c8ca90b7235a18b44798d72805f3d840888f0d005e3e6a019d0b9232e409c90a802f862a2f6c05a8ad0803b08bc00e402192a61cfc325846b10fe10040919871100e0084110802f06560c9c4e3402f844200bc7c980f1204900be08d83030a423cfa015c0d3000602143ac802b009256a2015c00928aa0e3200fc1c7035e47d2004c02b0012065405480df0216))) (q (ReplayFast.packedGroup 4 0xea006c0010016047c0068011032619ac37386e5000a022c34886970032003a008c00529d25394084400fb0ba01445d8400d810a000400381d7013e649c198869701360f52005c005077a0f5c1b78085024a04b404e800700161b94a7493072bde230cbd4946700020032005c005077a0f5c1b9836f0fda0214c088125025a02740df8007001601ec20b800f058a026c461827b0072029c29a400f800a0ef41eb8373024a04b40df808500d2054435086e88017033c04581bf03ae01fc08f85970142061c005801303020ba40c6400b9186069c131838c800b001c04281d7001e002c20d802d0022000404389b5002a026c30f89a300621b8c94e8004802b0eec00a8295074205ec4e582b0802b033c0a280139e223c3c69f8327068a3c3402d8f0a80230004005802d001e106c04286e70dca006c00381d7010e018400980150022519a00dc83b26d2033a00ad29d028a04f2005c001002a002c007801b0dca0184006401b800200a200cc0df00021b9403086910d1a61740234015800e021400581d7003200541ff80570226027c4a983310122459200ac00b000200460298011002a001c042816f02b1006604280072612083ca3380570226038a009c0070136003c37280348017003c003861f0136089c00080130032006c005801d0086) (q (ReplayFast.packedGroup 2 0x2c050807e8017075c198801107a900260068001001600140458085021600240078011923e0e32007c00b0002003408e8009800a022c08580090022003c06b86e9083a19140ff8016801f003c002808b037e02140038109109a4c647f388c32f5202b42a898ed02b10046002808b2a4e63e4a1f400f86e6) (ReplayFast.packedGroup 1 0x18007010a075c0438009000204cc0024009800202140068009001651544a980288017001c0428009013e003400080050116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38914 : (runProg 6 (evenMask 217) (s38914,get4 s38914 0) p38914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h27 h39 h46 h62 h72 h80 h88 h91 h100 h103 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z6950,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4655,Z7771,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u100 100),(R Z5376 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6276,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z139,Z3793,Z7156,Z139⟩,⟨Z1029,Z4980,Z1029,Z1029⟩,⟨Z1968,(R (R Z5527 u27 27) u91 91),Z1968,Z1968⟩,⟨(R (R Z2649 u56 56) u60 60),Z6504,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4123,Z7378,(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1278 u27 27),Z5114,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2178,(R Z5710 u100 100),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z6704,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z569,Z4380,(R (R (R Z7487 u16 16) u80 80) u128 128),Z569⟩,⟨(R u93 Z1495 93),Z5246,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2278 124),Z6040,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u62 Z3268 62),Z6840,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z6996,(R u65 Z27 65)⟩,⟨Z927,Z4910,Z7801,Z927⟩,⟨Z1820,Z5424,Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R (R Z7200 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨(R u39 Z1996 39),Z5571,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2719 113),Z6548,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z4167,(R (R Z7413 u16 16) u80 80),Z475⟩,⟨Z1344,Z5141,Z1344,Z1344⟩,⟨Z2199,(R Z5768 u100 100),Z2199,Z2199⟩,⟨(R Z2997 u126 126),Z6741,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z600,Z4451,Z7549,Z600⟩,⟨(R u93 Z1528 93),(R Z5276 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z6856,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7059,(R u1 Z45 1)⟩,⟨(R Z983 u91 91),Z4931,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1836,(R (R Z5448 u27 27) u91 91),Z1836,Z1836⟩,⟨(R u113 Z2551 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3876,Z7273,Z290⟩,⟨(R Z1145 u88 88),Z5062,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2045 8),(R Z5608 u100 100),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2785 u126 126),Z6592,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z503,Z4231,(R (R Z7447 u16 16) u80 80),Z503⟩,⟨Z1427,Z5194,Z1427,Z1427⟩,⟨Z2229,Z5960,Z2229,Z2229⟩,⟨(R u124 Z3086 124),Z6771,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4496 u27 27) u91 91),Z7688,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5322,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6154,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,(R Z6873 u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,Z7101,(R u1 Z99 1)⟩,⟨(R u24 Z1000 24),Z4955,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z6418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z4065,Z7344,Z340⟩,⟨(R Z1197 u88 88),Z5087,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2146,(R (R (R Z5663 u27 27) u91 91) u100 100),Z2146,Z2146⟩,⟨(R u120 Z2867 120),Z6636,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z539,Z4320,(R (R Z7466 u16 16) u80 80),Z539⟩,⟨(R u29 Z1468 29),Z5221,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z6000,Z2247,Z2247⟩,⟨(R u62 Z3169 62),Z6797,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4555 u100 100),(R Z7740 u128 128),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5351,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2433 u103 103),Z6210,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3495,(R (R Z6917 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z6961,(R u1 Z11 1)⟩,⟨Z894,Z4675,(R Z7775 u128 128),Z894⟩,⟨(R u39 Z1770 39),Z5385,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2496 49),Z6288,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3799,(R (R Z7173 u16 16) u80 80),(R u8 Z160 8)⟩,⟨(R Z1036 u88 88),Z4990,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨(R (R Z2653 u56 56) u60 60),Z6520,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4135,(R (R Z7398 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R Z1304 u91 91),Z5118,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2183,Z5718,Z2183,Z2183⟩,⟨(R u62 Z2952 62),Z6720,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z579,Z4395,Z7494,Z579⟩,⟨(R u93 Z1499 93),(R (R Z5251 u27 27) u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2287 124),Z6060,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3317,Z6844,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,Z7004,(R u65 Z32 65)⟩,⟨Z933,Z4915,(R Z7816 u128 128),Z933⟩,⟨Z1824,(R (R Z5431 u27 27) u91 91),Z1824,Z1824⟩,⟨Z2522,(R (R Z6321 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z244,Z3850,Z7209,Z244⟩,⟨(R u24 Z1108 24),(R Z5015 u100 100),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z2001 39),(R (R Z5587 u27 27) u91 91),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u62 Z2742 62),Z6564,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z488,Z4195,(R (R Z7421 u16 16) u80 80),Z488⟩,⟨Z1350,(R Z5148 u100 100),Z1350,Z1350⟩,⟨Z2207,(R Z5782 u100 100),Z2207,Z2207⟩,⟨(R Z3020 u60 60),(R (R Z6749 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z611,(R (R Z4470 u27 27) u91 91),Z7582,Z611⟩,⟨(R u93 Z1534 93),Z5297,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6126,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,Z6860,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R (R Z7069 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z988 u91 91),Z4939,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1843,Z5455,Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z6358,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,(R (R Z7293 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u24 Z1154 24),Z5067,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z5619,Z2083,Z2083⟩,⟨(R u39 Z2804 39),(R Z6600 u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z507,Z4252,(R (R (R Z7452 u16 16) u80 80) u128 128),Z507⟩,⟨(R Z1439 u60 60),Z5202,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2233,(R (R Z5970 u16 16) u80 80),Z2233,Z2233⟩,⟨(R u124 Z3093 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4516 u100 100),Z7698,(R (R Z693 u16 16) u46 46)⟩,⟨Z1606,Z5329,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6172,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R Z6880 u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z7131,(R u1 Z103 1)⟩,⟨Z1004,Z4960,Z1004,Z1004⟩,⟨(R Z1949 u46 46),(R (R Z5509 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4079,Z7353,(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1202 24),Z5091,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2156,(R (R (R Z5671 u27 27) u91 91) u100 100),Z2156,Z2156⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6652 u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z547,(R Z4331 u100 100),(R (R Z7470 u16 16) u80 80),Z547⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5225 u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,⟨Z3211,Z6808,Z3211,Z3211⟩⟩,⟨⟨Z767,(R Z4567 u100 100),Z7744,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5356 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2456 u46 46),Z6228,(R Z2456 u46 46),(R Z2456 u46 46)⟩,⟨Z3503,(R (R Z6932 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z6966,(R u65 Z19 65)⟩,⟨Z907,Z4707,(R Z7781 u128 128),Z907⟩,⟨Z1789,Z5402,Z1789,Z1789⟩,⟨(R u49 Z2505 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z3813,(R (R Z7191 u16 16) u80 80),Z181⟩,⟨(R Z1041 u88 88),(R (R Z4995 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z1983 39),(R Z5542 u100 100),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6532 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4147,(R (R Z7403 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1322,(R (R (R Z5128 u27 27) u91 91) u100 100),Z1322,Z1322⟩,⟨Z2187,Z5732,Z2187,Z2187⟩,⟨(R u62 Z2965 62),Z6725,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4424 u27 27) u91 91),Z7516,(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5258 u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2306 45),Z6081,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,Z6848,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,Z7016,(R u1 Z37 1)⟩,⟨(R Z958 u27 27),Z4922,(R Z7826 u128 128),(R Z958 u27 27)⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨(R u49 Z2526 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3856,Z7241,(R u8 Z258 8)⟩,⟨Z1127,Z5037,Z1127,Z1127⟩,⟨(R u39 Z2031 39),(R (R Z5593 u27 27) u91 91),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2757 u56 56),Z6572,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z495,(R (R Z4207 u27 27) u91 91),(R (R Z7436 u16 16) u80 80),Z495⟩,⟨Z1355,Z5159,Z1355,Z1355⟩,⟨Z2212,Z5810,Z2212,Z2212⟩,⟨(R u124 Z3028 124),Z6757,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z615,(R (R (R Z4476 u27 27) u91 91) u100 100),(R Z7604 u128 128),Z615⟩,⟨(R u29 Z1556 29),Z5313,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z6134,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,Z6864,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R (R Z7075 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z992,Z4943,Z992,Z992⟩,⟨(R u109 Z1906 109),Z5463,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2574,Z6378,Z2574,Z2574⟩⟩,⟨⟨Z298,Z3885,(R (R Z7299 u16 16) u80 80),Z298⟩,⟨Z1186,Z5075,Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z5638,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2815 120),Z6612,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z511,(R (R Z4267 u27 27) u91 91),(R (R Z7456 u16 16) u80 80),Z511⟩,⟨Z1453,Z5209,Z1453,Z1453⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6784 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z715,Z4528,Z7712,Z715⟩,⟨(R (R Z1653 u80 80) u88 88),Z5334,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6182,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3463,Z6891,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7139,(R u65 Z117 65)⟩,⟨(R u24 Z1008 24),Z4968,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1956,Z5514,Z1956,Z1956⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4087,Z7363,(R u8 Z354 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5096,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2161 u46 46),(R (R Z5679 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6664,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z560,Z4345,(R (R Z7475 u16 16) u80 80),Z560⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2266 u60 60),Z6020,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u61 61),Z6813,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R Z773 u80 80),Z4595,Z7748,(R Z773 u80 80)⟩,⟨Z1733,(R Z5363 u100 100),Z1733,Z1733⟩,⟨(R (R Z2461 u16 16) u46 46),Z6244,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3545,(R (R Z6937 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z6986,(R u65 Z23 65)⟩,⟨Z922,Z4906,(R Z7786 u128 128),Z922⟩,⟨(R (R Z1814 u100 100) u103 103),Z5418,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3818,(R (R Z7195 u16 16) u80 80),(R Z191 u100 100)⟩,⟨(R u93 Z1077 93),(R Z5002 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1990 39),Z5552,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2682 49),Z6540,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z4155,(R (R Z7408 u16 16) u80 80),Z465⟩,⟨Z1330,(R (R Z5133 u27 27) u91 91),Z1330,Z1330⟩,⟨Z2193,Z5742,Z2193,Z2193⟩,⟨(R u124 Z2986 124),Z6735,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,Z4433,Z7534,Z593⟩,⟨(R u29 Z1508 29),Z5267,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z6852,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7024,(R u1 Z41 1)⟩,⟨Z968,Z4926,Z968,Z968⟩,⟨Z1832,(R (R Z5443 u27 27) u91 91),Z1832,Z1832⟩,⟨(R u49 Z2530 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3868,Z7259,Z267⟩,⟨Z1140,Z5058,Z1140,Z1140⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5601,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 Z2772 120),Z6580,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z499,(R Z4215 u100 100),(R (R (R Z7443 u16 16) u80 80) u128 128),Z499⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨Z2222,Z5886,Z2222,Z2222⟩,⟨(R Z3051 u91 91),(R Z6763 u128 128),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4487 u27 27) u91 91),Z7612,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5317 u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),Z6142,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3428,(R Z6868 u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z996 24),Z4951,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1930,Z5474,Z1930,Z1930⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4053,(R (R Z7305 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1193,Z5079,Z1193,Z1193⟩,⟨Z2133,(R (R Z5656 u27 27) u91 91),Z2133,Z2133⟩,⟨(R u120 Z2822 120),Z6624,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4276 u100 100),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z533 u27 27)⟩,⟨(R u124 Z1457 124),Z5213,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2242,Z5992,Z2242,Z2242⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6788 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4536,Z7735,(R Z721 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5342 u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2412 109),Z6196,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,Z6896,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,Z7146,(R u65 Z127 65)⟩,⟨Z1019,Z4973,Z1019,Z1019⟩,⟨Z1963,(R (R (R Z5522 u27 27) u91 91) u100 100),Z1963,Z1963⟩,⟨(R u113 Z2616 113),(R Z6448 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4104,Z7371,(R u8 Z360 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5105 u100 100),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2171,(R (R Z5693 u27 27) u91 91),Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z564 u91 91),Z4368,(R (R Z7481 u16 16) u80 80),(R Z564 u91 91)⟩,⟨(R u93 Z1491 93),(R Z5237 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2271 124),(R Z6026 u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3260 u128 128),Z6831,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4603,(R Z7758 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5368,Z1755,Z1755⟩,⟨(R Z2483 u80 80),Z6260,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3564,(R (R Z6941 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z6952,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4656,Z7772,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5381 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2490 49),Z6278,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z141,Z3794,(R Z7157 u128 128),Z141⟩,⟨Z1030,(R Z4981 u100 100),Z1030,Z1030⟩,⟨Z1969,(R (R Z5531 u27 27) u91 91),Z1969,Z1969⟩,⟨(R (R Z2650 u56 56) u60 60),Z6508,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4124,(R Z7382 u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1286 93),(R (R Z5115 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,(R Z5711 u100 100),Z2179,Z2179⟩,⟨(R u113 Z2939 113),Z6713,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,(R Z4384 u100 100),(R (R (R Z7488 u16 16) u80 80) u128 128),Z573⟩,⟨(R u93 Z1496 93),(R (R Z5247 u27 27) u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2280 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3274,Z6841,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7000 u128 128),(R u65 Z28 65)⟩,⟨Z930,(R Z4911 u100 100),(R Z7802 u128 128),Z930⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R Z6317 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z227 65)⟩,⟨(R u24 Z1098 24),Z5011,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u39 Z1998 39),Z5572,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2720 113),Z6552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z4187,(R (R Z7414 u16 16) u80 80),Z478⟩,⟨Z1345,Z5142,Z1345,Z1345⟩,⟨Z2203,(R Z5773 u100 100),Z2203,Z2203⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩,⟨⟨Z601,Z4452,(R Z7551 u128 128),Z601⟩,⟨(R u93 Z1529 93),Z5279,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,Z6857,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7061,(R u65 Z62 65)⟩,⟨(R Z984 u91 91),Z4936,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1837,(R (R Z5449 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z3877,(R Z7277 u128 128),Z291⟩,⟨Z1146,(R Z5063 u100 100),Z1146,Z1146⟩,⟨(R u8 Z2048 8),(R Z5610 u100 100),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z6594,Z2787,Z2787⟩⟩,⟨⟨Z504,Z4232,(R (R Z7448 u16 16) u80 80),Z504⟩,⟨Z1430,(R (R Z5196 u27 27) u91 91),Z1430,Z1430⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R u124 Z3087 124),Z6772,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4511 u27 27) u91 91),Z7689,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5326,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6156,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3452,Z6874,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z7128,(R u1 Z100 1)⟩,⟨(R u24 Z1001 24),(R Z4956 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1945 u46 46),Z5494,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z4068,Z7345,Z343⟩,⟨(R Z1198 u88 88),Z5088,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R (R (R Z5665 u27 27) u91 91) u100 100),Z2150,Z2150⟩,⟨(R u120 Z2869 120),Z6640,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z542,(R (R Z4324 u27 27) u91 91),(R (R (R Z7467 u16 16) u80 80) u128 128),Z542⟩,⟨(R u29 Z1471 29),Z5222,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2249,Z6002,Z2249,Z2249⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),Z6799,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4556 u100 100),Z7741,(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5352 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z6212,Z2435,Z2435⟩,⟨Z3496,Z6922,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z6962,(R u1 Z15 1)⟩,⟨Z900,Z4691,Z7776,Z900⟩,⟨(R u39 Z1782 39),Z5389,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2497 49),(R Z6292 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z161,Z3800,Z7180,Z161⟩,⟨(R Z1037 u88 88),(R (R Z4991 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R (R Z2654 u56 56) u60 60),Z6524,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R (R Z7400 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨Z2184,Z5719,Z2184,Z2184⟩,⟨(R u62 Z2953 62),Z6721,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z580,Z4399,Z7495,Z580⟩,⟨Z1500,(R (R Z5252 u27 27) u91 91),Z1500,Z1500⟩,⟨(R Z2290 u100 100),Z6064,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3318,Z6845,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R Z7008 u128 128),(R u65 Z34 65)⟩,⟨Z934,Z4916,Z7818,Z934⟩,⟨Z1825,Z5432,Z1825,Z1825⟩,⟨(R u49 Z2523 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3852,Z7238,Z247⟩,⟨(R u24 Z1111 24),(R Z5020 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z2002 39),(R (R (R Z5588 u27 27) u91 91) u100 100),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u62 Z2743 62),(R Z6565 u128 128),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z489,Z4196,(R (R (R Z7422 u16 16) u80 80) u128 128),Z489⟩,⟨Z1351,(R Z5150 u100 100),Z1351,Z1351⟩,⟨Z2209,Z5801,Z2209,Z2209⟩,⟨(R (R Z3021 u27 27) u60 60),Z6750,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4471 u27 27) u91 91),(R Z7587 u128 128),(R Z612 u80 80)⟩,⟨(R Z1552 u126 126),Z5298,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2324 109),Z6128,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,Z6861,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R Z7072 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z989,(R (R Z4940 u27 27) u91 91),Z989,Z989⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨(R u113 Z2556 113),Z6362,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,(R (R Z7296 u16 16) u80 80),(R Z295 u72 72)⟩,⟨(R u24 Z1155 24),Z5072,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2084 45),Z5624,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2806 39),Z6604,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z508,Z4256,(R (R Z7453 u16 16) u80 80),Z508⟩,⟨Z1450,Z5203,Z1450,Z1450⟩,⟨Z2235,(R (R Z5972 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z3094 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4519,Z7703,(R (R Z694 u16 16) u46 46)⟩,⟨(R u24 Z1621 24),(R Z5330 u100 100),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u45 Z2394 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R Z6882 u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7136 u128 128),(R u1 Z104 1)⟩,⟨Z1005,Z4965,Z1005,Z1005⟩,⟨(R Z1950 u46 46),Z5510,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4080,Z7354,(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1203 24),(R Z5092 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2157 u46 46),(R (R Z5673 u27 27) u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6656,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z551,(R Z4332 u100 100),(R (R Z7472 u16 16) u80 80),Z551⟩,⟨(R u93 Z1484 93),Z5226,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2257,Z6012,Z2257,Z2257⟩,⟨Z3216,Z6809,Z3216,Z3216⟩⟩,⟨⟨Z768,(R Z4568 u100 100),Z7745,Z768⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5357 u27 27) u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6234 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3505,(R (R Z6933 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z6970 u128 128),(R u65 Z20 65)⟩,⟨Z908,Z4708,Z7782,Z908⟩,⟨Z1811,Z5403,Z1811,Z1811⟩,⟨(R u113 Z2506 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3814,(R (R Z7192 u16 16) u80 80),(R Z188 u72 72)⟩,⟨(R u29 Z1044 29),(R (R Z4996 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1984 39),(R Z5544 u100 100),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2667 120),Z6534,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R (R Z7404 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1323,(R (R Z5129 u27 27) u91 91),Z1323,Z1323⟩,⟨Z2188,Z5733,Z2188,Z2188⟩,⟨(R Z2970 u60 60),(R Z6730 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4427,(R Z7530 u128 128),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),Z5259,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6088,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3326,Z6849,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7017,(R u1 Z38 1)⟩,⟨Z959,Z4923,Z7834,Z959⟩,⟨Z1829,Z5437,Z1829,Z1829⟩,⟨(R u49 Z2527 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3857,Z7242,(R u8 Z261 8)⟩,⟨Z1128,Z5041,Z1128,Z1128⟩,⟨(R u39 Z2032 39),(R (R Z5597 u27 27) u91 91),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2763 120),Z6574,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z496,(R (R Z4208 u27 27) u91 91),(R (R Z7437 u16 16) u80 80),Z496⟩,⟨Z1356,Z5164,Z1356,Z1356⟩,⟨Z2217,Z5842,Z2217,Z2217⟩,⟨(R u124 Z3030 124),Z6758,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4477 u27 27) u91 91),Z7605,(R Z616 u80 80)⟩,⟨(R u29 Z1557 29),Z5314,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z6136,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,Z6865,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R (R Z7076 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z993,Z4945,Z993,Z993⟩,⟨(R Z1920 u103 103),(R Z5464 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2575,Z6394,Z2575,Z2575⟩⟩,⟨⟨(R Z299 u72 72),Z3886,(R (R Z7300 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1187,(R (R Z5076 u27 27) u91 91),Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z5642,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2817 120),Z6614,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z512,(R (R Z4268 u27 27) u91 91),(R (R Z7457 u16 16) u80 80),Z512⟩,⟨(R u124 Z1454 124),(R (R Z5210 u27 27) u91 91),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2239,Z5986,Z2239,Z2239⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6785 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4531,Z7716,(R Z718 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5335,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2398 45),Z6184,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3464,Z6892,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,Z7143,(R u65 Z118 65)⟩,⟨Z1009,(R Z4969 u100 100),Z1009,Z1009⟩,⟨Z1957,Z5515,Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6442,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4088,Z7364,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5101,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2164,(R (R Z5687 u27 27) u91 91),Z2164,Z2164⟩,⟨Z2893,Z6668,Z2893,Z2893⟩⟩,⟨⟨(R Z561 u91 91),Z4347,(R (R Z7476 u16 16) u80 80),(R Z561 u91 91)⟩,⟨(R u93 Z1488 93),Z5234,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2267 u60 60),Z6022,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3237 u61 61),(R Z6817 u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z774 u80 80),Z4596,Z7749,(R Z774 u80 80)⟩,⟨Z1735,Z5364,Z1735,Z1735⟩,⟨Z2466,Z6252,Z2466,Z2466⟩,⟨Z3547,(R (R Z6938 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z6992,(R u65 Z24 65)⟩,⟨Z923,Z4907,(R Z7795 u128 128),Z923⟩,⟨(R Z1815 u100 100),(R (R Z5419 u27 27) u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2511 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3823,(R (R Z7196 u16 16) u80 80),(R (R Z192 u72 72) u100 100)⟩,⟨(R u93 Z1082 93),Z5003,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1993 39),Z5553,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2687 49),Z6542,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z466,Z4156,(R (R Z7409 u16 16) u80 80),Z466⟩,⟨Z1335,(R (R Z5137 u27 27) u91 91),Z1335,Z1335⟩,⟨Z2195,(R Z5754 u100 100),Z2195,Z2195⟩,⟨(R u124 Z2987 124),Z6738,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z594,Z4435,(R Z7538 u128 128),Z594⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5268 u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2316 109),Z6104,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,Z6853,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7026 u128 128),(R u1 Z42 1)⟩,⟨Z969,(R Z4927 u100 100),Z969,Z969⟩,⟨Z1833,(R (R (R Z5444 u27 27) u91 91) u100 100),Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z281,Z3873,(R Z7264 u128 128),Z281⟩,⟨(R Z1142 u88 88),Z5059,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5602,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2773 120),Z6584,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z500,(R Z4216 u100 100),(R (R Z7444 u16 16) u80 80),Z500⟩,⟨Z1413,Z5182,Z1413,Z1413⟩,⟨Z2223,(R (R Z5894 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3080 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4491 u27 27) u91 91),Z7613,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z5318,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6146,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3430,Z6869,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7082,(R u1 Z90 1)⟩,⟨Z997,Z4952,Z997,Z997⟩,⟨Z1936,Z5475,Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4055,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1194,Z5081,Z1194,Z1194⟩,⟨Z2136,(R (R Z5657 u27 27) u91 91),Z2136,Z2136⟩,⟨Z2828,(R Z6628 u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z535 u27 27),Z4312,(R (R Z7461 u16 16) u80 80),(R Z535 u27 27)⟩,⟨(R u124 Z1458 124),Z5215,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6790 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z722,Z4549,Z7736,Z722⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5343,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2420 109),Z6200,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,(R (R Z6902 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7151 u128 128),(R u65 Z128 65)⟩,⟨Z1023,Z4974,Z1023,Z1023⟩,⟨Z1965,(R (R Z5523 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u113 Z2617 113),Z6496,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4117,Z7372,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5106,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2175,(R (R Z5697 u27 27) u91 91),Z2175,Z2175⟩,⟨(R u113 Z2927 113),Z6692,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4369,(R (R Z7484 u16 16) u80 80),Z565⟩,⟨(R u93 Z1492 93),Z5238,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2272,(R Z6028 u128 128),Z2272,Z2272⟩,⟨(R Z3261 u128 128),Z6832,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4619,(R Z7762 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5372,Z1756,Z1756⟩,⟨(R (R Z2484 u80 80) u128 128),Z6264,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3566,(R (R Z6944 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z6953,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4671,Z7773,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5383,Z1763,Z1763⟩,⟨(R u49 Z2493 49),Z6280,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3795,Z7158,(R u8 Z158 8)⟩,⟨Z1031,Z4985,Z1031,Z1031⟩,⟨Z1971,(R Z5532 u100 100),Z1971,Z1971⟩,⟨(R Z2651 u56 56),Z6512,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4131,Z7383,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z5712 u100 100),Z2180,Z2180⟩,⟨Z2942,(R (R Z6716 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z574,Z4385,Z7490,Z574⟩,⟨(R u93 Z1497 93),(R (R (R Z5248 u27 27) u91 91) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2281,(R (R Z6044 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u62 Z3280 62),Z6842,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7002,(R u65 Z29 65)⟩,⟨Z931,Z4912,Z7803,Z931⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨(R u113 Z2518 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7205,(R u65 Z232 65)⟩,⟨Z1105,(R Z5012 u100 100),Z1105,Z1105⟩,⟨(R u39 Z1999 39),Z5576,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2731,Z6556,Z2731,Z2731⟩⟩,⟨⟨Z483,Z4188,(R (R Z7416 u16 16) u80 80),Z483⟩,⟨Z1347,Z5143,Z1347,Z1347⟩,⟨Z2204,(R Z5774 u100 100),Z2204,Z2204⟩,⟨Z3011,Z6744,Z3011,Z3011⟩⟩,⟨⟨Z605,Z4467,Z7552,Z605⟩,⟨(R u93 Z1531 93),Z5280,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z6858,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7066,(R u65 Z63 65)⟩,⟨Z985,Z4937,Z985,Z985⟩,⟨Z1838,(R (R Z5453 u27 27) u91 91),Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3878,Z7278,Z292⟩,⟨(R Z1147 u88 88),Z5064,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2070 120),(R Z5616 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2801 39),Z6596,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z505,Z4235,(R (R Z7450 u16 16) u80 80),Z505⟩,⟨(R (R Z1436 u27 27) u60 60),Z5197,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨Z2231,Z5964,Z2231,Z2231⟩,⟨(R u124 Z3088 124),Z6773,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z671,(R (R Z4512 u27 27) u91 91),Z7691,Z671⟩,⟨(R u93 Z1595 93),Z5327,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),Z6164,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3454,Z6875,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7129,(R u1 Z101 1)⟩,⟨(R u24 Z1002 24),Z4957,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1946 u46 46),Z5498,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u49 Z2590 49),Z6424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4075 u27 27) u91 91),Z7346,(R Z347 u72 72)⟩,⟨(R Z1199 u88 88),Z5089,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R (R (R Z5666 u27 27) u91 91) u100 100),Z2151,Z2151⟩,⟨(R u120 Z2872 120),Z6644,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z543,Z4325,(R (R Z7468 u16 16) u80 80),Z543⟩,⟨(R u29 Z1473 29),(R (R Z5223 u27 27) u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2251,Z6004,Z2251,Z2251⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),Z6801,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4563 u100 100),Z7742,(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5353 u27 27) u91 91) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2440,Z6220,Z2440,Z2440⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z6964,(R u1 Z16 1)⟩,⟨Z905,Z4692,Z7777,Z905⟩,⟨(R u39 Z1783 39),Z5397,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2500 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z165,Z3810,Z7182,Z165⟩,⟨(R Z1038 u88 88),(R (R (R Z4992 u27 27) u91 91) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6526,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4143 u27 27) u91 91),(R (R Z7401 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1317,Z5126,Z1317,Z1317⟩,⟨Z2185,Z5720,Z2185,Z2185⟩,⟨(R u62 Z2963 62),Z6722,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z581,Z4419,Z7496,Z581⟩,⟨(R u29 Z1501 29),(R (R Z5253 u27 27) u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,Z6846,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7009,Z35⟩,⟨Z936,Z4920,Z7821,Z936⟩,⟨Z1826,(R Z5433 u100 100),Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3854,Z7239,(R u8 Z249 8)⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨(R u39 Z2003 39),(R (R Z5589 u27 27) u91 91),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u62 Z2751 62),(R Z6568 u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z491,Z4199,(R (R Z7434 u16 16) u80 80),Z491⟩,⟨Z1353,(R Z5156 u100 100),Z1353,Z1353⟩,⟨Z2210,Z5802,Z2210,Z2210⟩,⟨(R (R Z3023 u27 27) u60 60),Z6755,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4472 u27 27) u91 91),Z7598,(R Z613 u80 80)⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6130,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R Z6862 u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R (R Z7073 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u24 Z990 24),Z4941,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5458,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2557 113),Z6366,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3882,(R (R Z7297 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R u24 Z1158 24),Z5073,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z5632,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2807 39),Z6606,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z509,Z4260,(R (R Z7454 u16 16) u80 80),Z509⟩,⟨Z1451,Z5207,Z1451,Z1451⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨(R u124 Z3098 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4520,Z7706,(R (R Z695 u16 16) u46 46)⟩,⟨(R u24 Z1624 24),Z5331,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u45 Z2395 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R (R Z6886 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z7137,(R u65 Z115 65)⟩,⟨(R u24 Z1006 24),Z4966,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1951,(R Z5511 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4083 u100 100),Z7356,(R (R Z351 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5093,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2158 u46 46),(R (R Z5674 u27 27) u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6658,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z556,Z4335,(R (R (R Z7473 u16 16) u80 80) u128 128),Z556⟩,⟨(R u93 Z1485 93),Z5228,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2260,Z6014,Z2260,Z2260⟩,⟨(R Z3232 u61 61),Z6811,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4587 u100 100),Z7746,(R Z771 u80 80)⟩,⟨Z1712,(R (R Z5358 u27 27) u91 91),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z6236 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3506,(R (R Z6935 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z6983,(R u65 Z21 65)⟩,⟨Z920,Z4904,Z7784,Z920⟩,⟨(R (R Z1812 u100 100) u103 103),Z5407,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3816,(R (R Z7193 u16 16) u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1070 93),(R (R Z4997 u27 27) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1987 39),(R Z5545 u100 100),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2669 124),Z6536,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z455,(R Z4151 u100 100),(R (R Z7405 u16 16) u80 80),Z455⟩,⟨Z1327,(R (R Z5131 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4428,Z7532,(R Z590 u16 16)⟩,⟨(R u29 Z1506 29),Z5261,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z6850,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7021 u128 128),(R u1 Z39 1)⟩,⟨(R Z960 u27 27),Z4924,(R Z7847 u128 128),(R Z960 u27 27)⟩,⟨Z1830,Z5438,Z1830,Z1830⟩,⟨(R u49 Z2528 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3861,Z7257,(R u8 Z262 8)⟩,⟨Z1138,Z5046,Z1138,Z1138⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z5598 u100 100),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2764 120),Z6576,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z497,Z4211,(R (R Z7438 u16 16) u80 80),Z497⟩,⟨Z1357,Z5173,Z1357,Z1357⟩,⟨Z2219,Z5846,Z2219,Z2219⟩,⟨(R u124 Z3031 124),Z6759,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4479 u27 27) u91 91),Z7607,(R Z617 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5315 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3424,Z6866,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R (R Z7078 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u24 Z994 24),Z4946,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1924,(R Z5466 u100 100),Z1924,Z1924⟩,⟨(R u49 Z2576 49),(R Z6398 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3887,(R (R Z7301 u16 16) u80 80),Z300⟩,⟨Z1190,Z5077,Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R (R (R Z5653 u27 27) u91 91) u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2818 120),Z6616,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z513,Z4269,(R (R Z7458 u16 16) u80 80),Z513⟩,⟨(R u124 Z1455 124),Z5211,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2240,Z5988,Z2240,Z2240⟩,⟨(R u124 Z3102 124),(R (R Z6786 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4532,Z7733,(R Z719 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5339,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2409 109),Z6192,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,Z6894,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7144 u128 128),(R u65 Z125 65)⟩,⟨Z1017,Z4970,Z1017,Z1017⟩,⟨Z1961,Z5520,Z1961,Z1961⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4095,(R Z7369 u128 128),(R u8 Z357 8)⟩,⟨(R u24 Z1212 24),(R (R Z5103 u27 27) u91 91),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2166,(R (R Z5688 u27 27) u91 91),Z2166,Z2166⟩,⟨(R u49 Z2895 49),(R Z6672 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u91 91),Z4351,(R (R Z7477 u16 16) u80 80),(R Z562 u91 91)⟩,⟨(R u93 Z1489 93),(R (R Z5235 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2268 u60 60),Z6024,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3258 u128 128),Z6829,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z776,Z4599,(R Z7753 u128 128),Z776⟩,⟨Z1736,Z5366,Z1736,Z1736⟩,⟨Z2472,Z6256,Z2472,Z2472⟩,⟨Z3555,(R (R Z6939 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z6994,(R u65 Z25 65)⟩,⟨Z924,Z4908,Z7797,Z924⟩,⟨(R Z1817 u103 103),Z5420,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3830,(R (R Z7197 u16 16) u80 80),(R (R Z193 u72 72) u100 100)⟩,⟨(R u93 Z1083 93),Z5005,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1994 39),Z5558,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2708 113),Z6544,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4163,(R (R (R Z7410 u16 16) u80 80) u128 128),Z471⟩,⟨Z1341,(R Z5138 u100 100),Z1341,Z1341⟩,⟨Z2197,(R Z5755 u100 100),Z2197,Z2197⟩,⟨(R u124 Z2988 124),Z6739,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z595,Z4443,Z7546,Z595⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5270 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2317 109),Z6106,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z6854,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7030 u128 128),(R u1 Z43 1)⟩,⟨Z972,Z4928,Z972,Z972⟩,⟨Z1834,(R (R Z5445 u27 27) u91 91),Z1834,Z1834⟩,⟨(R u49 Z2532 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3874,Z7266,Z282⟩,⟨(R Z1143 u88 88),Z5060,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z5603,Z2041,Z2041⟩,⟨(R u120 Z2776 120),Z6586,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z501,Z4219,(R (R Z7445 u16 16) u80 80),Z501⟩,⟨Z1424,Z5186,Z1424,Z1424⟩,⟨Z2224,Z5942,Z2224,Z2224⟩,⟨(R u124 Z3081 124),Z6769,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4492 u27 27) u91 91),Z7618,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z5320,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z6148,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3433,Z6870,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z7086,(R u1 Z91 1)⟩,⟨Z998,Z4953,Z998,Z998⟩,⟨Z1937,Z5480,Z1937,Z1937⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4060,Z7314,(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z1195 u88 88),Z5082,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,(R (R Z5658 u27 27) u91 91),Z2144,Z2144⟩,⟨Z2831,Z6630,Z2831,Z2831⟩⟩,⟨⟨(R Z536 u27 27),Z4316,(R (R Z7462 u16 16) u80 80),(R Z536 u27 27)⟩,⟨(R u124 Z1459 124),Z5216,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2244,Z5996,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,Z4551,Z7738,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5345,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6204,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,Z6908,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7152,(R u65 Z129 65)⟩,⟨Z1024,Z4978,Z1024,Z1024⟩,⟨Z1966,(R (R Z5525 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2628,Z6498,Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4119,(R Z7376 u128 128),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5108,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2176,(R (R Z5701 u27 27) u91 91),Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z6696,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,(R (R Z4373 u27 27) u91 91),(R (R (R Z7485 u16 16) u80 80) u128 128),Z567⟩,⟨(R u93 Z1493 93),Z5240,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2274 124),Z6032,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3263,Z6833,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4620,Z7769,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u100 100),(R Z5373 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6268,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3581,(R (R (R Z6945 u16 16) u80 80) u128 128),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z6954,(R u1 Z9 1)⟩,⟨Z883,Z4672,Z7774,Z883⟩,⟨Z1765,Z5384,Z1765,Z1765⟩,⟨(R u49 Z2495 49),Z6284,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3797,(R Z7162 u128 128),(R u8 Z159 8)⟩,⟨Z1035,Z4986,Z1035,Z1035⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨(R Z2652 u60 60),Z6518,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z406,Z4132,Z7386,Z406⟩,⟨(R u93 Z1299 93),(R Z5117 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,(R Z5716 u100 100),Z2182,Z2182⟩,⟨Z2946,Z6718,Z2946,Z2946⟩⟩,⟨⟨Z575,Z4387,Z7492,Z575⟩,⟨(R u93 Z1498 93),(R (R Z5249 u27 27) u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2284 124),Z6052,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6843,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,Z7003,(R u65 Z30 65)⟩,⟨Z932,Z4914,(R Z7807 u128 128),Z932⟩,⟨Z1823,Z5430,Z1823,Z1823⟩,⟨(R u113 Z2521 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7208,(R u65 Z233 65)⟩,⟨(R u24 Z1107 24),(R Z5014 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z2000 39),Z5580,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨Z486,Z4192,(R (R Z7417 u16 16) u80 80),Z486⟩,⟨Z1348,Z5147,Z1348,Z1348⟩,⟨Z2205,(R Z5778 u100 100),Z2205,Z2205⟩,⟨Z3016,(R Z6747 u128 128),Z3016,Z3016⟩⟩,⟨⟨Z606,(R (R Z4469 u27 27) u91 91),(R Z7556 u128 128),Z606⟩,⟨(R u93 Z1532 93),Z5284,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6120,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z6859,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R (R Z7068 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z986 u91 91),Z4938,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1840,(R Z5454 u100 100),Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z6350,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z3879,(R Z7291 u128 128),Z293⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5618,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u39 Z2803 39),(R Z6597 u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z506,Z4251,(R (R Z7451 u16 16) u80 80),Z506⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5198 u100 100),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2232,Z5966,Z2232,Z2232⟩,⟨(R u124 Z3092 124),Z6774,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4515 u100 100),Z7697,(R Z692 u16 16)⟩,⟨(R Z1604 u91 91),(R (R Z5328 u27 27) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u45 Z2386 45),(R Z6168 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,(R Z6877 u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7130,(R u1 Z102 1)⟩,⟨Z1003,Z4959,Z1003,Z1003⟩,⟨(R Z1948 u46 46),Z5502,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4076 u27 27) u91 91),Z7351,(R (R Z348 u72 72) u103 103)⟩,⟨Z1200,(R (R Z5090 u27 27) u91 91),Z1200,Z1200⟩,⟨Z2152,(R (R (R Z5667 u27 27) u91 91) u100 100),Z2152,Z2152⟩,⟨(R u120 Z2878 120),Z6648,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z545,Z4327,(R (R Z7469 u16 16) u80 80),Z545⟩,⟨(R u29 Z1475 29),Z5224,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6805 u128 128),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z750,(R Z4564 u100 100),Z7743,Z750⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5354 u27 27) u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2452,Z6224,Z2452,Z2452⟩,⟨Z3500,(R Z6931 u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z6965,(R u1 Z18 1)⟩,⟨Z906,Z4706,Z7779,Z906⟩,⟨(R u39 Z1784 39),Z5398,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2502 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z175,Z3811,(R (R Z7188 u16 16) u80 80),Z175⟩,⟨(R Z1040 u88 88),(R (R Z4993 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1976,Z5541,Z1976,Z1976⟩,⟨(R u124 Z2663 124),Z6528,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4144 u27 27) u91 91),(R (R Z7402 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1321,(R (R Z5127 u27 27) u91 91),Z1321,Z1321⟩,⟨Z2186,Z5724,Z2186,Z2186⟩,⟨(R u62 Z2964 62),Z6724,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z585,(R (R Z4421 u27 27) u91 91),(R Z7500 u128 128),Z585⟩,⟨(R u29 Z1503 29),(R (R Z5257 u27 27) u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z6080,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3324,(R Z6847 u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7015 u128 128),(R u1 Z36 1)⟩,⟨(R Z957 u27 27),Z4921,(R Z7822 u128 128),(R Z957 u27 27)⟩,⟨Z1827,Z5434,Z1827,Z1827⟩,⟨(R u49 Z2525 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3855,Z7240,Z256⟩,⟨Z1120,Z5028,Z1120,Z1120⟩,⟨Z2030,(R (R Z5592 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u62 Z2754 62),Z6570,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z492,Z4203,(R (R Z7435 u16 16) u80 80),Z492⟩,⟨Z1354,Z5158,Z1354,Z1354⟩,⟨Z2211,Z5806,Z2211,Z2211⟩,⟨(R u124 Z3026 124),Z6756,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4475 u27 27) u91 91) u100 100),Z7599,(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),Z5306,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z6132,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z6863,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R (R Z7074 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z991,(R Z4942 u100 100),Z991,Z991⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),Z6374,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3884,(R (R Z7298 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1167,Z5074,Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z5633,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2809 u56 56),Z6608,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z510,(R (R Z4266 u27 27) u91 91),(R (R Z7455 u16 16) u80 80),Z510⟩,⟨(R u124 Z1452 124),Z5208,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6783 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z714,Z4527,(R Z7711 u128 128),Z714⟩,⟨(R Z1629 u16 16),Z5333,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6176 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3462,Z6887,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7138,(R u65 Z116 65)⟩,⟨(R u24 Z1007 24),(R (R Z4967 u27 27) u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1954,Z5512,Z1954,Z1954⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4084 u100 100),Z7362,(R Z352 u103 103)⟩,⟨(R u24 Z1206 24),Z5095,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2159 u46 46),(R (R Z5675 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6660,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4343,(R (R Z7474 u16 16) u80 80),(R Z559 u91 91)⟩,⟨(R u93 Z1486 93),Z5229,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2265 u60 60),Z6016,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3234 u61 61),Z6812,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4588 u100 100),(R Z7747 u128 128),(R Z772 u80 80)⟩,⟨Z1723,(R (R Z5362 u27 27) u91 91),Z1723,Z1723⟩,⟨(R (R Z2459 u16 16) u46 46),Z6238,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3531,(R (R Z6936 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z6984,(R u65 Z22 65)⟩,⟨Z921,Z4905,Z7785,Z921⟩,⟨(R (R Z1813 u100 100) u103 103),Z5411,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3817,(R (R Z7194 u16 16) u80 80),(R (R Z190 u72 72) u100 100)⟩,⟨(R u93 Z1076 93),(R (R Z5001 u27 27) u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1989 39),(R Z5550 u100 100),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6538,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z459,(R Z4152 u100 100),(R (R Z7406 u16 16) u80 80),Z459⟩,⟨Z1328,(R (R Z5132 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2191,Z5738,Z2191,Z2191⟩,⟨(R u124 Z2976 124),Z6734,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4431 u100 100),Z7533,(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5262,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2314 109),Z6096,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,Z6851,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,Z7022,(R u1 Z40 1)⟩,⟨(R Z962 u27 27),(R (R Z4925 u27 27) u91 91),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1831,Z5442,Z1831,Z1831⟩,⟨(R u49 Z2529 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3866,Z7258,(R u8 Z263 8)⟩,⟨Z1139,Z5057,Z1139,Z1139⟩,⟨(R u39 Z2035 39),Z5599,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2770,Z6578,Z2770,Z2770⟩⟩,⟨⟨Z498,Z4212,(R (R Z7442 u16 16) u80 80),Z498⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨Z2220,Z5856,Z2220,Z2220⟩,⟨(R u124 Z3033 124),Z6761,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z618,(R (R Z4480 u27 27) u91 91),(R Z7611 u128 128),Z618⟩,⟨(R u29 Z1568 29),Z5316,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),Z6140,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,Z6867,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3730,(R (R Z7080 u16 16) u80 80),Z88⟩,⟨(R u24 Z995 24),Z4947,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1925,(R Z5472 u100 100),Z1925,Z1925⟩,⟨(R u49 Z2577 49),Z6406,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4051,(R (R Z7304 u16 16) u80 80),(R u8 Z305 8)⟩,⟨Z1192,(R Z5078 u100 100),Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R (R Z5654 u27 27) u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2820 120),Z6620,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z519,Z4272,(R (R Z7459 u16 16) u80 80),Z519⟩,⟨Z1456,(R Z5212 u100 100),Z1456,Z1456⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6787 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4535,Z7734,(R Z720 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5340 u27 27) u91 91),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2411 109),Z6194,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,Z6895,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7145,(R u65 Z126 65)⟩,⟨Z1018,Z4972,Z1018,Z1018⟩,⟨Z1962,(R (R Z5521 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u113 Z2615 113),(R Z6446 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4099,Z7370,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5104,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2170,(R (R Z5692 u27 27) u91 91),Z2170,Z2170⟩,⟨(R u49 Z2907 49),Z6676,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z563 u91 91),Z4365,(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z563 u91 91)⟩,⟨(R u93 Z1490 93),Z5236,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,(R Z6025 u128 128),Z2269,Z2269⟩,⟨(R Z3259 u128 128),Z6830,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5367,Z1737,Z1737⟩,⟨(R Z2482 u128 128),Z6258,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3559,(R (R Z6940 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z6995,(R u65 Z26 65)⟩,⟨Z926,(R (R Z4909 u27 27) u91 91),Z7798,Z926⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨(R u113 Z2513 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R (R Z7199 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1091,Z5006,Z1091,Z1091⟩,⟨(R u39 Z1995 39),Z5566,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2713 113),Z6546,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z4164,(R (R Z7412 u16 16) u80 80),Z472⟩,⟨Z1342,Z5139,Z1342,Z1342⟩,⟨Z2198,(R Z5760 u100 100),Z2198,Z2198⟩,⟨Z2992,Z6740,Z2992,Z2992⟩⟩,⟨⟨Z599,Z4447,Z7547,Z599⟩,⟨(R u93 Z1527 93),(R Z5271 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6108,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R Z6855 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R (R Z7053 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z981,Z4930,Z981,Z981⟩,⟨Z1835,(R (R Z5447 u27 27) u91 91),Z1835,Z1835⟩,⟨(R u113 Z2549 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3875,Z7267,Z283⟩,⟨(R Z1144 u88 88),(R (R Z5061 u27 27) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u8 Z2043 8),Z5607,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2779,Z6588,Z2779,Z2779⟩⟩,⟨⟨Z502,Z4227,(R (R Z7446 u16 16) u80 80),Z502⟩,⟨Z1425,Z5193,Z1425,Z1425⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨(R u124 Z3082 124),Z6770,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4495 u27 27) u91 91),(R Z7622 u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z5321,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z6152,Z2382,Z2382⟩,⟨Z3434,Z6872,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z7099,(R u1 Z92 1)⟩,⟨Z999,(R (R Z4954 u27 27) u91 91),Z999,Z999⟩,⟨Z1940,Z5489,Z1940,Z1940⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4064,Z7326,(R u39 Z320 39)⟩,⟨(R Z1196 u88 88),Z5083,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,(R (R Z5662 u27 27) u91 91),Z2145,Z2145⟩,⟨(R Z2839 u103 103),Z6632,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z537 u27 27),Z4319,(R (R Z7464 u16 16) u80 80),(R Z537 u27 27)⟩,⟨(R Z1460 u91 91),Z5217,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨Z2246,Z5998,Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),Z4552,Z7739,(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5347,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6208,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3493,(R Z6916 u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7153,(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4979 u27 27) u91 91),Z1025,Z1025⟩,⟨Z1967,(R (R Z5526 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2644,Z6500,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z366 8),Z4120,Z7377,(R u8 Z366 8)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2177,(R Z5708 u100 100),Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R Z6700 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4379,(R (R Z7486 u16 16) u80 80),Z568⟩,⟨(R u93 Z1494 93),Z5241,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2275,Z6036,Z2275,Z2275⟩,⟨(R u62 Z3267 62),Z6839,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4651,Z7770,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5375 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6272,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3582,Z6946,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38914 ok38914)
