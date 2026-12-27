import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293529) (lf 1044936278686892054) (lf 90117)) (node (lf 1433647) (lf 98959536488464) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 9371954890327439704108) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 891802896575283236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79791760605864921497911300) (lf 109955995164688) (lf 936856486981271620) (lf 79791760605864921497911300)) (node (lf 9002857884217955877012) (lf 16912449552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 9371864822732938641460) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 864785697394393132) (lf 135256305746036) (lf 1220629)) (node (lf 2056347) (lf 7896107270340352737310) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 139651399532616) (lf 843843) (lf 843843)) (node (lf 2056435) (lf 12349145096) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 13690830888) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139051561) (lf 1130511267736879112) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440927) (lf 7674737324360576057356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 129752439291926) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 1116987273641295888) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 7379562416274619760686) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 1130534359494672422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957195) (lf 138546787147792) (lf 1108013064030961768) (lf 1140957195)) (node (lf 135802505339063) (lf 1008893184392364062) (lf 135802505339063) (lf 135802505339063)) (node (lf 794697) (lf 9298023804341949300790) (lf 794697) (lf 794697)) (node (lf 69826975260759) (lf 16375832692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429642899) (lf 1144021519279570988) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 8265105202209998159902) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 8855401037858544992332) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902398014) (lf 8707908112678497615880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1135030259721961512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1130512367516958732) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457325) (lf 8560027918612425900046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 8707745998485074772004) (lf 11074117765)) (node (lf 7717969971) (lf 1116991671687872528) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192721) (lf 9150503890549486485550) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194349) (lf 135252279255158) (lf 16175194349) (lf 16175194349))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 114362363281476) (lf 918828891447050372)) (node (lf 12416639157) (lf 95668115193886) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 9150593966940080570422) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 828740405888663560) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220745) (lf 13087703092) (lf 1220745) (lf 1220745)) (node (lf 12953575599) (lf 918828887084204072) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 138553498501216) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 828743704692031500) (lf 3416479) (lf 3416479))) (node (node (lf 1333088032240467976) (lf 17047249022) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 936833944174329870) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 9076842997451894620174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 12349390886) (lf 9597689991)) (node (lf 101716973740197) (lf 13422362640) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 9372026949020989390894) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1130517868967493702) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 105564055535656) (lf 134153707094086) (lf 783713206178758790)) (node (lf 417835) (lf 7527091324072197799966) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 8855401031261475225664) (lf 6376054815) (lf 6376054815)) (node (lf 8121131113) (lf 828752500516749320) (lf 8121131113) (lf 8121131113))) (node (node (lf 1288081174635470870) (lf 918839888039215168) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 21475369020) (lf 864791188308672552) (lf 21475369020) (lf 21475369020)) (node (lf 7986798663) (lf 9298240000213807661152) (lf 7986798663) (lf 7986798663)) (node (lf 3293455) (lf 828753600296828940) (lf 3293455) (lf 3293455))) (node (node (lf 59926403964941) (lf 1144050655733727352) (lf 59926403964941) (lf 59926403964941)) (node (lf 936859236700815496) (lf 8855355984270085161004) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873069) (lf 1130534358286712852) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260743) (lf 108861583835156) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 8707745990788493377558) (lf 1138821)) (node (lf 11142112669538808283150) (lf 327696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12248998395249496195084) (lf 9298276000423524368428) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 1071946881670430756) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 548880) (lf 13154844740) (lf 109960357789828)) (node (lf 65424633258007) (lf 1135039055815114768) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 136351522422836) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 16846225512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 434197) (lf 918841537910636588) (lf 434197) (lf 434197)) (node (lf 4362575917) (lf 112160789856286) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 9298122893429356281928) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756220) (lf 8707745983091911983112) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 29140078370853) (lf 963882476215304227) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 1144026463994478632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 1044920334828765192) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 9076734909961325903884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 828753601907441700) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 900815587817930768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9371810776238875213870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374702) (lf 107764488822852) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5167521805) (lf 107212987236382) (lf 15973417070) (lf 5167521805)) (node (lf 100617327796375) (lf 6420241643651337650206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956272712) (lf 112162400469046) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 113039213253971786519593046) (lf 5534653800828964536328) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 12282159239) (lf 11677491246) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 9371909846634584522782) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 9150593979034708475980) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678910) (lf 127552476479496) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 6715398563727063498796) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 1130533258238197772) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 936849887092932622) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3162487) (lf 8707908128071660404772) (lf 13221798021)) (node (lf 16308936883) (lf 900819985864507408) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078722576) (lf 136351119769646) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 1130512371275055172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17043571204103) (lf 1116982328389730334) (lf 9003074065242245660740) (lf 17043571204103)) (node (lf 16711622839) (lf 9297942726354516951070) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 7896107289032050409536) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 7231790284410349322248) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101165137297544) (lf 1008913530995081268) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292319) (lf 1135001672419213352) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 139654083887216) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 1117010368419266646) (lf 1400875) (lf 1400875)) (node (lf 7047028745) (lf 7527136367765052981292) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478797) (lf 1130534357884059662) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473729) (lf 135249460641806) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 108862791794726) (lf 10134610055)) (node (lf 134702322573461) (lf 1135017065582231568) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852417045) (lf 7527136372163099492404) (lf 7852417045) (lf 7852417045)) (node (lf 9224480056519836713138) (lf 1071965573368102982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 1335336) (lf 9076843033735778336848) (lf 44531361882121)) (node (lf 1548459) (lf 8855256897381701435422) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 9298239982621621616704) (lf 15101321375) (lf 15101321375)) (node (lf 136905775456441) (lf 9002749773083725561864) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095695) (lf 13087801408) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 1008906378532012072) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 9372081019704308629600) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 891813890684928012) (lf 3490065) (lf 3490065))) (node (node (lf 11068532865973856059404) (lf 774706000279355408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 117659287601196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091621) (lf 738675561106538518) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293515) (lf 129752305074196) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 108861718052886) (lf 1138823)) (node (lf 11142328850567594819598) (lf 139646432772112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724082829) (lf 98967723868206) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 101166211096614) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5033287691) (lf 123158389325840) (lf 1107994372333289542) (lf 5033287691)) (node (lf 11437512780695877238806) (lf 1144052852273938448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951382) (lf 8855446060660679245876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117027414004498612) (lf 15838699628) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 9298077834343338311710) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 9372062992111659581512) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 8560181037701221892104) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413499013) (lf 1080976071694614604) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 16643981352) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751456828358694338600) (lf 1130537656016338952) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260711) (lf 129751768203276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 9076545771971115532324) (lf 4630618117)) (node (lf 16174817453) (lf 1116988373152940048) (lf 16174817453) (lf 16174817453)) (node (lf 53331750395977) (lf 8855337970971087274030) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 114361558589520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167751181) (lf 819744752982736926) (lf 7674737355146901635140) (lf 5167751181)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558312547588390986) (lf 123157516910646) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 136905775538359) (lf 7231754255613330292744) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782210711) (lf 1080971124630487086) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 9371954882630858309662) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 9372081008709192351820) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 130851011411976) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981531652258) (lf 16644333688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028807) (lf 8855220876281263800364) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 1130537656284774412) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 12349194254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 129753378816036) (lf 2617319431)) (node (lf 1482805) (lf 1135007169977434128) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 9150548926545760272430) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 1071964473856475204) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961448981879698046982) (lf 1144003926154002462) (lf 8560226107782356140102) (lf 9961448981879698046982)) (node (lf 16711688377) (lf 98966650126366) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 9150503900445091135552) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968232630) (lf 81372987424776) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 156134677839884) (lf 1144013272338382900) (lf 156134677839884) (lf 156134677839884)) (node (lf 17114325151) (lf 1116988373152940072) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8855446079352376918102) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 828744804203675660) (lf 3227913) (lf 3227913))) (node (node (lf 11611234443) (lf 1144031966183538774) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 9150449846254446313516) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 738675560972320788) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 136350381572163) (lf 8707908129171172032550) (lf 13355901063)) (node (lf 134702591025317) (lf 1080976068271767568) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852302357) (lf 9298023803242437673012) (lf 7852302357) (lf 7852302357)) (node (lf 68727329415221) (lf 13288824902) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023080250834952) (lf 123158389325864) (lf 134154378182736) (lf 1225023080250834952)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 8265060189303468556360) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 7674593206973476683784) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1843393) (lf 918844288233209928) (lf 1843393) (lf 1843393)) (node (lf 1614019) (lf 1008911876090232872) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 698136016694919176) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 1098979473544347660) (lf 3375389) (lf 3375389))) (node (node (lf 12684992677) (lf 864777994168942608) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 138550008840236) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 1130534358420930582) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539277) (lf 9076536757075279380502) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 8707908120375079010326) (lf 1204363)) (node (lf 12819226791) (lf 864785690750451728) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476787339) (lf 136350381572112) (lf 1098992670636671056) (lf 11476787339)) (node (lf 101717107957911) (lf 864777994169024542) (lf 101717107957911) (lf 101717107957911)) (node (lf 712777) (lf 9298276004821570879540) (lf 712777) (lf 712777)) (node (lf 69827109511283) (lf 1108016360619688046) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10256777031044682629126) (lf 1116987276527599660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1024061) (lf 131951999451166) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 136353133035596) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 8560226073697495678984) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631049378) (lf 1135019269370642508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127007083520135) (lf 1080981565829988392) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404873) (lf 1130484879725854732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244331) (lf 8559964868217642598414) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 1062950678135930916) (lf 9463472261)) (node (lf 16107700398) (lf 900818886352863248) (lf 16107700398) (lf 16107700398)) (node (lf 62127843418129) (lf 112161863598126) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171728) (lf 138004548485228) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 94567463469188) (lf 918823944785068062) (lf 8560226106682844512324) (lf 94567463469188)) (node (lf 9076626847213796245654) (lf 9150359766565317345310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 139650191573046) (lf 2056413) (lf 2056413)) (node (lf 136905775440087) (lf 9076428662987640897544) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416376981) (lf 864790095440904244) (lf 12416376981) (lf 12416376981)) (node (lf 4228243487) (lf 9298275992726942973982) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 138552827412566) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 8559928838321111941132) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 16912449603) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 98967589650476) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 16845471756) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 9076689875064563744782) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 1044936279760633894) (lf 4764852231)) (node (lf 11363464594523139899412) (lf 12885426192) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 131956429430988) (lf 9150593962542034059310) (lf 131956429430988) (lf 131956429430988)) (node (lf 7718199347) (lf 1130538759554515012) (lf 7718199347) (lf 7718199347))) (node (node (lf 86871016292486) (lf 95668450738216) (lf 9076843028238220197958) (lf 86871016292486)) (node (lf 499755) (lf 9150395795362336374814) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 131954281152576) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 8559964864919107715080) (lf 2039929) (lf 2039929))) (node (node (lf 156134677839884) (lf 1008913531129298998) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223028284) (lf 12080021544) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 9150666042126304673878) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 82472767504396) (lf 3178765) (lf 3178765))) (node (node (lf 15771984011) (lf 1135039055815114819) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 7896107278036934131756) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016824881924623630630988) (lf 1130511268542185492) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342661) (lf 1107986673335975956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541129293831) (lf 107213926793232) (lf 9076870032243798425638) (lf 22541129293831)) (node (lf 6936804533563976614036) (lf 14362001424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 112162266251316) (lf 5839052823) (lf 5839052823)) (node (lf 68727329300533) (lf 13959651408) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 134155988795496) (lf 12013723795)) (node (lf 1466523) (lf 9298023791147809767454) (lf 1466523) (lf 1466523)) (node (lf 15101305041) (lf 123158724870216) (lf 15101305041) (lf 15101305041)) (node (lf 1040507) (lf 91268592222216) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 13422362664) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 747682759421771784) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077))) (node (node (lf 15906349229) (lf 1116979577059786768) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 9371909854331165917228) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 747687708499165220) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424597) (lf 8560036930209727168534) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 1098979474215436310) (lf 155653)) (node (lf 61026049810471) (lf 100059182333968) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 9150666019036560490540) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 1130512369127571492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9740205152082650513412) (lf 112163272884240) (lf 1062957276547874884) (lf 9740205152082650513412)) (node (lf 9002857885867424645268) (lf 17046683664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 117659824472116) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 1130537662458789992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3556941843) (lf 900814488306475052) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150015983770) (lf 8855337962174994251806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 8265105225299742343240) (lf 942147) (lf 942147)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 1026932878649893058) (lf 1008918473160097832) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642313) (lf 891797947497889800) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 8560181039900245147660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3342691) (lf 130851950936086) (lf 1089541)) (node (lf 16040452239) (lf 1135001672419213328) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132676) (lf 105564793733166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1130537658029604902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5167489035) (lf 138551552344080) (lf 15570763880) (lf 5167489035)) (node (lf 101717107859607) (lf 1080950779504033822) (lf 101717107859607) (lf 101717107859607)) (node (lf 991329) (lf 109963377180726) (lf 991329) (lf 991329)) (node (lf 69826975260727) (lf 16846323828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671546503) (lf 810743594935025710) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 8855401012569777553438) (lf 16980091061) (lf 16980091061)) (node (lf 1597603) (lf 9150548943038434689100) (lf 1597603) (lf 1597603)) (node (lf 14093884496544365527102) (lf 8781695088973470040072) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724216359) (lf 14362894422) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1144037459110920232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803273) (lf 936833944040112140) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506477) (lf 90169483231246) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 92487031301390908245950482) (lf 1135006070465789968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078755400) (lf 117659421818926) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074449) (lf 138005219573878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112161729912964) (lf 963877533244899358) (lf 8707908145663846449220) (lf 112161729912964)) (node (lf 136901614297269) (lf 7895990176750040891422) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 9298167919530025418806) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 8559928836122088685576) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1515669) (lf 963869287243235380) (lf 1515669) (lf 1515669)) (node (lf 12953575583) (lf 11543085096) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 139653010145376) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 7231790286609372577804) (lf 3449251) (lf 3449251))) (node (node (lf 1333122667058085924) (lf 1008923977362178134) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 7047094345) (lf 7896026213243641315372) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 127552879132686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 8707745999584586399782) (lf 10134560903)) (node (lf 134702591025331) (lf 1008916274136809488) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 9372080992216517935150) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1044943975603830854) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 109962102112296) (lf 135253218738246) (lf 9346855575561)) (node (lf 11585104751533025017898) (lf 100066161770526) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523603999) (lf 9150593972437638709312) (lf 8523603999) (lf 8523603999)) (node (lf 1693419988264583272) (lf 7305649318299359805448) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1288081174635470862) (lf 12885426211) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581247) (lf 918834384642424872) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 9372026976508780085344) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 7674593209172499939340) (lf 3375377) (lf 3375377))) (node (node (lf 59926403915789) (lf 1144052854756982908) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 9150503889449974857772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 1098963531162615828) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293511) (lf 114359142055956) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 107762206408726) (lf 1204357)) (node (lf 11142328850567594852390) (lf 131948911853584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124497688531386380) (lf 9372062976718496792620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826572574827) (lf 11007123492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 1597456) (lf 936857586492899398) (lf 1138699)) (node (lf 65424633159703) (lf 1144046255204073488) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 138550545711156) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 1130534364192292972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12147925139) (lf 11544059948) (lf 12147925139) (lf 12147925139)) (node (lf 532541) (lf 7896125284738862252062) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 9371909869724328706120) (lf 1990885) (lf 1990885)) (node (lf 1711436586065690684) (lf 9076680864566774104072) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 55528894308389) (lf 1008918477656555596) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 14362001448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487820872) (lf 1130531058946473992) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 114358605185036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 12953444525) (lf 918829986595848208) (lf 12953444525) (lf 12953444525)) (node (lf 8707854107422429315212) (lf 7527172397661583638574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 138001864130628) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 42334217707533) (lf 878296495940796446) (lf 1108019661100728436) (lf 42334217707533)) (node (lf 135801968418983) (lf 7084324430306089467934) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 7896125297933001785398) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 6051162634893771505672) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429642887) (lf 13087653934) (lf 14429642887) (lf 14429642887)) (node (lf 4362592311) (lf 8855446048566051340318) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 9371954907919625748556) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 9003074032256896827400) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100617059360903) (lf 16107044899) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 1071941932861472780) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506479) (lf 1044936278150021134) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 9003056033251550101540) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 918834384642424848) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461164236816) (lf 138550143057966) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177961) (lf 1130517868833275972) (lf 16175177961) (lf 16175177961))) (node (node (lf 25839664226311) (lf 1134996726899245086) (lf 129755526299716) (lf 25839664226311)) (node (lf 12953526453) (lf 9371729702649489375262) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 9150485886046581620800) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 7305577260705321746440) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302683) (lf 1080962874132160564) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 1144008871808172072) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 138555109113976) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 9076464693983683182604) (lf 3383707) (lf 3383707))) (node (node (lf 3154485291) (lf 1135024764781297750) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 105564659515436) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 1130537656418992142) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506497) (lf 828744804740546580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 8560226090190170095654) (lf 11208351879)) (node (lf 103916265447589) (lf 1144024264971190288) (lf 103916265447589) (lf 103916265447589)) (node (lf 958533) (lf 105565196386356) (lf 958533) (lf 958533)) (node (lf 2007157) (lf 1130534361642156102) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 548904) (lf 127557308317776) (lf 1224988445433233416)) (node (lf 1548443) (lf 9297978755151535980574) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 9298276011418640646208) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 90169080578056) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 1135007169977434152) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9372081032898448162936) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 936849886958714892) (lf 3522833) (lf 3522833))) (node (node (lf 11068532865973856010252) (lf 783713199668314128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 123156845821996) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 101165472858134) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342667) (lf 828752501456273430) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 8560226081394077073430) (lf 1204359)) (node (lf 11745452199) (lf 783720896249823248) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 8264952088618760306734) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291503) (lf 138001058676774) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9597722763) (lf 131952334995472) (lf 13289062470) (lf 9597722763)) (node (lf 11437512784544503480342) (lf 783713199668396062) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108003719927611542) (lf 9150593965840568942644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041812513980596) (lf 16846258284) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836371475) (lf 1008913530458210348) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107765) (lf 9371864810638310735902) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 117661435084876) (lf 1990887) (lf 1990887)) (node (lf 1139548161054572732) (lf 9002902895471056437256) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125906229502117) (lf 1080976073842098252) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 16912449576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 10402988040) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 134149814779916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 91270471270436) (lf 2483200005)) (node (lf 12886327468) (lf 1135002771930857488) (lf 12886327468) (lf 12886327468)) (node (lf 44535388905489) (lf 9150485876150976970798) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 138002669437008) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81000834017446539126980612) (lf 819741998096760862) (lf 8560181070686570725444) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 131953610063926) (lf 1827037) (lf 1827037)) (node (lf 140204444672231) (lf 7305541231908302716936) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7896026205551422750854) (lf 1135002774548742190) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 9150666011339979096094) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 123159664394326) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 134149546344456) (lf 3187075) (lf 3187075))) (node (node (lf 1035923583015338118) (lf 16643981379) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 9297942734051098345516) (lf 4899528713) (lf 4899528713)) (node (lf 7315742795) (lf 1107970729880502284) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 107761669537806) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 882806693175001126) (lf 4764803079)) (node (lf 29140480991253) (lf 1144014369366392848) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 9298122879135705120814) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986913395) (lf 1130534361507938372) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 1144021518340046878) (lf 9076734941847163109446) (lf 96217938911371)) (node (lf 1116998273120780468) (lf 7896017198347805163550) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980386013) (lf 9298077853035035983936) (lf 16980386013) (lf 16980386013)) (node (lf 9150697582724241866934) (lf 7231799291609604079624) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 19059081228) (lf 12215148598) (lf 19059081228) (lf 19059081228)) (node (lf 9371810785588483047582) (lf 864790088797028392) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449944167) (lf 9150593984532266614870) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 7231799293808627335180) (lf 3260681) (lf 3260681))) (node (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 9298023798844391161900) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 101165472841748) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 891813891221798932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 86865915133968) (lf 9003056034351061729318) (lf 13356032135)) (node (lf 103915996881045) (lf 1117004865827602448) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650483863572) (lf 109963242962996) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8389599349) (lf 13288562758) (lf 8389599349) (lf 8389599349))) (node (node (lf 1543675923) (lf 138549404860456) (lf 135253889826896) (lf 1543675923)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 6510338129) (lf 8855355999663247949896) (lf 6510338129) (lf 6510338129)) (node (lf 136905708339384) (lf 8560036922513145774088) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15033958558) (lf 13422362659) (lf 15033958558) (lf 15033958558)) (node (lf 1630403) (lf 1135012667535654952) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1130481580922486792) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 12349177868) (lf 3391773) (lf 3391773))) (node (node (lf 11611185293) (lf 900806791724777488) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 139649520484396) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 10403102742) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178833) (lf 90170020102166) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 8781695096670051434518) (lf 1335435)) (node (lf 11745419407) (lf 900814488306286608) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735783) (lf 1130531060959739942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624270987) (lf 136347495456784) (lf 13960151120) (lf 13624270987)) (node (lf 135802102669491) (lf 900806791724859422) (lf 135802102669491) (lf 135802102669491)) (node (lf 991319) (lf 9372062981116543303732) (lf 991319) (lf 991319)) (node (lf 69827109511255) (lf 1130538762373087342) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044238822162438) (lf 1135001675037114412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 136350046027806) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 138552156323916) (lf 1925315) (lf 1925315)) (node (lf 69826975227967) (lf 8707800026287440527368) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1026915284114751620) (lf 1144026466477916236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 1117010363385823272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 738675560435449868) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309867) (lf 9076473702282449567758) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 1098979475154960420) (lf 11074084997)) (node (lf 16107700396) (lf 918833285130780688) (lf 16107700396) (lf 16107700396)) (node (lf 62128917192777) (lf 7896125293534955274286) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 130854233006190) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112159649513604) (lf 10940039198) (lf 8707800059272789360708) (lf 112159649513604)) (node (lf 9076653869361651826838) (lf 9371720695450234617886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 8265105215404137693238) (lf 1810587) (lf 1810587)) (node (lf 136905775440055) (lf 5534662808028219293704) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1237129) (lf 900818886352986164) (lf 1237129) (lf 1237129)) (node (lf 8523341871) (lf 9372062969021915398174) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 139652339056726) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 78074720927756) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241189) (lf 16913031292) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8264952087519248678956) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 738675560569667598) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 8560226076996030562318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 1062950678270148646) (lf 2617434119)) (node (lf 11363716799950764785700) (lf 1135012667535654928) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 131956429430984) (lf 9298167915131978907694) (lf 131956429430984) (lf 131956429430984)) (node (lf 111830139851395719213236274) (lf 13154607172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95667109314694) (lf 107214061027368) (lf 127556637229126) (lf 95667109314694)) (node (lf 1007677) (lf 9297969747952281223198) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 136352327729216) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 8707538817509052563464) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 1116992774085738550) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 1008905279020367912) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 9372026971011221946454) (lf 7986864231) (lf 7986864231)) (node (lf 3244301) (lf 6125057699778824273932) (lf 3244301) (lf 3244301))) (node (node (lf 8633859947400709554314) (lf 1144046257687216240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 112161729380396) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 1130531059751780372) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162439) (lf 12349243412) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926016521) (lf 107214061027344) (lf 130853024677926) (lf 40134926016521)) (node (lf 9002857885867424759972) (lf 15033171984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 8265060178308352278580) (lf 7986667543) (lf 7986667543)) (node (lf 8389566517) (lf 16846028880) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 135255500439656) (lf 14161207443)) (node (lf 2056371) (lf 9371810767442782191646) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 131954818023496) (lf 123709958095056) (lf 123709958095056)) (node (lf 1007731) (lf 936849886690279432) (lf 1007731) (lf 1007731))) (node (node (lf 352291) (lf 963880282359513160) (lf 352291) (lf 352291)) (node (lf 6778626117) (lf 963880277192015912) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 1130494775062216712) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 8707745985290935238668) (lf 3522845) (lf 3522845))) (node (node (lf 15906218125) (lf 1134993975837704208) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162635) (lf 8855446056262632734764) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 1130494776941264932) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539285) (lf 8781397859094644441110) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1107986673470193686) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 105557411561488) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 9298239971626505338924) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 1044925283906158628) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13490004103) (lf 286736) (lf 1098986073566904388) (lf 13490004103)) (node (lf 1499191) (lf 1135030259721961488) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 123157382692916) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 1108013062084804712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 172051) (lf 900827139401121836) (lf 172051) (lf 172051)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 8855401035659521736776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 1117004865827602472) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 1130512367248523272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 8560226075896518934540) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3178857) (lf 134150485868566) (lf 872488965)) (node (lf 96218744414351) (lf 1144008871808172048) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 8265006131814288850990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374758) (lf 11141341222) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1140957189) (lf 139648916504592) (lf 1099008063799459948) (lf 1140957189)) (node (lf 135802102669479) (lf 1116979577059868702) (lf 135802102669479) (lf 135802102669479)) (node (lf 991305) (lf 7896107283534492270646) (lf 991305) (lf 991305)) (node (lf 69826975162455) (lf 16510050422) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12282224791) (lf 864786796906020910) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 9150548917749667250206) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 9371909871923351961676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 9003056017858387312648) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540153895) (lf 15033720928) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1135043453861691432) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 1044920335097200652) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522861) (lf 828753600431046670) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3539313) (lf 9076689887159191650340) (lf 11074183301)) (node (lf 12282405043) (lf 1144013269854748688) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 123156980039726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194345) (lf 1507483) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 1080953531370700830) (lf 9003056050843736145988) (lf 1171471)) (node (lf 12953526455) (lf 8264925058224903012382) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 9371954895824997842998) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 9076437670186895654920) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416360585) (lf 963877534721294388) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 1008900880973791272) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 136355548954736) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 7674512144379207122956) (lf 3482023) (lf 3482023))) (node (node (lf 1333122667058085896) (lf 1080981571400237142) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 5436416009) (lf 8264961094718503436332) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1130533258372415502) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 129751902421006) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 107763280150566) (lf 11208302727)) (node (lf 99517816152213) (lf 1080973869248479248) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771729391762) (lf 7896026217641687826484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 1130531063107223622) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 112161125400616) (lf 8707908152260916215888) (lf 44531361898509)) (node (lf 1564861) (lf 7896026205547059920926) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 9298167925027583557696) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554793) (lf 8560027915313891016712) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 12886237248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581245) (lf 12214255656) (lf 1581245) (lf 1581245)) (node (lf 6912794663) (lf 9298276029010826690656) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 9076545758776975998988) (lf 3408145) (lf 3408145))) (node (node (lf 11068316684945203691532) (lf 1144052856904466556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044945627757707400) (lf 9298077842039919706156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 1130537656821645332) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342663) (lf 8707908119275567382548) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 7674737329858134196246) (lf 1335429)) (node (lf 11142328842320922066958) (lf 136347495235600) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124497688531337228) (lf 9372080991117006307372) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 69826572574823) (lf 11006861348) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1006739467) (lf 117660831105040) (lf 1044943977549987910) (lf 1006739467)) (node (lf 11437512784544503578662) (lf 1135043453861691408) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951430) (lf 139650057355316) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513076) (lf 1130537662727225452) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 11543273516) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 8265060166213724373022) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 9371954905720602493000) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 107761266884616) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 15033172008) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 1130533257969762312) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 9076842996352382992396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 8707610890496253411364) (lf 1409392645)) (node (lf 16174669997) (lf 11677319184) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898083468) (lf 109962840309806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 108864000450630) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3020005381) (lf 810737553727979550) (lf 16376070260) (lf 3020005381)) (node (lf 135801968418967) (lf 7379472335485979164702) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 8265060179407863906358) (lf 1007711) (lf 1007711)) (node (lf 140204444672243) (lf 6124949611188743929864) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 14429905047) (lf 14429905047)) (node (lf 4362592303) (lf 9150593953745941037086) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 9372026965513663807564) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 129751499767816) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875364007) (lf 16107462768) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 7895990184446622285868) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621465800) (lf 1071933685383413772) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277107) (lf 1098979473678565390) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 3277175) (lf 9076843009546522525732) (lf 1006706695)) (node (lf 16308953267) (lf 12214255632) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 139649654702126) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177937) (lf 1130531062973005892) (lf 16175177937) (lf 16175177937))) (node (node (lf 25840603766799) (lf 1134993975838007326) (lf 134153572876356) (lf 25840603766799)) (node (lf 136902151184565) (lf 7379508364282998194206) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663131) (lf 112163071557696) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363734) (lf 8559955857719852957704) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269907) (lf 1116991674574110772) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 11677319208) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 139654620758136) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 81373255860236) (lf 3178761) (lf 3178761))) (node (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 7896071249239915102252) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 10403037198) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 82473304375316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 9076734924254977064998) (lf 13355835527)) (node (lf 134702859493557) (lf 13690830864) (lf 134702859493557) (lf 134702859493557)) (node (lf 565269) (lf 8265006135112823734324) (lf 565269) (lf 565269)) (node (lf 68727597867123) (lf 1130537660177088582) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250851340) (lf 1597480) (lf 129756331606096) (lf 1225023080250851340)) (node (lf 2056381) (lf 9371765731446508404766) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 9372081002112122585152) (lf 14967038111) (lf 14967038111)) (node (lf 136905708437736) (lf 828753600028393480) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1581215) (lf 1080969474624847936) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 1144014369366392872) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 698134917183275016) (lf 15638257831) (lf 15638257831)) (node (lf 3211543) (lf 1044936278015803404) (lf 3211543) (lf 3211543))) (node (node (lf 11611234469) (lf 810734797835190288) (lf 11611234469) (lf 11611234469)) (node (lf 7181279307) (lf 131952938975276) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823917) (lf 1130511268676403222) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391821) (lf 7305649325995941199894) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 9076734915458884042774) (lf 1335431)) (node (lf 11745452175) (lf 810742494416699408) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 7084369475098456277038) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 1130511269750145062) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11476770955) (lf 131948912074768) (lf 1044949475108126800) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 810734797835272222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 9298167918430513791028) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982748852) (lf 1099009161364930670) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 47830836371463) (lf 1080958479508570156) (lf 47830836371463) (lf 47830836371463)) (node (lf 499757) (lf 117658348077086) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 123158993305676) (lf 1892547) (lf 1892547)) (node (lf 1139548160517701820) (lf 9076689871766028861448) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125906229436549) (lf 1117004870861127756) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 17046683688) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 16845438984) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326247) (lf 81373390077966) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 891813892295540772) (lf 4630683653)) (node (lf 16107552940) (lf 1144009971319816208) (lf 16107552940) (lf 16107552940)) (node (lf 62128917192781) (lf 9298059828740921819182) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 127555698122856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835723) (lf 864780749256523806) (lf 9076689904751377694788) (lf 112711552835723)) (node (lf 9076653869361651925158) (lf 8264916051025648255006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 136351656640566) (lf 1810643) (lf 1810643)) (node (lf 140204444672215) (lf 7674476113383164837896) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237141) (lf 1135014320159031342) (lf 1237141) (lf 1237141)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 131955757547606) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 135249057988616) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981061849222) (lf 16644595832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9371729710346070769708) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1130538755796418572) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 7674737325460087685134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 891813892429758502) (lf 1543626759)) (node (lf 64324987412501) (lf 900825483422728208) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734856) (lf 9371909855430677545006) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 1098986071620747332) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911367) (lf 94568939094056) (lf 114362497499206) (lf 96217938911367)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 117660629778496) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957162926262) (lf 7305586267904576503816) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 19059408916) (lf 12214362166) (lf 19059408916) (lf 19059408916)) (node (lf 1581121) (lf 900818886352863272) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 9298167937122211463254) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 7674521151578461880332) (lf 3293449) (lf 3293449))) (node (node (lf 11745452171) (lf 1144037461594194016) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 7527172396562072010796) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429645) (lf 138001058529300) (lf 68726792429645) (lf 68726792429645)) (node (lf 3227973) (lf 1044936278552674324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 107212987154448) (lf 9076843010646034153510) (lf 7305658333200028598407)) (node (lf 134702859460757) (lf 1135019264605519888) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 8265042163909842763828) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 16845946950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 139648916504616) (lf 9003074085033454960744) (lf 3422740499)) (node (lf 2056383) (lf 8855301933377975222302) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 9150503904843137646664) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905574121656) (lf 8707610875103090622472) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1335331) (lf 13423108168) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1144019866924613672) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 738675560167014408) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 7305793435686459179020) (lf 3440925) (lf 3440925))) (node (node (lf 15906218149) (lf 918821190502694928) (lf 15906218149) (lf 15906218149)) (node (lf 15772246155) (lf 8265105209906579554348) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 10067337238) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 9076843001849941131286) (lf 1597579)) (node (lf 16040452263) (lf 918828887084204048) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 8855256906177794457646) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 1130533259983028262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 136352529055760) (lf 1062977067757174888) (lf 7453250302387237781643)) (node (lf 105015777091751) (lf 918821190502776862) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967255) (lf 105565330604086) (lf 8120967255) (lf 8120967255)) (node (lf 69827109511223) (lf 16846274670) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 138549069316126) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 139651667968076) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529118) (lf 9076734907762302648328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026919682161262724) (lf 14362001443) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 1080987063388209192) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 101165472776204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 82472901722126) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 1107986674409717796) (lf 13221568645)) (node (lf 1466419) (lf 12080021520) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 8265060175009817395246) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792527921232) (lf 138004682702958) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 918828891447050372) (lf 10603749406) (lf 9002947964452679057476) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 7379481342685233922078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 9150548930943806783542) (lf 1827027) (lf 1827027)) (node (lf 136905775308983) (lf 6051171642093026263048) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1515671) (lf 918833285130903604) (lf 1515671) (lf 1515671)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 131956428636256) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 5534689831825006821388) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 17046986878) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 9150395803058917769260) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 101165472792590) (lf 15906726059) (lf 15906726059)) (node (lf 3473723) (lf 9076734911060837531662) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 1098979475289178150) (lf 4764917767)) (node (lf 11363716799950764785684) (lf 1144019866924613648) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728595) (lf 9371954891426951331886) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 13154345028) (lf 16577896691) (lf 16577896691))) (node (node (lf 95668115988618) (lf 98966985670696) (lf 129755660517446) (lf 95668115988618)) (node (lf 516147) (lf 9371756724247253647390) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 138551351017536) (lf 6510338079) (lf 6510338079)) (node (lf 8121147509) (lf 8781325793804024987656) (lf 8121147509) (lf 8121147509))) (node (node (lf 1288063580368977934) (lf 1135007172595253302) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028284) (lf 1116991671687872552) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927751) (lf 9372062999808240975958) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 828752500785184780) (lf 3326221) (lf 3326221))) (node (node (lf 1417261) (lf 1135043456478969976) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7896125292435443646508) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 1130533258775068692) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211591) (lf 8560172037099036901396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 98960543219728) (lf 135251071254566) (lf 9740061023700435124228)) (node (lf 9002857885867424759956) (lf 16107044880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 9150503893848021368884) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 1130533264412213352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 810742495423397932) (lf 135255768875116) (lf 14161436819)) (node (lf 1400987) (lf 7527172388865490616350) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 136352864600136) (lf 843877) (lf 843877)) (node (lf 2072827) (lf 1044936277747367944) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 1135017065582231592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 101165472743432) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359007) (lf 8781532961585907662860) (lf 3359007) (lf 3359007))) (node (node (lf 130303739076749) (lf 1144001175226662928) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9150593961442522431532) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 101166076878884) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178841) (lf 91269531746326) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 12349259798) (lf 1106053)) (node (lf 61026049777679) (lf 112155286634512) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9372026947921477763116) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 1130531060825522212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13490004101) (lf 1335312) (lf 1107993272821661764) (lf 13490004101)) (node (lf 30239992635415) (lf 1117024657037197328) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 131953475846196) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 15570526312) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3556941829) (lf 918828892922937388) (lf 3556941829) (lf 3556941829)) (node (lf 4362575925) (lf 9371846796239801221150) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 9150548940839411433544) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347516) (lf 8560172030501967134728) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1135019264605519912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 936833943771676680) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 9002947933666353479692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 135249997512726) (lf 1409359877)) (node (lf 131403384938639) (lf 819750793317302288) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 9298023799943902789678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 16845684774) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3020038157) (lf 89620801191966) (lf 15839199340) (lf 3020038157)) (node (lf 135802102669463) (lf 1144001175226744862) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967241) (lf 8265042165009354391606) (lf 8120967241) (lf 8120967241)) (node (lf 69826975031351) (lf 16846340214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429708439) (lf 11678277678) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681516) (lf 9298122870339612098590) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 8855446073854818779212) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 9076842994153359736840) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88859811084653856798556166) (lf 15033172035) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1144050653250650152) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465828) (lf 1130531059214909452) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 8560036925811680657422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 114360215797796) (lf 13221666949)) (node (lf 12148170899) (lf 864791188308672528) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226405969936) (lf 131953073193006) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194321) (lf 2056376) (lf 16175194321) (lf 16175194321))) (node (node (lf 17043571204107) (lf 1116979577059827742) (lf 127556503011396) (lf 17043571204107)) (node (lf 136902151184567) (lf 8855220868584682405918) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 109964048269376) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 78074452492296) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1515657) (lf 1008905283517022260) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 1116987273641295912) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 138554572243056) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 8559955859918876213260) (lf 3514795) (lf 3514795))) (node (node (lf 1333122667058069512) (lf 1117010366271782998) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874249) (lf 7379562415175108132908) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 1071941932995690510) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 134149948997646) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 8560181054193896308774) (lf 13355786375)) (node (lf 134702322573477) (lf 1117002666804314128) (lf 134702322573477) (lf 134702322573477)) (node (lf 958547) (lf 8264961099116549947444) (lf 958547) (lf 958547)) (node (lf 16309182643) (lf 1130533262130511942) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 112163272884264) (lf 9003056057440805912656) (lf 44531361898505)) (node (lf 1548467) (lf 8264961087021922041886) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 9371954901322555981888) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554745) (lf 8707601867903835865096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10671546511) (lf 12885450816) (lf 10671546511) (lf 10671546511)) (node (lf 1581241) (lf 963870381587218472) (lf 1581241) (lf 1581241)) (node (lf 16040927463) (lf 9372063005305799114848) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 882806691430170636) (lf 3457297) (lf 3457297))) (node (node (lf 11068532857727317475340) (lf 86864103194640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 9371864818334892130348) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 16845537300) (lf 130307900154029) (lf 130307900154029)) (node (lf 3244363) (lf 127553281785876) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 8560181045397803286550) (lf 1597573)) (node (lf 11142328850567594852366) (lf 138546786926608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 7379508373079091216430) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 16845668388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2885787659) (lf 123156241842192) (lf 1098987173078532166) (lf 2885787659)) (node (lf 11437512784544503578646) (lf 1144050653250650128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917328870719638) (lf 8265105214304626065460) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982863540) (lf 15838961772) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966046916740) (lf 13087637548) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094074925) (lf 8855355976573503766558) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 7674737322161552801800) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 1008918479804039244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 16107044904) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807456308923179341512744) (lf 1130534357481406472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 127552744914956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 16174817455) (lf 1080959575597105168) (lf 16174817455) (lf 16174817455)) (node (lf 1712209) (lf 7896107279136445759534) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 138001998348358) (lf 1974385) (lf 1974385))) (node (node (lf 5167489029) (lf 810734798842003486) (lf 16510287990) (lf 5167489029)) (node (lf 135802505322663) (lf 7527046288075924013086) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 117659958689846) (lf 680011) (lf 680011)) (node (lf 136905775538391) (lf 828739306377019400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 9298167906335885885470) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 9372062994310682837068) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 9076870015751124008968) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819750800901554310) (lf 16107724912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621449416) (lf 1130534357749841932) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391797) (lf 1107986672933322766) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3342711) (lf 127554355527716) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1116992771199516688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178579145) (lf 8265105211006091182126) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145169) (lf 1130533261996294212) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961448974183116652550) (lf 1135014319085289502) (lf 135253084520516) (lf 9961448974183116652550)) (node (lf 16711622837) (lf 7527082316872943042590) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956932425629850) (lf 8265060184905422045248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363702) (lf 8707529810309797806088) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 1135006073083625524) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1008901980485435432) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 139654889193596) (lf 15369543845) (lf 15369543845)) (node (lf 3211529) (lf 6124994649384040972300) (lf 3211529) (lf 3211529))) (node (node (lf 11745468587) (lf 1144031964036055126) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 8265006130714777223212) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 16845488142) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 828752501322055700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 114360350015526) (lf 11208417415)) (node (lf 101716973625493) (lf 1008918473160097808) (lf 101716973625493) (lf 101716973625493)) (node (lf 958485) (lf 9150449850652492824628) (lf 958485) (lf 958485)) (node (lf 8389566579) (lf 1130538759688732742) (lf 8389566579) (lf 8389566579))) (node (node (lf 1225023080250851336) (lf 123156241842216) (lf 130855843250256) (lf 1225023080250851336)) (node (lf 1564851) (lf 7379562407478526738462) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 112163608428616) (lf 17114587295) (lf 17114587295)) (node (lf 136905708437688) (lf 7305658325498614562824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1843359) (lf 1144019869408149568) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 12885426216) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 1130480481410842632) (lf 16577847527) (lf 16577847527)) (node (lf 3277079) (lf 1062950676525318156) (lf 3277079) (lf 3277079))) (node (node (lf 11611234445) (lf 819741997224149008) (lf 11611234445) (lf 11611234445)) (node (lf 12175328511995280900106) (lf 136350985551916) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091597) (lf 1044920335768289302) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 8560027923010472411158) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 114359276273686) (lf 1597575)) (node (lf 16040452267) (lf 819749693805658128) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 100067235512366) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 1130512369261789222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624254603) (lf 131954482479120) (lf 1062963873617641552) (lf 13624254603)) (node (lf 101717107957927) (lf 819741997224230942) (lf 101717107957927) (lf 101717107957927)) (node (lf 794711) (lf 9371954894725486215220) (lf 794711) (lf 794711)) (node (lf 2023543) (lf 1130537662861443182) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 1080971124496269356) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 123155906297886) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 131955086458956) (lf 1892515) (lf 1892515)) (node (lf 9335178535360133824700) (lf 108860778528776) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810742502000967812) (lf 1135019267223158860) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1008923970718318632) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803303) (lf 698136016963354636) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457321) (lf 7305586271203111387150) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 1044936279626416164) (lf 4630814725)) (node (lf 131954281660588) (lf 864790088797028368) (lf 131954281660588) (lf 131954281660588)) (node (lf 53331750395921) (lf 9371846805035894243374) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 138004280049768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835717) (lf 900806791725080606) (lf 108864805060676) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 138550679928886) (lf 1810635) (lf 1810635)) (node (lf 140204444672183) (lf 8559919828922833928200) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10134659209) (lf 1144009973803499566) (lf 10134659209) (lf 10134659209)) (node (lf 8523341879) (lf 9372026940224896368670) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 136353804124246) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 828740406157099020) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 7527082324569524437036) (lf 5436416069) (lf 5436416069)) (node (lf 7449960523) (lf 10403020812) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 8560181040999756775438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 936849888703545382) (lf 2617368583)) (node (lf 64324987297813) (lf 918839882200645648) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 8855446057362144362542) (lf 131955422757064) (lf 131955422757064)) (node (lf 7986896947) (lf 1130537660042870852) (lf 7986896947) (lf 7986896947))) (node (node (lf 783713206178758790) (lf 107213926793256) (lf 9003056051943247773766) (lf 783713206178758790)) (node (lf 499763) (lf 8855247890182446678046) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 123158187999296) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 7674521149379438624776) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 19059408908) (lf 1008906383028650038) (lf 19059408908) (lf 19059408908)) (node (lf 175926223028284) (lf 918833285130780712) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 9371954913417183887446) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 8559964867118130970636) (lf 3326217) (lf 3326217))) (node (node (lf 15772016811) (lf 1144037463741677664) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 109962706092076) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 882790749048438804) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 1098979474081218580) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 13086556176) (lf 127554489745446) (lf 1122313)) (node (lf 134702322458773) (lf 1144026463994478608) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 8855337974269622157364) (lf 7986667591) (lf 7986667591)) (node (lf 8121131061) (lf 1044949473161969744) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161191059) (lf 783720896249823267) (lf 9076870068527682142312) (lf 14161191059)) (node (lf 1466539) (lf 9150449838557864919070) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 117661166649416) (lf 15101321425) (lf 15101321425)) (node (lf 1024123) (lf 9002758780282980319240) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 918844280247222312) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1130493675550572552) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 7674728317161321299980) (lf 3473693) (lf 3473693))) (node (node (lf 12684992653) (lf 10603446288) (lf 12684992653) (lf 12684992653)) (node (lf 1053954476615417994) (lf 8855401020266358947884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 16845553686) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244369) (lf 7674593214670058078230) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335443) (lf 3260771) (lf 127553416003606) (lf 1335443)) (node (lf 12819226767) (lf 11543085072) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 9371765740242601426990) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735727) (lf 1071947981182058534) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 138549404860432) (lf 1099005864776204392) (lf 1155085)) (node (lf 105015777091735) (lf 10603528222) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120885321) (lf 8265006136212335362102) (lf 8120885321) (lf 8120885321)) (node (lf 66528440148023) (lf 1130538762775740532) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282159251) (lf 1144008874291871788) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 139648580960286) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 8265105227498765598796) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529086) (lf 114358336749576) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 14362632278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1117015860944044072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 1130511268005314572) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391789) (lf 6125057700878335901710) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 12349374500) (lf 10000375941)) (node (lf 3691421747) (lf 1080962874132037648) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 8855355985369596788782) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 138005085356148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112161729912970) (lf 13087522846) (lf 9076734940747651481668) (lf 112161729912970)) (node (lf 106115288719541) (lf 7527055295275178770462) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 8855446061760190873654) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 6124958618387998687240) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416376969) (lf 12080930868) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 864785690750451752) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 136354475212896) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 6051198665889813790732) (lf 3326211) (lf 3326211))) (node (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899512329) (lf 9371756731943835041836) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 1130511268139532302) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 114358739402766) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 1107986674543935526) (lf 4765048839)) (node (lf 11363716799950764670996) (lf 918844280247222288) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 712787) (lf 9298239972726016966702) (lf 712787) (lf 712787)) (node (lf 16443662547) (lf 16845930564) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988614) (lf 100059182333987) (lf 130855172161606) (lf 95668115988614)) (node (lf 516139) (lf 7084369466302363254814) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 139650862661696) (lf 8523604055) (lf 8523604055)) (node (lf 8121147497) (lf 82472499068936) (lf 8121147497) (lf 8121147497))) (node (node (lf 1288081172555022350) (lf 1144014371850010678) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 21475369022) (lf 1135006070465789992) (lf 21475369022) (lf 21475369022)) (node (lf 7449927719) (lf 9150666047623862812768) (lf 7449927719) (lf 7449927719)) (node (lf 3244303) (lf 90169349013516) (lf 3244303) (lf 3244303))) (node (node (lf 24741897609229) (lf 1135043458626453624) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747652) (lf 8265060173910305767468) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873101) (lf 1071941933398343700) (lf 132507057873101) (lf 132507057873101)) (node (lf 3227975) (lf 8560181044298291658772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 105564055535632) (lf 891820490707484740) (lf 9740205138888510980100)) (node (lf 9002839869819446395028) (lf 16643981328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 9298077846437966217268) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 1071984265065775208) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 135255903092846) (lf 7748434236364146507923)) (node (lf 2056363) (lf 109961766567966) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 138551887888456) (lf 876645) (lf 876645)) (node (lf 2089211) (lf 1062950676256882696) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1135017065582231619) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1144024264971190312) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 138001058430984) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408159) (lf 107761535320076) (lf 3408159) (lf 3408159))) (node (node (lf 8707709974640019669132) (lf 95660598951952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 9298167914032467279916) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167084) (lf 882795697320525860) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277145) (lf 891813891356016662) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p31708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a93cc421070d49de0278082883f107c20a84cea4eb120426752738aba0e42938c03f017549be3568524a4db014c929526b8c96169a934c2ab055e0c0a933c3cd0b51213e3e0884e9037215c40d85049093215442452658ad60f34931c5410b5507be04980da812b00fc04a81ef0171498629e85a6a4bf0a940da525d8b72189a8c5c63f2315490692085fca4b744ec3bf51f783ae0c0a3e9d1f70fa549660bc8563051606a292bc1790aca06a292ac56d236d494e1b5856108ee0e4a928c21d234d493e023814883ef07dc0f78302a49b45ac3ee524b90161e4a924c4bf084502f60fd84210179491e2948590a48b15bc36b85190c59490e8f48824a483146434544958d9e18842924493892612f424a518180e6460291fc65d0a9614923c4c3710f1148d61459234a47b488c029923b9056020c3aac80b0ea90aee2ba806707410ae615c82ef057548e629f86eb0b5548de34582490c0d48d60bc9230a4671cac316475f90961d7a918c55900b606a2917c65d0dce1b4a1cdc373073548b63c8922b90761dba141c06d073d09fe14182e704fd48a688d8160a2d301cc8b451b5824e13b42484695897212cc1a5872a8d1f1adc8da46078d2a142c34746038c0e1424301522785da0b943965225889a134421647a190861e823d2c7cf0f49488e2ab8590a443072c10742a1812602e214dc2a105360c0a90fc3470565487629080209f573eac3708faca437486c84a482d888210e468a418d8f8220b2017c177005e078c0c6521b8dc2426236ac09301791b4636885130da947b617191ed10b106de2bb81b6a433036c0e8809303fd485e1b884d107154856147886b0f6f214c3db52138d9e1b34158848ea4230a9c247520f812602ea906c14f0175482e04980d8a413060c0e88020a40f005429252058aca0e461b58390a1571b84855520386d6017c1c95201848a0c0a8ffc1810ae614928fec6290e9947ee17584cea3f319dc3398a42a3ef215c3a751f58c5220928f9d1e90fe51f6e3ed88550e99217e2208a088ff3217c42987f8a2531bdc89451f18a4a1c0433184cea3df159c2d351ed90ce1ee28f5c32d06b12146185835a8e871d0c428437d86d20df28f4c8550fb5479e0bb818c8e0f1bdc38351e38e02478a8f2c3690a5a0ee41be51e38cbe133a8f0c12709da05aa061c4ef06a21cb205fc0bf0012030a8efc43701d9477637f84eb0d921caa8edc32d233d476618b85d70e15475e27a835d102620543e547158dfe0d14273872b0ade0c7c26987150b72472a8eac4e723a1474e2e79128a3a31bfc1a2872ca39f11bc0aa51cd89aa1c528e5c6fd0e261c5432e85450a4947260bf803b0a9a09c40ce51c7808e0e1239bc74f0e6b001439b8734a38b16fc1fb43a380e20e8a8e1c6ff0d5a1cac25e8668a38313d439191bf90ca20321d1c373091615d41d151bd869e1cba8ddc541070546e6297818ca36f060415181b4a36b0d2c39451b38af246c60c081b2a35f191c06f51ad8c9e0f442d651ab84ee043a8d4c4f102e5469e0c0856d0365469600c80d8a3470934181415f8e96057a8d0c2450569467e186835ca33b06040da472f8dfe1cba8cdc37102fe01240105199845e05ca8cbc547083a0e2a41bc855106d372618d81729b8f37246e384cea32b153c02483868faf202c3eb51938c9e08e20d7c181035d1e2e42b878aa3230f448c7c56b230d02760a7809c8433086410983028fff20ec3ff518d813603621cec3730739461e1b9839ea3030dcc8c3477da3021df23a5c74b0ef9462e2dc8624a3131bfc0db85730aee1cba8c3c579073d46162bb81b4a30706040db518190ce20328bfc57522fb0dcc1d15163a2c613d28bdc3730af20e8a8bcc1810af206da8bbc4d1089a10923adc84b0eb520c64258830a2eb19743455173a2e635842f98bfea2e717bc2fd8bfaa2e31344212516f89a60c8c8b6c6fd0e2945ae42b87d2a2d315e40da51679062212c3ea5165a276203a3cfc85d0f3d1d2e3a5880d09e9458e42d880ea2c31354215515f8b8a18f23b9c7b110a61dd23a0c7410ee60552394c6ff0e5145763e98857104d456e0a5814f01b145663d8885310bd455e2b485a48b5f141c36745ad8b5a141c2d751558a26146431251538a0e14243125151a21a2182420c56f0d9d1d163a28840a2630c54898514f90ca21628a6c85b22830c448a0514b857a452617b8228a28f060c0c28302a28b0fcc26751438dfa0c942fd87168e131bdc38451418dee19d4384478d86561e3289fc7450ece03b289ec7c5227721743b95139a2560d623b4c7cb01da1d1e3a38768a26f1f143d7c85d0f5d44d61ba8377099d44ce05b819103fd44c62e8870aa25f0914896c1cf06420c0a895c85b0f891e3611f828e8f13152c1c4462b8f1218a642a878c81bf18a4288862a81bb037400880de90331f0c1ac47cd86b21d263a487cc8e671ccc40c85048f53210c3d447a790ce1e9a894c6390e1620fc42dc85d10b5449e03080d8a24b0cbc1ae912382c644863e1911f90ce1df288ec163223721b43c2c8150f0921964338864a2330d7488bc86510ce1f0a88ac4dd1635444e19691118616443e1ae80a70f96055c886c7470ef1442e0538157221303b4883c77310ba1d921b0c36117c602a45104361814e02c4539435f86c20b541af510586160552881c3f10845) (ReplayFast.packedGroup 6 0x2ca8aec37d22ba163a997c54d03394cb61228347056d4cae2598490a653141c8c35327824203fa992c54303354c8e23c83ad07254c868ce91b1033a1efc0cd531f8a9e067298ec3dd2637193c2d453198a9e066a98bc1f303350e7e033839ea58303cc046802d06d64b04946531580ce463a989c06707aa0222988c03d07b60222987c16d04754c3611180da8f6b088c0f7474f8ab206f40d342538e9e1d343c58629031e479c0d392b7061e094c0e583330f361ed4147442d80a206f49574427884e12dc2165183844e15cc8c14ff188f23fc2946c05d25194c2e33e85249fd711e47f55309848a09e2983c57723614c160668c42a607075c29250458a8a1bd241bc5110bf913fe2a987f30fee20dc414861509fe162a7f6d0451fd9212e2b7884aa603454c8f7463f8ace14f431f85a6a5ff110469a52fd8802479297dc53f0ad21b942d352f98ffe1f82978d25308ee4bc297bd1550dad4bd6269870ea5e714a431b858aa5e31f843ff84a8a5df15c48be52ed8fce1dc22c9c6290b254bae268842290a700c442952e985ca0af2909d213019d4b9e01e92e58a820e1a971c5690dd216aa96ec03901113fc623b8ff0a4971f849159280a47f0194044523d8ad21b949515223849603fa909c75f0e7147660328846a08b11e423d9044a3ab1fdc3ea459585920ae22c9c82509fb165427e8592a3a7019c1ce51b980ce20ea8c4c6d30d9a0d248a5c4ef02d50fce1f9809c9c07380470184cea2630d1c8a5510b8a7a18fc2d44867812e10548e2485d8aae0e4242ad24b24ad214e20191e4909b1bd432e86f2909745543664847843a15cc8d848438af20e8241dc56b074112562b78494907315dc90943b5876a48f2411c6f723a5208618a910a903f06048c4481d86e24b7240ac3b12445204e2b3883890170dc491f480982ee46e2403c6f723b11c5638a91d4831f05dc0c7439386d60e4a0d3c179034d1c7e37c871e8e4b1be439247218df21c8238ec6f90e391f3e37b91308e171bdc38547238df21c8a3c3c7cf0f0d1dee3e7877a8ed71f3c3b547bd902a1ef23e0c81510251cee3e0873a8e7f1f0439f475d8f821d723abc7c10ead1e76405879c8e7b202c39e4801901620023f1c80b0fc51d8640587608fdf210c3f7479790861e5a3b3c8430ecd1ec642987b08cb7217432d47bb90ba1eea3cdc85d0f351fb642e87ec8fcf219c3f347b390ce1eca121c83b0485201641d884c8f5b212c3d6479990961e623fbc84b0fed1cc642a87308cb7211c32d450590461412401c8210a091fae40f85048fd3207428244b1901212c23f3c80309611ef640384b08f77201425843ef8fd60fba3d6c7e707dd1e763f483ee85c71ef4171479b8f760b8a121c7ad048507363cd81cc8f331e640e6473b8f3a0732002c73b00091ce639c80048e631cc4002473d8e7a001239fc73f00094b862b8839aa4e70164939525780be495a15dc373057549b61d9926c85070dcc141402f8a6a00ba902c05f2409489e2739226a3c3052c8f051c586ea47128e6c6fd2399471e1b891c6a32f0dc48cb51bb86e246ea8dbc06f236d03fe0a680fe8cd31c0433441db8306076a393c6ff0e4d1cae37f872a8e5b1bfc39641b1830206c21fbc37507ed067e0bf819e833b05fc0ce419982fe06620cdc17f03350e161b8838487170dc41c545c38e06170a389c6fd0e251c4637e87108e1f1bf438743a186e60e82127c185049d11961bb8464832f05fc0cb416b829605aa38bc6fd0e2d4b7e18c8708870f0dc41c3438386e20e0a8c2c06f230947062ba91c0a4ab01bc92a51a780d6469a8eec34b23b9030e37f80c2a2f301cc8bc519586e246528a1c4d522854b7620c8386a5b70bdc17882b4a5b3280c508869d14194b5e08e8020a5ab18bc31252c38cba1b5a0d4c55902f24b0c0d4426984d20c0a0d9c0650302086c0d952318c62162a916c05b02f24a049169230a5a7019c8c34019803202e2968c571230d4b3e2dc85fca4f3151c93c512f847244b411d47bf868e44ba3bcc77905c620543df52cd80ca497a3cac7c10f294b2e1f98428852f0a5c18152c9a3ea163a963c4eb23794b162b785b90a494b0e8fa8590a30b06041589184a5831cd43ee41b5830206d40d982970431497e0c0925ea57f44f41ab528d86d64a32917c577054a48ba95ec1fb04754aee0bc8207034d4ae6038917ca56f05e40d452b586460c0a959c56f24b94ac60718080836f01bc0c082b1036d488e29586e1244545a60c09168a55f009c0415169854645a2956c06d22f9497e2bb925ea55701cc8bd418d8eae06342c75275831a1d5a243c48724e947061b9807109160e8242bc4db238120e632285a8905f215c41747b9909620e23b7c8670f720b8a3a9c76f10761d4a954c36704754a9e10b8302a54b0c8414052a38cba1b3294ad29524e54a8629e85b90c7e180294fc7570f821f941c7c36b071d4a7628c8626a5370c8c13c439f86e615ac1ea839e909f06048b446ab8d56213c3ca52998d7a0ae294bc6bd09250e261b88388a52b033c3af87dea527142431352918ad2169a947c4c5097e1232946c47907254a2e28586cca5130f6c9315287807e043a942c47b0d5549e61b8804324f14a0e2d885daa50303cc08d527f82ce03628d3c21b234d49f628a85170041492e92587e2a4d714f4935527b80a2)) (q (ReplayFast.packedGroup 6 0x49726f4cdef037e37a26fece11037237f270cce35037e37f26fccdf91c3206e47024df9837a06fc6fc4d799c6a06f47084d759af206ec6ba52c18c9615b4a355289829e052c10d80d69c6307ec05c41fd8a9207f40cd4deb827605046f593449c5315a49444deba91a051c714923f1bd63842714cdd307b638a26f5cdeb00b605e46e9808900c2019c6de8e2d0aca518ca2492791c6236741d692c0a91b051c01e9462a8cb01549405345828e38d40a394891bfa06ec708818100ca4d14a32548b8dd24a42a44c03b27dd521e325853d267152162b78626a7df07d49f754838a864c6aa40ca15016228ea315c62b23cd08d61148234a8ff05340a7818100e60082a3ec039017551ee11180dca8f301b41f340e184360382a3bc1b901012d0e5c080b11685365e92a856d098613240398d96a8eb138c0b154738a5206f42c740e1829e052c03580e0a3670c643854e7f8c9a130c25d84fb28e10f1e03991b2831b0f1c29781bf0319370626184c91b4701cc2bc91691b2f45f492f84909ae338240df8e7e9adb35c46b680e301ca361a6b6cd6d01ce368a6b8cd711b2e03a46e05471829605caa37c77b10c61c2aa36d11f103151762dc857305e60be429e945d0c7e47fc35882b6a8d714f42d454698d6a1232a33c50f004151262a3803d07b25122a32c141028e518e6e98e2988da38a29a2c14d029e0dc401e80209d2b297c0588a1a88e339449a28e3b08e250f474a53459c1238ec9a28ddea8c319f4334545d83025172a2fc12d0291517629e82f9099216e431f85250dd61ba4334545b805200946cd542d808a50b2a2cc5670c49515e24b888ca8ab146430254538e561892a28c0530725513e1b8837307c951362dc872ca897155436f8590a43b05340a7851f2439512620b8386a4fb05340a7927c8fb71f6c936544780a603a403f4bd5943602a45ea5445880e0f041be47d386fa1f4c0405443809e4a02a20c32f06b550fe2bc807326b950f61388198a87702c40ab4a678942128c5334a8789462a1a2f5c5df0bd61492a1cc37706e6123aa1bc35b286b1edc3e354338e0616fc2675431889e0e041f4542f89b61be43dd542d84ee067aa15c37106ea108aa14c5e90bba1492a13c6810d121492a12c5130a0e1a42a11c3e907c215ac8be54218bde10aaa0fd41b283b459427a41eb898a12fc24841e783d60b640f3541b862a029c0ab541989b6137457d541787760ee47945415a1823c341e390c6a09348dc13c502d86124f8a773cee7209206f4816419f8a9a067aa09c34f28231ad4a07c4eb0e55503630f9408a7eb1b249fa540b89ce50261a7872ca80f216c9cc5405a22e1c82a01c4d322d950062bb81b0a7ff118c07f53fd863e45b29fdc4b509214fe603581aea7ef183c9f953f5825a0ada9f9c33d09c61c8a9f8c7b104b54fbe2a4819aa75304049d453ed8cc611929f5c7ab041d4fa62a48198a7cf1adc39547ab8f0a1eaa9f2c2e104b54f8e0e581e8a7c3175c38351598cf645629efc61f0d1d4f763428712835706ac90f53db8bda178429253d986624ece26f93b2a7af19ac96f53d586621c829e9c3130cf61c229dbc4d3064a139c1a5916d0e561cb42f293b6a723138419e869b27224e629dfc325277d4f463078722a79f12fc21453cd8a8e0e229e5c4e327290d661ac93c9a2561c2a9e3c4c508514f1619293c389a61c4a8acc31322b21c220b2c33509c2045c34f8165051e4f063db8780a77f134c97b53bd8a960e1a9ddc57303614ee640d87dc90d71a74390886b0dc54ede2b791caa76b216c38453b38d361c829d8c54903394ebe2c2863ca75b171438553ab8e8a18ea9d4c66b04f94e9e0d1828ca74b040413f53a38d3a161437153858a164e1297bc5f122d90b8e2b792f6841708fc0d182e30f52082a9d0c33d223a1c829cfc575073545668ac825ca29b4534434539d8ce61c229cdc4ab08154e6633992de90d71d0c43553978d4e1c829cac3370fdf1a7439044098fde10229c9c10902b14e468a78720a6cb454c9b2538f8ada06c23f7c7ef0eed4e362ba92d2a71715340cc538987ee133a9c3c5450d1a4e1628c85fca707044434b82b6a70302c455b537f8a8606629bec0710739477e05580cd02c6477c9bdc7670f050a5e1a3829704514de62a193778076066a8dcc3d52371432629f854121914dd62b281a6a56b1a4434582452569460e0359182a6e71ea4171537186a21caa9b1c43926c54dbe273872aa6db01b4968536b8c8616a29b4c74d23d248128d7c201235d4a76289929ca6cf01040cd53658ace16a2933c54124cd4d8e1be9361a49a48129a7c54f269d4d160229344a6bf1984127535d8a9e0124990535b80860e129acc54f00920e2a9abc7c506b54d5607b8464a6a714642848690a563009402692b0a6a3011413b932ea69f01241c4418d804a154c0748635031a02029a6c40f099d4d2e10d81eea693081c3a7527f80d249fa40ec54107ae20729a3c0470f112076021881ca68b150c9a1c26f03394d06038918ea67f14ec1be41b58ad606d299ec64f07ae16a299dc3f10b854ce62b585a8a66f091415b429d8abe01440738207010247f40d341b587a20a0a0cbc197036a141c0ce819b04c207b410c8303053a06ba0cbc1f104d6065a99ac1ed06054cce01280e32663013493987db8fb601fa3acc7310eb2) (ReplayFast.packedGroup 6 0x536e195947ea9b30c345fe8bc50656535e89c8e02a9ab01b41f254d380d6497aa68c06b2339533e89e835ea99b0c341af87c5227651aca65d41b17bd09861308641296153261958c1aa98f0a8c29294c5803a036aa61c13d1bad53061248302a97f0dc41b983dea97b03340b154bb98b2033459654b98a16141c3694261a96208b4322864704c152de7e186e11f8d09860b983210dfe052c277835104c204f499a816aa96b52bc62254b39bd22e0aa58c0c302e552be0668b16a8f304ec1f35335a43251e4030921884c30c841309334a95b010c1c554ab8cc61492a54c0611bad44be8978cd6a94f0fa41ef806722f9529603281ae838f1d9c3cb80f1038e525604f818703fd44be186912f0b8a5252a4bc5c5292d4ace70592b3018544be897823a813302640ed512f86be1f1489d82390dfe0d3c0e7832128e244bc13094a3a92207faa50c2610605527e27783510e5d52763118524a9371b04292549983a64ceaa4bc30d292b4f241af5493884e524604f92e6a91f13840b1548d865e058aa3fc35b28e71f14a35d13b1bd1518e1a48302a8bb074c2e1545b865a0cac62e87bf19894c5e0209316a8a7045ca1ec4e102c150862628422a807173c38553f59bd234aa9f2c32b221d4f8689d941aa7a3506c60053a98f9e4e868a8941aa737149435d9397835a0ad29bfc2f703fd4dd60808154a6e307fc0e78238a6c7061c0f346bb8d621aec292535d815607a29a5c20f26931e9c3e1461d8c32187429251df8672477a9a2c43f26c521ae19b886a90af1be442b429387560a4a99fc55928e54a5602c92949b7b0cec9e845398aa636f20c7c539031d4cf61a593f4a6671354a10533189c64e82216c3c908594c8e2a0933ca633017499146fb80a24d2205ec0430179196e37d865a848705f412141cd82f6073239dc17b0e751e660bd87988f5b0db43d643ef86da0fba3cec36d0f394c5618a943a9d0b138c7424e55866e3952702c3231c094b9e18c8156a59301ac9a54037806e4cfa962c05f26e9432629e90c8a4cf15ac93352c1862e4f82935c56d24d542ae36f90aaa513152c6e0526f86e651fa92ec0492631494618f9402a4830f6c973484380e6210a918c34523a24b143955207867a447c43284e31d0a058434b8111092145ee21a84f4a2c74f940f2514b86b644f4a1d4e9990c61d248ed4e85867a1c82734c3192276216c0aa93a925bd395626f93969ca3139c1a5872a9c77134422884fa9c6b0c241ab4e31849244b2716c245024a0b0470482279bae089c0614e258c3e030a70fc16326f603ba70cd1bf0e41382e27793709c1304941a482b29c0b1a143884e03861a4e72700c345198d37fe35a86ee9bf302a407687630eca447c3f6939b02c537be2fd91cc9bd302a40ab4de38d6649ba6efc35109de030c395861b24dd375e1a8914a883b104c20e84ce852700ac296855701060ed43a691e909365142148c29305ba0a420b4c169069e03726e1c0290a5e0ed23a7c0510e9d3706023838a9b7b14a49184db387b64c526d5c0650aee4d726cdc5b90ae218926cbc545248135c626182f30e59063e12b818e91b34b240d347db9d1e00fc70544718276124220dc14d029e236446d80208547005c9034235a2c61c2a0fec04103f9038674782a31ae203846fc84710836182407081f527de001c32582fd05e6456c11a447181c2192c29e8deb0ad2522c2d38dfd0dca4fbc0228d9a8837192c26182f3083616e42b39452883703846b8853d1c3e38240dc81f51b4a11c2070cdb31b56106c0708d971c75106e6d58db30a7a192c6e040e19b6636ac7348deb2582106c26680e10976130c2648dc7074a35c46de945b0fb536ae2b68847043a005c037945d03611f6e0268dab1d32038c3ed4dbda7de01146d2800724a2377c2368e509b6714f4325856d0b4e4b040708d711b66522c6de8073109e1af48be4dbd874a37ac20d8dbc9b67130c2b684c91b6601cc427917d025a12426d9ce710a7a192c2b685a71ae203849608deb0db2373402983a502964ccc20d8db31b7a4bc41b391a8883707ec70580bf0086106c1f04dbd9b7a38b49998d9c9b83522c71d4da580924fba6cdcdeb05d60be46fe827d03ea4dfa151ce8f054615240fa8e45287a4fbc02480451b36378c2358dd69b3711b42378e5485470a8c6b8cdeb1b250a8e7228deb1aea0a8c6f48d9b1b82001c0358dc31ae2038c7058da49ae339146f58d75054637a46cd8dc100e6398c1d9806b1b86381401493311ae237463208dee9b8339146f58d75054637a46cd8e050052013c26184c924be3a142488dc11ba21d3403f83a50766210c7314dd1a3d249b48bd8e629b8339146f58d75054637a46cd92891b86038c0738da51cee36ee0fd841b017d0a8e0a684c30992052c0379185054645a424681329b3706fc6f58d751c8a37fc1e48dd1000e010c4238d9b1ae236ec6e08e009b774ccc9448dba9ba3013c0df8deb1aea39146ff8e191ba2009c1b883c9030213340a684c3097613240a7947f0042380c03585571b864a343f2875700fe038c7058d9a9c33151c1b8804728fe4f341c5841707cd37fe0df8dff08da050c6e84d7d9c3235f26bccd791af937f66fe8d7c9c17053c7184e099c3e06e47044df99c1606e47124d759bf235d46c44e118d920af26e1cdc3037e36ea6f7c573043a))) (q (q (ReplayFast.packedGroup 6 0x1bfca9181cf06420c34a6f8cbf12ae2564653814b018610fc89686090c46188412488232252149465685c5032607fc05b80b50446048c01054e9811e1bfc101830d06ba1f14a748172aa5712cc9e754e9a2760c349ba808f069e1bfc0a5912d0492544caa380c30c461884a74551389de0d3ca048e0b0c46088c8f086d2a46708b40474203a8e21efa047c2392466080c047830d2a560cc41ae87c5227654fc198830d06ba1f0c88f8b970f8a44ecaa0830d06620d743e18865048a0d247048125056e1a5c2bb872109ae544c0b5552b98ba476c681c7c522764f42047c62f24660c346818c5d0662023a681cd03040552f638181d3060552c619081930d0e09ea681c32d06420914a584287a23e1e9c143876e972f138ca5e4203840654ea378c5a30de1080e0b98203299218bc186808e8407476c3e2913b061a4dd48ed87c510b6080c06283212466350c9eb827d04fe0bbc0c391e11962476c3e487970f8a44ec3e188651caa2e5c97381a301c60702101d4c90c5e0c34101808f86ba0c840ee87c52a5244ec42d92e71bd24b7c385808f0a6254aa101c30d23b61f1489d937523b61f243cb87c510b61f0c43283212466080c9eb94f304fa09fc17781872a8a55246588e55172e068c6815549a3c2049c0a4954380c20222681cd032a862e5aaa2ccc51a1a2e8c0d1954380f60702101d1db0f8a216c3e188650642532418687050dee094411395430b464f5c13e86f1047a1a5c38f876f040632c43d9828caa87476ca64830d1f62059c9fc900720c2550c1019528aa871f1442d87c310ca42a438f864505161c2485186db198154563d48210a9630c34aa1835ca5274a4c62b5349a57e05523a0c7410f8948ce11c94b10c1248cc0b982451c1204940d08dd7018a311419682112692476a919d4c92a720c849198245230548ce0b994b12a2a48cc622551586a20c8437f814b228e52c4277861b0c2e03144d4816b23c251e4091811d298e0924aa295470a49531e190830304f20644904523386a21bfc0a594c90c36185c304830d246647841ae94918642451c3e187c50f4e44ec10781c906060924a6394912a2948cea64830d10320d4419086ff0296451c27794c90c36185c30487a7041e072418182492a8a48cc34b95490a4a552e343859d0de955264ac951f11e1551e0c9868704fd5516124861b0da6382aaa1ce690f8944fe89f8782aa83506c55a553fa8362ebaa9ed41b178954eea649539861a54de1ae95338f8a44eca995535a3820522a99d41b17d554c608b84e12a5f0d5ca96d12102c1547e3d987a70346547aa95c5b50e7620d42ed55298f8a1f0c37b8e69047a1dbaa93c2e104060a32a92c33902c5548e0a682472259548618c826102a90a5610482e10529540606a9500a9e70644086827ea66b033419c948ea30705cc1a586ff0296382409283031bae074403580da8d8f089c66b4261a2a24b7a113c261190a350c8c182270d8e4cd40b9502da05a53663d08776a66b53cc99a94c9061a0d743e2913b28365362a8fd3a705c20822a8ecde91a29546e6f48cacaa3337a461e533586a2052c37f8321228e53cc0618e0b0c2e186c32286410c8e4cd4124865d060607b413d53358da6478419094c703264cd2a8bc6d3298e4782a79c5a30dea53cc1908232a9e7382c35a80c30c360d44a7986870c2e0a8c8be85a309de052c37f9147298a202c0b5813b07c9545619085ed032607faa62c0c30c36185c6ef82a329891b1e0b982451c120d2c09282b70d8e375ca89c06b2361459e345827c8d1f459c2ed4227844e1a3c8c1822d29b25446a67941aaa1f1f141af42279a8609846428173048a38240928226a583187ca58468fa306350c13092c10c3e389434794df2a1b0c3489c52c1845a187c2d1830d0dea19ac960950d0ca21714383550d889e3452960d2c117d5542e0888148a5270334595520f8a0e4a4a8c1d20f0471207e8c1881f00de05aaa84c06f2361541e1228e68aa0b0dfca5342fd85ee0ba417e9302aa070364114550181a60082a7fd3e10efd53f61248668a9cb1684a72520f9a863214130920ea9f70924a7cc27b04fa01140cd54f786560d72489c91112261492a7ace2d02e5483e907823aa9e7092433f91c2a9e30c841a786ff29ce378c17c817f04f553be4d48de2a41f483ca5852c78d6a4b1aa76d12b06bd53aea53912f07154b5e1238020a41f483c0e78321069e53ac286850f0bf2064c0ff8223016e02d40b984ef02d64b5c091c4ef024605aaa75c6210c460d3c37f947129d326a4a7354e58d0e1bc2907c621069e088c90785fd03ea151413f817328f313bca72520f9352073c190947929d2064c29f81ff241e09faa74c6210c460d3c37f947129cd51e6111845928f205caa73c321225a451c1248524a8f30d3c2778e0b02d60e8ca3c520f82e600fc1a784ef241e539609a816a84c3098466b428784120a1c0ae54e3a9c61dc2a37c31728de506aa71d11f02c5525e18b85d70e162184886943a84c3525c130549b8d8e526aa66c303039207a2897d4a7000e00f48be83e68e8f1d1c3e542619a8632148978261299a08caa70c1d504511b061a786ff0d8e1b0498154cd8c3e0c34a0480c3096612fc16094df06ae1f1489d94cd089e52442145303a28e4c0c18154df865e0cac57354dd80824c92a64c32d2991) (ReplayFast.packedGroup 6 0xcc4894835f0f861f143e487c7223e21943d9913b0f2e1d0c185951b2966546489c8e550d3a068c7168b97274e1c7c14880cb047a05f407a82410c22184c08c876d2a920a0433586e30afe206c6f4898caa93061c0e080e302ad551ea9d83231bdd080e0478203020254a61858331269144a6080835f0f8a44ec8824203aa761bf489482032a760c8c894824504fa1a2434086fd2a5154e692d8b96a25344a4a9d83230dfa023ca38835f0f8a1f1c89d8743045a37bc0b9834d225a54e413f866b2a264e8caa2c30b2a354e8e1859139274652caa9cc32303224fbc1338710aa4f44f48f554f1aa4e1c7aa77cd2929970c2ca3f5129a2520d7c3e2913b26ff0c2c0ab5375958a068c5505129aa76023c11c809f0be20b646588c4506be061c3e487972252038c5c681a3038144a63e1833122522e32716c7c522761f0c19894b31c5a44e29b1c5df26754ace3048650903f1dc4a0d42d986424dfc13c4099a94a4182047c09905b254ec04792b318020c241918685059e029c40f87c526c63314122827d04f64dd40c387770f42079416f835ca6c70b3c34292b31802207c3e2830929ed207e0538309064644ec3cf94cb26ea4d8a047c09905b254ec959808f103e53bc1018cc4a9df1a148a18d2b298b0c2ca6d52b386461a141678e050e2612cc26a9409256651e695086f4a5671a141918713096650241a7872b0c42188c70282cf0bee26a4a7851bd856e04940b94d558b460f9a34ac62323790b6604c82cf011e4acc12282d90d0a0c8c13e81010d2a3174185832d26911a5635b86950e250b666b48c5b06964cf435b832d1aaa0adc15a812503422cbc06693350f06447c3d487c304120b641ae52b3a9920264a9d92b318ba54e41858685228651fc69552b3aa7602647029479256605caa26c27f04fa1524177944d0c0151e6a9d80990d0a0c8c38984bb1c0a0b3c047881f0bd253bc0b98e0b06a251e43569147298953be70285dd0bd21a141918713096609fc13e817f05de53bc3954ddf8186185c6ef553b811e3502a9bc72909d61b4a68fc4391a3d54ce16c8208a8e71a5c3974e319f624fe483044ada23e0334112c287095a058a04cc08f103e0264718824528e60d1c6a08323040608946008d630616029ca0d94710eee0c0c3d081c903d217142e991cd1a5508961608245064605cc1a3814b024a382418182251bad547e185832d28fd54762709124a9bf316459693351aa5516e89a91ca9c630264718823aa6bb174c9ae4e318642023c40f947329be37bca388e31061634aca2d947eaa270c2c65f94db1a4d537e047881f28e635a4718c34f02e651c4718951297f7506c5fd54cb89aa532a9b1c71704fe17149b15473813208e29fad47306bd4f4605491089a070d743e2913b2a390266047881f1a0609141608099258235a41918173029608647044d03811e4f4411693f5198a30041958d031c694fd61168e2529be547a9e8c08f2992547ca64808f06424fd404793d102e5460e17881fe903f1bfc37e8d688133207c12291832a661bf4191953b02e60d2c0a5812501860c0c6eb8617013154ce8c1808f103e09141859536a307207c122832123061bf42f895330e21460e190808f103e09148c18d68aa773174a9cd113180154de6b48c5b17fe4cf419681cb1aaa0d743e1911f0f4e4cd459781251c12375c0d080c5041154ce34086892a5305cc0a581251c120d2418182b70aee074c15191b0903f32c440f808f065608b46a0832329ae4b046008d2b22970c2c8a5551f90a2350419194d72a2f1f1489d94cb861637a4a6554d78bde47329fad3f506164afa9e8c6ff0642052c1a880c31c16451c30b861b1a8217c438886810d12545a40fd4c9011e207c661832306160d743e2913b2836546c5e285f32399207e047881f06be1f1489d947102e6535c9e854f5861637a2a6bce4701860d4430b861b0c82350419191cd0e22451c05f94271ee602a44c7481f811e51c40b9832106be1f1489d881f27eb35a42f891cd06164fd240fce4706a213bc06191470c2e186c40f864120c2071c38894919352509a0e3cba10346316a047c08f038e0b3c69f93e5861a0cc4a6b51399bd234a2894d51f0d3a34fa716c69d2a3d071e716808f059e08ec1908239039e51c416081c70dfe0d3c18182492a2605ca716d129045a023c6a1817301860d4437f814b061a0b04a6483570c12185c30d813d1bae0314a488c4481a304cc0a4408f81a20c34a9493e501a244e404794f52a6654dc71693a91ac554de9d48b2aaa670c341979536a9eb53d46005529866254da9f2d139061a4f940688beaa7cb4f949d48cbea9e7460424954e982560e5c24953ada4523a129c1ce8527060582919c4b5098a10aa89cd13901a20cc4a9c513981a2023c96094cf27a144a6a99835e9a1b04ec6eb81728ec3061496b412386564afa068c123011e05cc186833106ba1f141908e69061a2e34198835d0f8a216c9eb94f30f921e5c89d81cf064207741008185048e54a4973870b0b6a027c05085c503fe07340c387611352056c10095011f62038c06880570381089e19891388247023c9198123038f358c3828251044e343421f81cf06422e8c2c3807b061a0d7c3e287c9038e216c9d64ca7880e42024abc70b104745449734123a4661c141288227011e53a4a7a832b069e)) (q (ReplayFast.packedGroup 6 0x3a12ab3c315014e072ca0d81e9a9b207a2ab2c33106b953c619988650f6653c43b7556383960792ab0c5a30de9557e0e583150df21dbc40f555d86160cc488753f9a7f24e8aaa3c007054154e689592deaa67100401b54df89da04c40b554bb8aea1b3a9fcc16d27f152c6199833b19894fe69b18c4527f22c5c1a281cb019a083c40f53eb8b8a4732107c339223e1e9c0b1820f09ae4faa9fcd363188a37e40e58315014e506c3b88777223e1e9c3b387a103ca4fe455094b5041206e407553f9819a2e5c10480eb03722e8a9b1c06b17d54a4e2bb86cea27319ac13047378e6e020a130c261283512b62568770a15353640f250958ef652ea79cc0a72a913b06a9c941a9bf30ce419d8b309b3b029c6004d5f814e2ad2694c61b0e51316630b9362958b03a476049d7aa7a331457389d58ee20cec4e1d11f172d256688380f0905306e47b146e388de1b8a14ac831105104a609481aa82bb1bf470580c309de15bca2d406ba7460b2c115816d171a01ac0ae892d06420d141188def052a2564aaa89d516562c344e18b2c93ab05741a2806b064237bc118892d052a2564aaa89d5019a32c48ee8d3d13ae161406e8459105a3eea4ebcd292aba537a4eacc5718b230f44e1c58508720374a5a84591f750a560ae834504622c5c142912900d624b414a9555138603340d1913893870c846f78c5718b230f42c2843908b24252496c3210d1217dc388429580d60c8434294112a661c4c0c284b32abe24bc4e180cd0346045c14a415d971a2b141b1806b064237bc11886fd12b205745968b2b15ce2c340548585048a357c94985a7173a15a415a415d80d60c846f78ac504620d8c4968339019a25646ce89d5198a275c6b18d2b048a10e40548df901da17143b1871127fa447c25d815d266a52f40888d57284e1b2c15b4d9d86722e5c3bf913b197e38b4122806b064237bc37e8d270152054c080827904fa064c0f681f30d02367495a4959aa66061412289592abd24b603583211bde1bf4496892f18ba306c62b8c3d2abe09140548c590b0a4eb46af856d2961357e7c78e8703ed2e762b685a6958b2e741188b31158a2cac3078aa1050a42a49dd9546973b0a141188b9d050a55840c081b127f206bc28a856d0022001c03583211bde08c46af955f017631746b18d2b1ace02a406685851e7155866af8c5d04620a14aa3553386421a1470281f504f5357e03583211bde0cd41188d5f019a2e5c0d1877f0f064dd489d87a91a4e54cc6f44d5f89c601ac1908def125a24bc62b8c3d0152557c6af858510d63dcc33581fb0e21557e19086851c0a17dc2f281f504f6092437a85250ad21bba9d6c4e3067a091415a95130d2e04449d6555d815210e489f55178ad2545c3674d5f866a357c62c81a326e9556e21c8df8aab302a40a95557863237a2aa6c8630e114f5e13c954d0ef6218c9eb554d820254ee18c815480d701ac9d1551988c21abc33f94fc973f2e7c55055158276124a035c36300d5530e09b827c811f030c11194c280d7023c0358cd69983330434d8cba80d708ac0355513848a0acaa54c0632951255e18c8956a9df098497354bb90c61c1aa58c5a725270c84a5d527d8d1609ea896c1112a292e7e5cf8ba31afb1a74998457f8afe3be2035c06b011e0d9c66b406ba74608c48968181296209145c6951924fa0adc2bb91b1002e01ac0328245064235f494985a72977064c29f827aa52735f412283212a261b94a5e827b03e63736a778dcc9afb09141908d7d297a544c7d89293297616148515513848a544a6becd7d03e63ec4a77cd9301c636da93ed12d2962091403791b1064204d413c819103da49f4a63ce47060552c689693f92a3252d47d8512da74608c46a095192a9a2e34a58824505660ad41908129023e04b409d813504fa09e432e8193032207b489686ff2aaa35e4181512d8d9a145493e8e47225952c612282b50d2e0c84a6394b1158a317419e84e329dd52c612282b50d7a52c4a63869705660c8409d813504fa09e4372817f1af252f4a9d86baaaab169c8f785690e51554e0808278a8e7068c83047818ad21b3a14ac33502ba1e0c3c087a90f6e084414a860928e555462c1863a997f32fc60d554f88ca133aaa6cb8d188a41840d18cb0aa934b9c88380eaa39f473c96f5547a0c2068c65f522989c20cf472a8117245132fe65f8ae7198a551619c8e2c973b2d3c5ce8b6915422e8c1998e2caa77275c4e1833b09be53baa8cc16d2745545e28585a684cb0994181551582020522a89d4b10d7553be3908e6910d1531e12286b705694fae304872ca2bf15ec8af53a3811e335a9bac0cd172e183ca8a8782a27303747d2512d86420c0ca63810d241144a69dd94010e51446e03293069dd701948ce409981323c02047c355011d38b63078b9722364fca681c6b71c1526361a6912c90371af409882b68edb1014385471fa80245e40d7806f092515fe77581bb1e51071e0e38cc285230c3438442418c1e4faa065c7b310ca3a149ba828c811f032c11d80cb011e54ec101830b0662545c1ae42038646535a065d53b01961a148a1808f06160cc468140f58be23812065d53b0646023c19882030582032c6f7835f29de544c3e287c90f8e44ec3a287432a8a4e8c33587110b8a20b49d7830b2965032e101953b011e551c11682c10646) (q (ReplayFast.packedGroup 6 0x1f0c3e2876f22761ebc0e494b325ce096c2f99494838f01ac0658cbf047205cc0a5866b038e330437f80c31c16451c30b86410c8e191430d86970cba202c6a087190d8e0c4c3db8c9f29920d5c3e2913b2926546a3dbc313047e24bc19993a70f6e1f1c1ab8cd6925f1bdc4978c250a4a53241ab854d0f861f143b7913b0392528a363c06b18ce304c36381a318ea415c82c83b920a533066a0806b16620c4c5fd94b119812fee61294c917f52cc664b8c6d06622cc20e3cd2b038e4182695c32900d62cc41898bfb198351cc4898c9e997f50040d8856d0a26141c379868c97f7244c6124b3198da2cbe1868913aa720d5a3b9c0a911e1032e115816d0195082e3b9825c81970d8c0658b8d039208c4335820b225221ae6228cb101ba068ca578fa4841701ac43586f7197e244c6fc81a3165e2b545988b2b0626183c1054b2f8dee03346608209062608fc9b949138dee304c62e8313047e0cdc8f692de81970d8c1188913165e07fc5c685450b8a01ac07080cb0dfe0c0c3308692819701ac4358cbf17f606bca3980ca998301ac64b95451921032e3358c1318ba391c11f833725be0c0c830885926be03e4803828b01952fee035801326be531a597c66b00d6027c5978b5b17f62e82597cc451a822cbc894809f0cd601aca398c6717f70c4c973877b2a992cbe04f866b29de21aa489c06b03e64cbc01d80090016001c06b935f1c8e3734181486b98b635a419d886a91e30c6484a92e690d7316c0e38d69165e4dd46b0484580824cba3b5c6490de51a2600d800d017518fe020803f04f1125624a8cc11989125624a8d670d3e355a24ac69d0d4e354a21fd5690f85085e7b58efb01c63ea20b2c621293903462b9862480d74e8c165806a812b482c036806107c501ae9fc83412b1e0c8c37e806b012a0344122884527fa1c4c34481650432544c15a81350d82003cac141658b8a130c0708d710e5623bc478862129350346ac78323012a05b4ad0806b01a2061411e82f70492085c0b287132b4612cc26a91d1289a1164950810d232e1bd41f4843f243634fa0b2d3f90682563c10b806b0d0a1a24aaa849517f64fe4ac782170d0a1a2431f81650c4652420b2d3f906824744ac484eb04520314658806b02ca4fe4a7f958c82cb2f145fe816517e918fe1a0851b0a221884a9b9230892b1a1405f81870bc6509c31195890ed5085e9fc958f06820c8c702871127fa1a2425991d10e5626a424a40d1a7f2563c19180950dfa2114389806b2b1e1bf419193f90682025442293fd0c7e05b434286810d1221ac8a383030432085c10a91d10e5213ac36989130016001c08680d097f72a845968b2b1abe16147b649138aea18fcac18135021601d4a70486b8b8a130c0708d710e5623bc4788494908b0d0425984bb254e47420c3c01d001e02e204ad3f90682563c19186fd00d602541228845030e30045d18d9d062a506c3bb87a110d6171407094cc90d701acad0958f064647346008d9d1ac634ac2e98f6e830f01ac9fc958f0dfa0c8c1a08095108a09140b695a1030e53e434086891226178c5fd80a710d52fee9fc83412b1e0c8c03586fd108a3dca5cfc4e3067a0582489d5710c0236dc8fb418780d6563c1918187239a55c20c3d58f064647340c3486b956a244c0d693ac908b09149b3810d026a02e490f82b7029e0754934418780d6563c04a81872b424fe405f8323048a18fc1a086fd0e224ff434084bb0432544c15a8135025a09e4366923d24ba15d41f28459087e3d142368f76812b350cac7832302da061c9b184d50e2619ac8e6870500d621ac053958f02da061c191809526c647347b993f91b7607f484d903f01ce3ec4acb8b9e812b350c0c3816d2b1e0c8c382806b26c613548e687130cd621ac05380951ee51dae1149547241518fe0a0959e812b01ac0b695a12b1e061c8b980c526c60c8c8e685c50bea4fe41a086fd1b76108404a82f728ea08a43048d9b0c7e0f7c21f80f10eca1dac89d88450c722feaa3ac84f173a0f7c91f843f1e3d48fe01c923ea2e703ac3b18765223e44ecaa087db867a51d204ad367012a1f6c181486ba2e62ad45e28b4517fa138c2c2886aa6c701ac05f95711ee5061e035958f06461a1438984d52ae202fc70285c526c63dc4ad2818704fe04348cb846b1ecd56960f387a3221a506aad1c141291209fa416c82d1a79568611793f8887f34f421f8cf8ab3f560c01d8278806f0e9401b558d866a5024275958cab3b144c2d354e18a2a15bca708020ab37052c37f92a7018556661ca83e6a74b19ac9d255978372086c83055958d2e1bc2ac9d5552b23150c29f827eab1f4e8c6a0806b27f255ee117957aab1b514c699557baaf62faaac5c35b222e4e52ac4d4090e5213ac2bb86d2ab0f4464391558589d61cba88ed3f3067a138c88e558384f255b40cd558180c2482aabfc5490bfd55f612286870cfe4e6a8fbc70323ed55ee9d48d3caaf30cdc2718e8505120582a60c701298155de01f804104fd55d65a2826117412e7e5cf8b68aae70c8c9ee5571814e02a45ef556f8cba16bc345498f88c6133a40dc3491035262e4c5898f00414d9eab6936704f14e0e271833d223e21949c153e786964f9aab6c2790a9a09f2a31c24528c509060668241172d53e613d854929f155ae03b80eea6f74dec075556990ca) (ReplayFast.packedGroup 6 0x147c28a86d29c63069492d8bae9c5b004c003810e9bdf0cc488c93b2998302c42e98cc0855b052c156816a9ac712ec6b180e084b7042412d81a49ba719dc1054d439b7a453ca014d2ba29e1c2a693c2ab0431315e3a791fd08591a362a6868c987b19cc33b8c9481af4a1c06b8524855b0c0c07cc2ad01f12e5e7c880e31f891e36195878c971b01a48d2813284230024695408f8012001c06c40798a86555201fc03f00f22e340478238839344d4a5584ce80f301e41088172823b0ce4066955a81af0a8c00e80d680f3072401f816d047238c403c408f811e05ca03cc06b00f20c9408e4b8d86ce0842416c24f060508460e4816d045603740e48211261620b2596c5f70d061c42416d4b508b220b47d44b2ba7164fa438740f981f21996332824e838f0cd40e34b0d86224e4a4ebc18916e1270e2a286928f33045c3cc403f807e350a120c331299500fe0358c85007e275c0d2403f839208ac0e4816d04224c2c595803f0482311421c8b8d0c1e0cec7168b2d062237a42c293ab0eed0aa605489591bd109065cb8b0c807f072418e816d04222cac1688241067e00fa120cb2b03920c740b682112616374c16882411bdd00fe9858dd31386042437e806b1c8a3dcc01f82a8972f551461e4b2b839208449858d27062237a43b8911f0456315c19d8b9702da2caa7e7c1470de53d060dd8f189bdf37bc08489c3171a0c440d2820b0eea19ac3d8871104b207ec0dc86f5271e3d826e9c1a513861dc43bb911f0ece03c421c9269187a2e5c58642a99bde2e3415489c31e810aa66e980770dfa07cc0fb8fcf03723f44154814893870694054877124d230f44e18b0ca75b0cec5cb403f83ee00fc125810e8393072411d8beb171a01ac0c48211063e4e8c954903ea7474e2c9f48710a6eb08fc1055373860e0c245dd535f8d5e4d7a9b3c6af08c212329b1c6af0d724f6a9afc6b90bd547c62ba91f0a667072c187879a95cf0c4c383424185c208fc573824118354c7e42d9402a6170c946f752db864a19f438952c3a24253da95ac5490bf9082e188820aa54f152c95a420b84160692950c0b503fd4a1e00d801501ad05761a886ff0296451c8b685e502b949a661e83391619316e18c8c5aa4630cc4ac352158de64b0c37a51ed8a2e14743125173847e414a8b1d13b0349456689e81a490d744ec435514d8d7a1bca105c109041544de06d816aa253092c15b50958ab24ada829c6f90d3a53c27d2c5ef0e1d3316195833119893b0688f88650fb64fcc0628ec08ed31da41af4efb86e20dd40c393329ac313546b04ec18c1208a2718c0c31bf3088c6cec1251bad366e32e86ce9ac717149fe4d618bea1a0c387469989aa473438985e30bea4c2a120c3390481196e34c865b10d23a1212ec1090cee09726afc56b0a4934ae00380da99870d24a6f4019807e00649434cc1a7c65364a1d4cbf8cba50943674bfba2422eba435c7c52ac920d61968e348f330cdc35392151ca91cee08181070e7d19e62a1819c8ce3084c96d42118ce23502106c21105be0832338c1c5039116d635e812d25320f1c24941c5834a1dec43193d2819718cc38540998c961bca03ccb8d1a8232c40658305013207140358327039208fc37b81dd0402335c19594f70f861f143e4876f2276216c3cb817b2aae055497392df0e16040c08380a10ce219e42da873b0f3220d42ed89a700f11e36a1b878c8ef300ec0a4457d8a7e1a4a04ccd41019601ac0e28327060a07c42be8099193e53241ab87c52276216c3a0c155207e095c96f409981960c140e2817305ca01ac19382390afa07c417682eb05ce07dc7b9903f0132068c0dd87412146191406140999c62038c04c474198ba30945fd833706ae095c3a0457d80d631b46338c132992068c43541c586ca032a0d2c3110ef101e63f487390afa069403c81c4992304248ac4c5baaae4544a014baf866a514a5a7c67304c12cc6903877095ab45349e540cb9a82032c56a411d869a566c0618e0b044619946eb811d049d2b560358c850cf642b24ebd13b0f8a0d7c66b492f837e428a435c06b18da0c341ab87c51c62026489d80e325cd1ebe1ab87c522761de60848154851f012498f425b8eea1ec412c41c7822e138414793c102c1032e33580cb2aea032c335806b038e319c5e28cc32a7a0c4c0c480a70eee1dd43d087b122c5071e03580cb2716071c335886b02e61de464a8bff19ca08fc0c4830f06560d5c89b825a8ef319ac3bc8313047e1ebc5e794ed25bd1de60358b311c4a1de2435c66b045e1de4abd8bff0f6f062481f47af83121ebca0d477980d632546488bbb014e174447841c781961de40e382328ef301ac5ad8b45169e2e845b4823f03960c5ca0d83330dee1de20e3c363038e44a40b6886a838f05b40e341c980d632120e3c0cb00d6071c65f81c9047e1edc5ff8c5b1ad237e4aaf47b7847e19aca398313175e54fc0c487afa7e21dd20e4c06b18262b545dd8c971bf23b020e3c9d71835032e335806b019605cc0e381c916b62dc45d08b6906261b1e1958912839301ac1a681cf0296391c181866126be03e40058013200e4cbc81f86c720c2072465846c7869a213c10d919d0aee424c8f090af08fe34ca0e4c28b037642bc85186e50a7e1a320e3c0cb0cd601ac11c81c716b62dc45d08b69062653241ab86f7047e))))) (q (q (q (ReplayFast.packedGroup 6 0xe940444e4b9c960edc1d48e609c9739241d68e4a8e770e94ad590290e7556be0a38e36ab5b132c25c8da5255e10a2ad5c3c92b5355fc74455a78db21b6c715868d1cad563e2d886310bb51cee39d83a5269e360239dc3bd2b1d141639d8504ab1f55fc1df8d8b074a40a2abfc17f0a86357aa9ac7030dfe15c43238624a5fb00ac97e54cd8e061c041b994cca9771c0437f94ba8d1b1c0437e868ca8ef1b8472b4e6f9cda1b6c73741538ef6054a27ec74d0eaa47a4415920309fa11d436c86d08d1b09c434654458e021bfc36686cf08ea0a1442ac8552405357e381870106e6357a36ac04103e61b52991c64d2645491e38184cb0602130425c8e591c920dcc8f851af804a009c6cc51ab809246aa719c5510dfe18bc9918e390c6218dc71e8e330ade390c36f9247104a18a48d781a6a7bb00942949444a6d3101c1be53238e061bf40fa957ea63714a4318858ca5634ac46c083b31c914ac61d483bf1b094a7e1d883bd1c91479e381870102fe0dc42a785248a5714b42958e56a15b4d3c22693589dfb019477e4db38ab2164246cc55911b1215e3078856908b1104066877c8fbf0cbc26e91d6846b0c5c2e882348efb13743be475f89ba08d2397c3470e5d1d7619184d327b90e3e3e282a1a276216c8e7416784e22112067c167071e3c5a034c069019e011c01e86e90ad24c8c1d2953505420ecc1e290d485433c7c1d68f16819f01a40038569074a033c8c3811b823643541db90b6819f56342b483a5263501a6ac68569074a16a406780690c9e0a821c7c3bf216d0a861508f0d076e3c7a150c3c5077e43020b3c3a907663c32067d58d0ad201a4067931d02370e341d695a6819f01a4ac68569019e42dc1db931d2b4d033e2b483a525a502f61f8842880d30e94ac683888003563437485692b1e00040348f011b66424c1d695a880d315a41e280bc80070a14314925680031ba4ac780011e02563437290ad07b6059a000d58f0dd215a40349007009e00047b98025000601fc07480bda646426a001c6e900d2401c3ae909308f2013c94f40018dd201a4803875d212611e4027958f017a479c7d8838f0fbe1f843f2875f24561d5c03f80010006033c08d82a104020a14a009060a3cf02f4374958f00d2401c3ae909308f2013c15091a720c10a8690187e50eae4ac4957903e817b1ba4ac7881d2136010c03490070eba424c23c86e5215a039c7d891a70126418405e9203214e1f74298878b255e0a8481f81dd005206e48f3475d8dd25634ac78069079a01dc927838882cf11bc1c480471fb501a6ac786e900d2424c1e691c080d31ba48c290612b1e1ba42b4936900d21f94902406980a61d740348fb12646426c07381671ee656ac958c02928ed4abe0f9925c82cf039c01292b1011a06e481f925d1b4a07748538405016501a6034875d02ce4abc0dc903f264649746d2909b03ba07cc8538f73080a03a401280b301160362957c053255e04d47ed55aba07e53760f994dcab534c7484d52038aca480aad3d0c107524352ad2c46b21c1563e37486e52b1d568e1869348a80b0cc426f94052935568689d953aa71f136c9c793d4a29f453c9ea559f85ca0b9c8e08843056546fe26e84f5237e3a12ac7d58f2111566e25e84faab2f536496e558d8dd21b94ac6958f88d642b2ac6c5410dd24222a59c4db2965561e23590f0aaf7134492484faaaeb0c7c388557185a25582ab4d53b24b60582a55c4db061a52aa9e4c30d0ba24f2471a555f863e535aaadc34f0e51553e2b5839aaa9b0c1c6f755478bc64ceaaa0c30706b50a4e02982929b8706fc6e14bd386162f4a596c3251659063e019818e84a700cc1294c15866e305274cc30b2a35201e74c8806aa7f2dd45b092291531307e198832d0656307aa9ec3170e1154e618a8156a52f04b494b5437a89e50dc1f44bd3862a2f4a4bec4a1092e25f2a9bc5750dad549618583312a374afc0ab475382161d4aa4ec5412939543626d84dd09b22ca2a78c54b071553be26d84dd13f953860669524a9bf203c27a54d98022001c05c54cd8af214929f1c42127c5531e8c2848ca0d706fc0dc906a83b307642e154b589b6475a38bc3230e2d4e3e9c7886ca967386427a54b189b64f52a57c2ef05ca09eaa56c4db29570cc48eb54a38662215a5e9c31917a5518e0a59462a9430ddc28f85150d9e1232253cba7094e2dfaa4ec0430711526e1869564a64f1524302475388c64c9a08cc753023152560969512a92746541c191c70a9609faa48c53f0a8609eaa3ac541071151ce1988b2e964b128c24b8b249abb128c24b8d5ca8a7091ca2954558a165152a33c5e90bde0e2aa29c2fb0492553aa26c30b2881057e26e815ea87715249bb5327848e4c9a668c4610d7e1242653cca7212d2f46668931517a150dea33838aa7f344ec98a53f18a8e0e0a9f1c54729594f2e17782e5050140a60338efd80760222397d49b0e5d3bb601d954284d709aca504ee19dfa3b840dd81bf1dd93b8677081bd20513bf681b905903723bf29e0c16702914eae2a5868aa74f091c08580fea727049c24752d7a28e4b5c181538f8f8213d293ec5130a0e1a2a8d2c17f030a4692934c66b165d47f62518b38a34b1484287927ca2cf5434701477d89ea1df40b14ccb894612846654fd186664e9a7e2c27d0cba3ea6ab691669f23) (ReplayFast.packedGroup 6 0x39941378dd91c9d09be2a981670c6a1cec29682930b16209c8b5885308da11ac5be935104dd0a4e1b98167085e3994380817f0db2392c37086df1d1a3a7c95a82930aea4f6a265c0d102ce10bc7328dd91cf903461b987030e0205fc06884cb0bb2393474085710a4a153472c45d98bb2051c71545d980ce05fc2ec94cd0a9a211c2358e968bb317640a38e3c8bb3059c20086370a52389c2ac817f0e021c0c1b985710a4a15340b3873b0bb247948b588270b1619b63708ea28bb300d42358de5028a1a32265c0d106e61c0c380817f1b1e36042b884cb0a49111e1f48b7681a3059c39d85b10c6603446c58d810a52154c20087d71ade214c3e887d522d620c43fb88270bb24bcc2238d730cda35ec10d83c68cdb36041b481790e6635fc3368da31b21111e31984468faf360498b84cb8a9a56ba0f7c13b01fd034672f873b02ce132c2a680d10aa61f5c41392f3028e07ba3ebc16708d610042948633085e3994417916b2506214c0ee80bf1b61132e068803b033607cc01d819b03ba14a40b380310e7605fc26592471b3e569c20282958a720a54ac744cb8076066c0ee84c106e605fc25c870309960c048f885530a52059c39d84012b1e20cc41787d7104e214c97986df1b69034601d81670c6616c439d8e4d0a66100446c819b262e07740688da691b31534741846b1c99059e0188e752b52059c3adc0311ce91a3e0de805111b1059e0b38e7b2a6a3a720b3ce7b02ce4d0c346ce2b2b6a38fa0f7c6e11c7d059e0b3868f0aa61d6c318868d104e20943148da319e656dc6d181ef0df638542358e2283df1d6c8b58da30e764d0c2948e2303de08043a74da38e021bf49ee41ef9cae372c295806d03de36c2346c75b0a521cec2c586d90d1a1d6c39d86df0dc2364474f933f2772388a0b3c68f0aa61d6c318852900621cec7248d851c5e059c8b58827267e162c70b86d927721a3473741678e7614ac6d0816708d639b2347c0310d1e39d2679c4c1098e368a3ecd4591cd51d6e9918e4f08d63a349a8846d1bb91a3e1e9902885271c0c37e932681a31a3c295403181a239ec38186ff00620a4c2b386450c4914de0a38e468527397c9028401080603447328dd9016736a498b854d2b6500c60688e65052600c46ec8e8a8063397c2008031071a0344732873b0a6e18bc39d87030e0205fc2a18de080630a4c0688e5f1cca33cc7408543256a3a2c20085330e764c5c6d780310a561f443ea87d923d21d6c3ab80b3288e363a059c543262e36bc26584c10972131c9bc81dd1bda371c072808d016537b601d86790a861cec17686ff05f6469c710856500be480c23a925326323a6c6f8948b247a530a679ce5f0526034473292b51d1610041c6873b0af618dc1ef8cf28527034472f8e65052637b48e492b51cfa18d468b80d11cca397c6f691c9256a100cad58da8a56b1c0c37e92b49bdb37b406892b19cca3762902c0d11cca0e3439d85369bdb03447328e5f0526194229bc3df19dd0a4e381870102fe150c1498525130e10042018ded1d250a4e2a1873b0e061c0437e856d052617f48e48e1d240a1f748b593171b5200c42018cef06fa166c29b868b1d19472620086331a2d0a4e2a1873b0e061c040bf862f1bc2100420182931bdb07f46dc4de19a2e33bc4c385990a49111e20280e5088d376638186fd1bb1376e02c885c9bb315240fa86049b332e5434d8b8a96fb3a340fe8db08a5700c49b44293a62e36a2137cddd03fa366209bc5a3297d03460689351026e11b46f3413781a2153438086fd0d2609c471540d19bb6155c0688de1071a1cec37e852b052651dc72b8591104a47a49468ded08de376409b83e516fa09bc71542939bb6034414995b908d611b46c881451bc9376e6f08e4d1bb639662358e829bb7378472693511bb503466f08e8923920e3438084c10dfe131c06886d90dc21b7c7258d911d3e06f441c8e229c97153495840d18aae472439d8e4b1b0206f470a80d12646394c7278539104a47a4936928d1cb246146f64e4b8e021bf4add8e4b27bb153413886929c974c8c725927388d63a32725d1c924e611ac7258d90a4e703446ca873b08d63a5c29c8827104a45ac8f493dd24e636c49648dcaab7756d4adcc46b1c7d56d69a895b4ab6f3604ad7c46b1b214726ad99351239256bcadac46d1ba956bead991c91c55376e2368dda81a3191c06855ab83e602fa9dcc7010dfe15dc15286ce96fb2df433d8b5481a31c0c37f80d0a6d704fc6ca534388d6397a8f7c0452685392e0de8e229bc3150c9918e4b25623784746846b1c9d37862a192b126d6193c8f785a70ad237842a88b9d06d616c4ad78e571c2a3964298817924da194c9dc52b18e021bf43454de19ca611ac2368e9726a23782725ce4b0c9e4c8c958936b0a861cec381870102fe166c292800f033607ccad58897132602a46dc55abab561b94ad9ce5f2b5f11ac75155ab8db2193c02986fd08b2261c4dd84f10b9e4bc487e536b9b2a0f74958c64f1c96115a94fc56726d5392e73284cb09724c8ca6e842a8e77392c39d83a5269e4ac2732c4cb097210940fe84229c971cec1d28e651c9656b48ca4e658e7656bc94f95ab1cc956be1d895aea53f1cec1d2934f253d56bead795abab56019403083a505fe0bd42a188130c9e08a422d95b182e208e2ad5c03b1cc3)) (q (ReplayFast.packedGroup 6 0x22fc4dd850d001e08c40cd88ed045e08c4104c92b121e033419c81cb23be25f470f89870f0601ec3d489790412113c0dc904699e746a44e6c16d12d1272600b801d09de0d4471291369377137445f46d58daa25a4aaf89ba9383033445f4999a23e53824bec163019a24aa4b8c003264119b61b983770cd9250619285f10e21241619292f6919f168ca274845a25651023adc19b04fd071e11f869f038d101e86084071f151cce4b880b1120914ce27a897d06e60dc421787330eb513f626b84db09ba13642994469886e13d211ec23d02e225a211ec995047a114c27e84e71c762df441784690616266442292bf1bd2228a422c329065a1cb430f893489fb265411e84531392168c27e84d309f6139418589c1136a0cc488c93b3134513f611e89c9132a168c1b9837702360c2c4f289df06620d6c6f787c3139a13942479207294204c4467423d911608f44e4899507ba26ec11e8995089a005c27e884522b63732422c6fd108913f637e800f241a211211ec3751376134c1b8823d084a007400784fd0bf602e211ec82f12f226ec5be89c909a613ec272851b0a1a33cc30083250e2648f4335837306e20f8426186fd0a2a05c40a3813b0282169c3ae82391ade0ae410c823d041625026b7c5150a1a27242d386d91376134c27d84e509e2005c8ce89a3105e0dcc1b88d6f1ae635fc23d8ffe9aff017c9784d739fb211b48434d6fa0aa417c23f8ff499e726ec269925122da0c9411d4b7d89a62dde27384fa937720bc23489ba93930dc41b9899507be13e41f289c90dfa2114175916d1bd623b24e4c37106e626541ef844d07ca0074a3e811b1332228c0548db71b7221124e2c4e50919265641789789303046c4c049938d261bd2461c4e5091d20be41788c29293134c27284fa91b30ecc1e483bf2165230e1b88373019d22461d483b11e0d176627585d890a70ef4788484586ea0ddc42247338b460f7a27ec4d12855046e234873309fa0dcc429811b075239c2429c4fd06e60ea473a411b86e60dd41b883770236211627c84f7099d13f61b9837109fa10bc08d482f801e005c7304813876e0ea478745498a9254ea3ecc2c129291f5e0bd817d0f351d5e19c88448e6711a425089a888d314ac23445d986e60ddca34453386e60ddc461946911a51026054840888d311a42ec85330eae1ccc3eac4f5101e44ec42d87d1aa7611bc96f44698a661bdc1ba83710966135c3ab84f5101a203c89d885b2a764b9c96f91b3013e171421584690fce0ffc4c347578a6613f44d4473386e60ddc26c84db134651a44e045d9936a14cc27e84a3135113f62ec84f909f917661b890c08a6725e4217837306e20f7c3e885a30e66147c382850d0d1610bc29983710eae227444186730bb243323abc00f003a10bc29980bb0a3e1c14286868b06e21d5c4ca86730a5643323abc371015217647bf47338e661d5a299c4d10a651f4621787330fa214cc2688757838a1d5a3e8c9871116316c4d74757912201ac4a44733885e0dc41b983df0e661d5c2d1875b892e271422094568eaf1ccc39dc49709462722399c42f06e20dcc1f086d50a6612cc09d94388df70c6489d885b0eda4b9a36ac9870d1f10dc445468d930e10d44d7466d89da4e4a2ecc4030802255a2a4d151236514ce1ba8371285610942e2809f12ad14ae235846d2a4113f61b88e5b1cbe13dc89a44cb87ba111e32785ac874f141c288860080fb038c03e43598a5e163a137c3a726c254ca059c3db0a82204a018c5751015000e05980310a9e1c0437e826f00061b6434542958d721232149c4791bed000e018828f04de09c414980031c6e0f5c9a7429380620f649a7400380620a3c1378271000638bc1e5934e800709bc9a88031051e09c46ea8d7f0a9e0dc439d87030e02000c721926d0fca1f8c3ab882b26b210b420b8e131c7247fc29c8e3c8007014c137935100620a3c1388dd523ce1cec37f85771c2610b40de8e33000509be018925d03ba391c2a791ef269e0f641eb935907f2106420b8e8907960dc439d866d1b2a46bc381870104de3a347368529076a06f471191ff052a3a5a137c46f1bcd059e18c835881a30f3c8e940038e9a000c27e40b3806256b49ac40318eb602ccabf803100ee059c21783e9230102ce3ad957f1d1202cc0188167085e399439d87030dfe18dc29480d11c2a06f499f868f104a0804314826f080a367c98b86d50a0e36fc37d862d1ca509be3ad957f006201dc0b3842f1cca1cec22340d18e7600c405981670c6e4bf48b58827267e389a059c75b06e61c0c380817f0bb2393c0598e8b0ae2034429240b38bb2393c3ad817f01663874a6680d18a9a49ca059c5d902ce02cc72784031b521d6cabf8e7d006200ac2178e650e7606f414e86d51b8902ce01880770eb655fc0b3842f07d21d6cabf803102ce10bc732873b16ee376473e81bd23023872018c0b3006255fc6c2937903ba39242a18167085e399439d87030dfe05fc6ec93171cce368429984010a561f5441880d10c5e18cc3ec40d18e061c049418e6b0ace19144c9852481671d6c0b3842f1cca034426580b31bb23632059c5d9016609bc2a485d90e063a2c2b882930a5a059c37f885322d6209c96a873b0b1615648ec8e1c8bb3059c21792b08a930dcc381870102fe393c72985490ae21492137c167085e) (ReplayFast.packedGroup 6 0x342c38d86fd1a12391c5978367199104e672380031c1e04e40dd81bf1c4e4b346ca4139834e39d41d88e470dfe04e49dc8e27288a141c0c786d1050a0a9c1498854831f069c73a81a91d3a0ec40018e0f0aae391c26084c708ea123c901813f074200a46ca41398762155c0018e0f0a5e1b6437385911d46209c412878b23d2063c9468de7027237da0d4c1a71cea0ec42ab8e470006383c38084c10dfe131c0d48e270ae618a441c82a5259a1b9c36b8d951d4611d40df945124862052314c00f0e021c0c0d38e750352389c8ff83b10af613042638ea7091a11dc36f8d070dda152c72f846d1bce05145bd41a98762000c707852f0376017c0d48ea72896490c92941a980be000c70781bb0762155c297856f288a1b646d981a9104a0a148f487328743000c70787030dfa1f743f1878b105620241ac81dd0c5e18c42ff8e92834f000c70781a707423a240dd882e8743069c0a28e470ad648e46f3846f1d45069e4208ea709820bd417d84c7034e397c1d08df7092211ec4218e27057a0a2c65283bd077e3a248dc8d948743069c72f8e4708da04e46f341a79082069c2bc856b1d1218a43f783c907411fbe42081a70af215ac3148e2710ea0e861d08d948c533a9c74486df1c4e130417a82fb098e37dc24882bd08f60a2c65e922d0fde1bb20d3c8411d4e000c70784c1098e215c744852f034e512c412862910ee37dc24892351086389a43bc84110ae069c72383a11b2a21d48db8e2690eb000c7078ea71d1214bca25802910561d5493d43a1827e391a0d3c8411d4e215c74486df0aaa391c26084c707920f0c6ca8e7b00ce4b44a24828307423a747498dcf09224c6c8b488251c4e18a41038057034d215e38187010a820a8c8c3484190823a2400092651c8e397c23681431bcd21062ba884125a63652420d1c11bee391c0018e0f005206fc02783c901061d3431488410db24ee4a5d8e27050a4252420d1c11bee000c7078029079206fc02780830eaa20ac2978db3105f460471347efa68e379a3c0c7010dfe1e0239dc00f03021c0c38083b107523a2472f856d0a821492017c0031c1e0eb41d883a91cf63a2472f881d289236e40178e928e6715bc38086ff10821b5c23a8393076201a474446d58a0e1b320a2ce47001e000c70787030e0205146ca81bf03723a2471381810ada149491c85412b651a3e1978e988cdb476c89093ac8bb311048eb45338dfa358c1814523868a561228fc2f705d209e228dc5ad0ad21456ac685a889df023494a41e78312079a1b8caa51ba62a5211ec2c12659003e11e8371001e05ca1bbc3311c690dce080934886e30dc40b789a906e619b4291837706621cec29988170e9221421bbc9a9092e27421b9c37306ee13bc9c9816f1352176439d450d86920494160933689fb139c3934375861655921b8c00f12d10d2e1a5872c801f003c4454209857e46820c3c441002f0cec42b400f801e08ac28d85150a1a147c0b680d7002e0d9c4e08fb0802f061c00781711352233c49884412616116400b41878462003a08dc4db08d100762bf81b9037e41da007c00f030e05b400e842f02e226a41ba8371041221e443a889d10ee046c26e88a309fa225c2c284f5101e204489d8745262a18f444185c522c113f643c8efb13ca220a104c20902da22fa104c20902da007421781711352137427a880f22761a3c39986d509f91ccea0d89168d1f007421781711352137427a880f2276203488f8209275a1a3c11789ae841305b400e842f02e226a439988a90fde0822399c00f0c5e1ccc2c289b48fdf1374a0e4733801e145428685a7030e3e3c053890e8413506c46b400f801e26bc0b889a9003a10bc0b6888b0bb2082427ec92111a6101e26e941e841305c44d4801d085e05b4203888b09b613d4407913b0412506c455420982e226a421784db09ea203488f82d106e60cf48df81610d2e0444249888c801f05c44d4840702da007421789c9045e13f400788d710ee22a447391df11b5003e286800f0336222c10488be880f05c400e842f1352176420347298b461bca203c9a91346136c203468f90f6506c47c452389b613644e844078236507448e413790ca1fba060c3450e51007600e899502e226a400e80c12abe04da060c01d132a20bc00e955f130100760b889a9080e25e4203882f001e007406087331f15101e1b8837307be148c347837106e60f849bc90470a361434300800f06e2007487680c1080e24247c5468f845e148c0b68017803a005c06d892b1f7d1a3678f81b920dd148e1d2817113520dcc1b883df0d1a18bc291851b0a1a147c3478de09213078c484492b917e24ac066888a92f3261c218897891db0cc43919117293504de251813711d933ce69593f29983505ca0a49e5a83a4c524efc3151981268e08d89e4932b146c286837506e2061c212842709aa17fa4bec30d280520b618392c3175d076e0ed882c928b4c7c3e245d9892e17644d1488d89fa14cc407881122761d1424b888d034a11044a28685126b38148af86f48fbf0c2c3ef48cf823624d236ac9df12fa1b541aa84f1002e007471280db1a1a233c4ca49df8daa0d548d4491d9146506c48e49cda7f2203a4e4d30b1df526ee192916c92fb1b541aa84f102e6382c4e48127024a3e42476c11b13bd1ea61a894108dab1b5444589cd19e6))) (q (q (ReplayFast.packedGroup 6 0x168c13c9187026a124a282c8b102fe2324282887091e706040c1818502fe0c8413c81ff0282192c3798ee10d6a23d428288f292b725444ac815692a3029c0548906928706140bf8279174e0404a9489e291a305fc28288d082eb05d44db89b106be501c3e2493786422e9a1b9c18502fe4a920bac17509ce26dc0b789b5003e00549f38133059e22c4185893706e6052249bc17f028249a413f49338c5a194244bc66b0f8a225c13f48d193b64f244688ba6914b1f14a4d4175914a05d2468c321123d22964da82cf030a05fc0b789e5126614144e788d109c224dc452811102c255a43bf81012276363c13c493782fe26d416789330a0a273c0b788d109c227940c2895f022e2324ab483212aa522960bf89b5059e14140c081852a26487c172893704f20404a9d8771223e4cd4452493382de27944da830b1396278c46584df2a5e0444499811712b924ce0bf82cf03020614a89921f05ca24cc13c810102aa1dc44cc889e8a0b0cc418585049193257c48f88a511530cac88848719236452c4cb450592264e94a9441df8f861f143b7913b03be54e20bac95b12a222a44e384df13ba21c4198830b02ea05bc46494412a5e059c48995291d321f0c08881150a62447c4328d6f02c63a149f9894d011a1a9435085b10a0922a64a88331128622a44e5494392a20cc4185817f13c2244ca94866b0cea04046c8894293c30cc4454495193c627840c1817f1b3e247c531913b10b64b9c8d99141013e17146bd895094c70c2c3e2944114c5367ea8888a49b230b0413f495b861606140bf895b13c6257c4f0832b06be244c3e2866b0cea44ec4a8953b02020a046c7c321123e506c452495b86620dd43e1886512b64ecc4cf4d858d3650124adc9c71caa256a44cc89f273222626c0c4e71c7535fe273940c9af70c840ff4d73837635ea363c30d0d8d35be0c082c12a260b948d24845861a21148a04d2b90c61d24a4d4d078296341a098c349030206140988e109a1b13547d248b1865e0cac4584d0b860e0c2447d4d0989b61c8a683c6ff06a2451a664c7c31c69266e8a5899a887f10fc1ba4ca58ee206925d3c18502fe4f5c13d4b9b9736277433b894e973719ec339894c96f70ee48ae434386860c7c8a346278a3a145c39586270e4d2d9e0c08183002a006c8f680d904520d1c4a947418f8a216c89d83130e81298e0b788d093cb0cbc19888d093a308fc6484627869e189a4e4c44d09f526d60b789b511752706006801b01724c2c34449b5927e26bc4ca49838f8a44eca7a8982935f0cbc4d4c3070f5d268e2698e3b08a217bc9e7499582e225924c3cff11fd926060888b9e92f704b494c48ad82de22b24bcce47228d2466053891892d317744b4872d096612fc8b682e90b8525a617282f122da24c625b85c292571b1444749218ad64ab248eca61087710f421d8a7c922f11045f6490f88b2116c1eb842a9213110458c48f980d6298a409c8d91026239e4488f028177004400380ba835709140d548db848a0b0413e48d78dee1eea469c32f28da5382467c32f0616446245fc1d72a8d22ae29f917490eb21d439546bf8d8a1afc1d048a9a766228e88b8374913b1374a704897820256823a3c74701e1223e2758726911b0c8c389488b89ce134c39588750e5918ae01481b900a218ac95b4883807e223a43dc087010a008242ec713096612ec39591470e651f4e1d7844323e621721ddc02b077601443e948798a220b0c12285130a0e1c5243bc32525b62cb48b685e5074121d62b7916d0b72129a35bc6b71ca1215e2b3910a90ab01b41ce48418b7215c41d04839a3c61a4a03ec04d004a01f2417c0eb220e055a413c5a30dd91cbe1869440801f003c3974761801e1d82412c00f25ad2056007935e9013003c9b14699801e1a623f7c00f2af9059600781648f1f003ca80478b801e539a3c0c00f26050bf600782fc8e77003c6ef46c1801e1b02399c00f1bc51c6e00793da8e2b003c9cd461d801e187235dc00f0d7518a600794288bd7003c2f54591801e509a2b9c00f276d158600792088a4b003c38a44a7801e472a1d0c00f0a4900860078020857b192c95e4119809e03cc08c82bc86b313ac35a872685f700f41c242bd805249da153c66b28e50a4e58281c51599069e2b68eea831f000c0de81bf1bf5051691d835882734ccc3e2402f805e05146f3813908da397a09cc00f034e39d409c8e89005e391c2a092e31d4e15840a28de70006383c38187010982131c24684770526063c4bd87e10a4a48ac2b68e270372017c6ca813f1bee0a2c940429382723a242a081a71cea0ecc6ca81a9807a0e22017c1391d12069c73a8e470982131c5bc802f0dd20a4c24682bd07664daa017cb7902723a240d38e7509821bfc263802f03520ecc1d68d951cf6490471485ad174e129c228848d093e355a0d4c3a91cbd00be09c8e89034e391c26084c7005e1e0490882a6805f069c26084c7091a3a9c0d48b79034e39d401782bd9bee3a9c17a82fb0e76389c15e828b16cd00be0d48b7902723a240d38e751c8e49547138b9b0d3a495c3c7878b076600bc6ca41a982723a240d38e7508ea06a4153c7010dfe15a436642938dd206a623b8ea6831f480c1c98e2700ba49546fb41398af604e40d38e751d4e11dc1d884c70982123436f8d070dda19ac0d48e9d0dfe) (ReplayFast.packedGroup 6 0x413a006c88700360054006801f045a26f419888288173139471d401b801a007c1178964802b003400f81830302187c1a78229002a006c71280d8803f02e400f89b68173035c4b280b9003e003428e850f06ce08ac2ff90a70ba2242a05cc1310172035c00681810306224c4b689db118a0d8c1158ec10ee222e2098c0d712a204c40b6896c826304c4220816d001a0d340a581310172035c0c0896f11c2136c27a880f02fe451c47181751c4d05fe89d823b003e0c840d286888173035c05c8d0706ca259205cc13109e202e40b940d786aa08ec00f835502fe035c49b83730d11035e0a1835f0f8a216c06b92de86e71d041af41319106007c0984175837214da098c1751329003605c8239001a08c44b28373001a08c400f817502e6341c190813086e726f40068373046225921b9c01f136e526c3e2885b2276007c006953b25be040406bc66b06e604c2006c00d01730d9c722894e801b249c00f85210a1e147428b80d7001a006c0b980b902ea22d443f8901124a03340538f3a8a6f14dc6ca4927924e05b44b2495182da21fa493c887124e444c485494f86c60d944bc4235888208d24a6d11f1139007e00f8886928f213ca634943863e1a6249fc1910ec124e6032803b0a9a25c2398c0f300aa1cc248fc055011a484a125c24b27fd246e2a791ee92330f2c141491580c24c42489c6b1049a0ada034c6ef00d21bd2488c53f0a7a1c3a483c28f084d04fe249813f07c91fbe16187ee91ff000ca1f48fb82962632448c3b3112123d60018daa84130cfc10443af875e376a17ec2f105f923be2f3949891d3000c6bb48e58006381a471c0031c1d0a1e199828691631bf4a2d4715868e1c52456c34f2b111fbe1a387ee85f30be4a2941978006065a135c00304d5229e164914c82bb0c940ae42fd85fe0bf243ac4eb0d7e1caa438c4eb063e0d143c64799849a19a23c6c87523a114ee2208b8e8a670d14a08441b8496047c90f43bb8152255a1a1c23f0f3109be29d83ba830b0c2c19784dd0fbe0d740729122826f0c2ca56401f826e1bf40068015003e0c941379147029651c4118818504564c2c6b1841b1162239445380a9115909be1b18533069a08e400f8325030605fc2f889c103fd007e006801b017204dc4d28343003e1354287852104de11044d694d70bde0c8c387893f0cd61a44438937512a509be471826f06860c2c00a801b295a247c68380c31c160c8c34b88fb0f1a4c346eb478d822204943c688fe84df0d0c1378233104203141a691e1283e13644cf48e384de259246ec4db283d22e6a0d8914905344444854601821254a21a1c53304df1bf418f8363228e358c474401f8dfa1474287826f003e0c7c1a18363228e12ec9fe86010c9a08bc9438d6c8a6704dc0b9401f803e09bc09b823b046605cc7128533120e2404120891e8a672544299951112c114ce119834d047606040c184370a6620a43238229018a2082414c18102fe3ad441490468a67238445c833111e9007e09b800d002a007c00d806b1222262c4a380ab030a25ac47793150eee1e84187818903ca0b7c8a54185826e060c0c2831f06c614cc47748d589ba477a464c3111bd109be0a38077026e0504464895104de23bc47288dd062210dc4ad426f828e1bf4137831f06c6358c8a3426f8302003400a817f04763d847ae81bb1eda192c327931326223dbc7b58f6904de3d9a464c18502fe4a6a45cc8ef11c2235447a8309296904de4ca89c1026e0d7c3e2913b11720c2c6f489a311c922e64e0813706be0604006801502fe22e4830903f037206ec78090a301124c443259225130522e609b88c913824efc1aa82331afe0d7c3e2913b0f8606040c1816f11c6342c169891313460d1c7608de91171238e19188e2922704dc9df89c1123e05bc4f289a3133523ce232938891c7134c8b6864d0c96535c28b800d002a007c00d946711c6051ca1b9187102625d2471c5170302003400a801f030a05fc00d8279028250dc77091871026238a468c43911774f44a7a413782de22ec985813711ca232c453413791760c940c1817f138207fc2e2835502de232437e818501c208e4181834f026e26b245dc16f1176242c1979110826f279445d89b1137a5514271944d124e1f0c09b8b6691970cbca6548c98eba26d21a1c14b0dfa0d0a458c43708822642456c89d1133033489f48979dde06ec78845b5859216d2344c13112710d6e164897a82630c2c3448897129e069489d87c5092e272c098835a912f071449f4871830206141648e088d1305d44e981c5128d189e185832b29ee225c4894131865e0cc419588cb13c604c44ae4505a7f613ea0bac50f0a0a148434581750c4e0b04438830b06b61f1489d815502020dcc344850f0a0a148434581750c4e0c2c160887106b61f1489d815502020dcc42d8e9922ce246444c487182de22c2313cb9b0c4e0c2c438894f034a227e6e9913b05ba4d5a438c30b1226071419788ac8c4f27740e2894c82eb14143138175030a05bc4db887113ca4cf4458487197362cba313c18102ea14148d282e5292a05bc458817f136e0c2c1ae8897165d14160b7818102ea26d4167897b11621414313894306422344344c91b2222227a313c4e50d6a189a282c18102ea26d4167897b02fe139428b8015030a38ec34488f30a0a1ad4a0886f305ca)) (q (ReplayFast.packedGroup 6 0xcbc1968ac292ab1f6c69d494b8cf62b9a49ec4d1089a2dda49dd10925cd240e1ef8575294d23f68ed949b18a92336a568d3a91830cac60c48bda95a356a45cc32d18a922de19681cb269638d2457c23f1fa1228621b8d12913734d49d48be8912b110421b8d20910313d426d8d3a90fb0cac5724185830a1a3a439cd590eae3142359c6b309f91ff619287148f1f002c2324787866244646de4759a2c6203a1b7c7c50e5d0db60c9827a86d744ec42d8169063254ec0ab940301e600b43ac4369867a1be488f88652af21dba16dc9cd22f50b561c0942282d3255425189b305aa26fc0b487a90f0d05a645e895509ba0dbc1b681690dee0c6425887bd0ef621848e741699372255426e82db1172203c0b484f485b7255426e836906d60b6c72e8e7302d213d473c880f079644ec443934f02ae3a4470681e30f1e0c9498587110fa3152c1c1478f92aa128448141698f0e056c4aa816902e61f443c7853309aa226c21b89848fa30b544df478792ba2552354c6850646236a16ac2d512aa128c4d942d592ce255426d836f06da50bc40784f50df205b416a86a9116e0cf43c384a111011aa64b387d102da1ff41b7836d12aa50bc43484db0d2e3a1439088c1066e1aa23fec96705a225541b7836d09b625c43bd942f101e1bbc37987290d0a166c00688a122f6046c44a42d592ce1f440b682d112aa0dbc1b684db285e1dfc43482d506220c5439086970dde1a1445788fd0fb608ac3fe47d186da0dbc4aa84db0df21ef443087d1236626e23e8c96705a2255426d836f06da50bc40784f50df21ef443088690fa219ac96f8873119a0b5425087210e4625fc34b86330e5225d2439c5c512ce255426d836f06da50bc40784f512e21dec18f816d1c0a4734450917b023610c4202887302ae0cf4188894b10fa24ea450c1a512791f462e289672aea259c168895506de0db437c84db0f7a21844b8877b114225d4ab880690fa225fa450c95509b60dbc1b6942f101e13d437c87bd10c225c43bd8869088218cc39182d5239e22824bac36d06de255426d86f90f7a21844b8877b0fa22762466c977119a0cf44ba497782da259a4bac95509b60dbc1b6942f101e13d437c8787114121f64b3836f06da2554a17886909b61c8434b8729059a21f24b3c96712aa0dbc1b6942f0f8a0dd244dc9550946226a4b8c95506de0db437c84db096125be126946090bb54647028685059e147435c86ee8e4f1bf4ab98e0506461a1425a84b30bd2177442e857f05de19a4393861b0a3925b635c86af06c925ae185953092d316ec8b64965847e374a4b0c61712d1257e26f9230916f128445b495d892e26824adc5450d211fe63fc84729183125c460495582d2269a495c61b125524a630d8358924b0d448f0416982d22492106c28b245905a60b4820d12ed249ea6c839c841b129410648eb8cfa1492444c0430f111e9e23d8e84841b05bc4d988890f4e08343e147a7a89a22f2106c8bd06de0db410689550d6e1e9a106c8bd06de0db410687a7937e249c37c87e6841b447c5d789a10f4e0d64a088609069e24a4066820d034623aa491c39b073a141c003838690930e6c9cf8848921b15d414148b3870a0e0c00393289093186c27e47fd90fa248c06688ae8f9b0d3c38a46a98d7a22ca281d4ed22811406122881a88130914160933c82d305a40b788bc82d305a420485010742259a204c1690a022df4217844d130a22241b4836d081253d2280c9bf0a022614444816909c61be41b7836d26162434976941a8a03222419e81712996259a0b4c9b9124a1f3427189bf09c2138c492832f074a13c4281850112b61b6425487fd10921aa44d0888928221ad41a78169125203347e4495ba2ce26ca4a9c4d113911b26364849292a3058c4a7d11f12871f0ca26478786de0db425887870ef6058c0728156926f1f14a26492789c626fa3e6c32f061a1bdc1b7836d0f9a12c2492c17112cd242e2e791b29203311c0668b188c570a2c31548f9998646220b5c5ff02d5238e0358a84913302a444c94e091c3046c462d165119122e61b6836f0f7522d62f18364916352bca894893987a324c33d8d64911719248ab4887882e4fc2441c4f509b613742518b3a83c30b7c0f0951a8f1b0d1418f84d50f1921fe23d84771ffd21ee47c8c7490f3075404e4045808a19e243bc1cf045121d6177914890e304f424948418b9e059a414c441283d20567ff84772009202e2b4931d2b1a132a404c6530dba4a123f7c5450b760d92006c00d12851e36006878c8f1f00344384741801a21d239dc00d10f51cce00688408d7f003435f471b801a21da38ac00d11151c36006887880630034018400f801a003a35dc00d1abd072600681c88d33003440a4689801a2022314c00d0d31187600687ee82cb00340b245ff801a1e3a2f5c00d0e75164600688b08aff00343994573801a1c6a29bc00d0e291496006861c8a43003435d451d801a18a228bc00d0bd5143e0068590894f00342b943c1801a202a1d0c00d0a490dce00684a686cb00341d04021801a008202dc05b24b1060e173870d0cd10606272917c82ff0cbc0b341759dce05d483881b91e4105d60df81bb1de904c6191869081af02c48169314803f505466090eb07823c7a00ed061207e06e4780401ba14641840dd903e802b00742bf9033037a) (q (ReplayFast.packedGroup 6 0x26b62e18364934f27c44fc8e0313f5269625189f8934317e42f38364933b0f041f248dd91ba0082215d3b108550a8e36586c30545266e14783e493331a148a14997888210dc68b4265800609924cac09d03d60fd44b64989867630524bfc59b0b420d924bcc4371a3905ae1a6816a92e31184248495d9e3e3efc0718f8a92ab50cc47748dd8ac20fca468c43d086e33ba08dc4db023613d42208d168cd3118433448cd894634ba11ec12d047921f6095887c9183128c66d48bd8d46200a45cc4a31a31228621b8ccc913f128c57b4895886e3462291d3bb2802148a440c67b0ce62b6230fc61f258d21f609080208fbf1f7c11881368fbf04dc115887309e229e4306930b02ba11643ef487382da04da3f8c89d019a4dea3efca79131603747df4465888210f4682415d92fe22546a841378c1a04dc53c815d277e1194a6b830506461f7c66a8be919061e9469b47df89a617bc3878451277e358433e89a32af6010c1c485a30ca21494119446588ca1f7c53c8cd512e2532c68947df8c1a04dc0ae8b7d09a6191c326922722d91e9644f941a82bb05743068691a61608ea0aec15d1a69198e16e8dd282bb335409b8a790cc6344c306813709ce335453c843902ba1f34a0483250c1253d43bb874510fa2fa2331cd13299605bc4b8415d94f233540ae895d2995057666a860d026e134c53c823702ba22e4a65446582de04de69981730cc6335453c81370662268209bc663026e3354232860d14f234eca6b8e25060a2fa44cc910e8cc71834985813799aa198c53c88a1026d198e66a84650d22198c9608d3a8cc729e44c180bf0cc61e9406188a10c8e3e2a3d2cd251172452c5fc479f8afe556a348c22d14f218343488a7909462552348c8a1165a0c2c11686630bd62332331c7a5086e2c2c4398c3a88cb34cc53c84650cc6338497f830b1179198e232860d14f2110466a86910cc6237469d4691a616110409b84411a4a53d489d880f1101119669a879f0c1a29e466a8691030a2c5423287f10fbd1196185844113064dfc3bb913b0ece1f14076835d018a0cac6eb81251786119465547f18186382c6b084aa8d2333543cf8173039e18341928a79069e1bf40a587f1060623042fd9143299e19840e7937f013e07fc2a682670d21230668994cb11a20cac0628d9d195d1fc659680c30956382a3cfccd514f21e7c5f4911318851e7e3cf87df894634da3d2c95d0fbe532c585479f99aa29e4306930b1a2605cc68188c129951ab691580048cc704dc5fc44ab8d5a0592232c309088202ac2e9866322f612ac20587f10e921e9423246638612203c40b879f0e9211969ae82df1c6903ee33180fb08c917de2fb85e506c92556628951f1a4525362bb86d691fb14c43c7487d8ba618e2439c4dd0616234a234c89d223e203426e84688c1b34e4143c28702e21832418c54b20911e2e377851b0de91836143878b1062335443e830d14f205bc4b88167165e0d742e285310f861f1489d92e72a7625e404f80a1014a16c43068d351c761144a95460d92e20d743e18979223e34ec4328b150c1a1f6c5cf8e85133a0324079865310e521f61868a7902de25c4a658167165e0d746928b0b131214c43e187c509c6233c88f913b1d0a1c8c0b1816125ce54ec329855b0b62032406380a5129920c653c8d7f10fa34d40b78cd527522fa469b850311fa0cbc4188ad3058209141908e692a1d23f68b38d3690fb35fc35b940b0c1205bc66a883110fa134449e8b77085e0c341ae87c90e8a34d431d8cf70b0e2e2a3c5c28714f208e466a878b11fa1f0c88f816f1316255458a489ba5120fa23c5ca791b02265462142878f160d54143478b9a6605cc66a899b14f21e2c44d822d13420cc469d489b8f16335453c92ff1102205c3a4835e8f17266c7128a7911361bfc4cd834d19aa51c44cb832b134a382c061856f0c4237e465e94b90a061e2c63249a59a0632ba45cc3311171230619688c0934344445f4499f885e10a23c7c78f2505266e143899713330cb46214997861a2cbc2379348932b547c6894287850e33541178a790456226a4c6c79d1005253607988738e7a200a143c87319aa0a1c0b6894d1aa629e40358c8f0cea08c41308bf4929b29e4118898d09463142143c6f714f225340358c4f191e0c4c0b68b21019a08c45fa81cb28361dc488f828729c24eb465d84d727ce355a4a6ca7902da25324c6cb1517d253fc44e494d846226444a68bad04c2507c335843d2ae230ba4a6c98d087a25324c8c4dd1629263618c898d113a1dfc89d885b28361c245ec866b2ae126365808ab3227255c24a6c4f5283e20344a68ab290e733540b6898d1a6629e458a84a310e526360b6898c88570a3c215498d85a229e406e8fb113174c1458a498593aa555a4c1c0a9014e2f723a5c4dd0e9622724bfc4411a3d25ee271832f10820c340b38b2f06ba17542e487c310ca4f549f9855b0ca61ee23f4c0a912751ee630a87b90fd125e64328d3b27e62c524bbc701234525d607f802092e30cc41978b288fd720143f5487d861a0d743e2885b1a6a500c6894831865e21f23c7c8310fd11cc63c7838882d305a4398491f82d2247a39bc1690e6d1ce60b48738800b05a4002473f82d21cfa3f4c1690fd1200e0b488028fd705a43f5473d82d21cf239ac1690e69259e2298b7692bb) (ReplayFast.packedGroup 6 0x7cc4834c198876426a60ac3670b6a1bcc37a871f12da153400d4bf981b608c42788459132e0d9c84d45158d7214525fac03d29e12e6e8518f01037a4182576c63120f52a8e0b680da952714043914a4987aa54520afc90102be2c624ccc53b133120de283883685430a843bf49cda672124a4ccc9990e962d3209fc395027e1bca4c9c84d132526665538a93002e2a8a496c96d0de515f68f1857c9147110421b8c3e8cc7033458d44f3925225841b240db81b62304279822d01b6296427980db0cc613c40b9834d0ea60b3c4cf91e1021a4f04043803d08b626242ffd0c108da3f8a280c319133113ce27881730cc608e406d80f509e217fc496850109e6228a496c0db14b2198c11c80f501b613c42ff892c938310d400b499f89da049c0b54989887a331a279c697131213cc6118cdd19be0c6419d872113330a8443449899312337a496ccdf1142136c66684f5101e44ecaab8cdc8edb110466c45f997362bca148c3df007a0f9a0c9c4b52841046e195832d144d036e278817301b60d3433181cf0642049c3a984ed02d6064414880b728e253040ff89a10bf2179c08d81930d8a25b43b641938cc6049c3a984ed02d6001c8da8493098e0e548c788fb14ce1bb413186f281b7064c08d80db0eda0a4411c85f3032613c43318173023614041678999183e24b422785a32ac219443358609165e2a4426d830b246124b633184f102e6140411c82cf02360a440c980db0e3e049c60f89990be613b450489b70cd61a1c4b683f111de18244e0938d091e12d44cf80070f12108c217892c933f267c10880889383052413b801c936f000437a40db852208e4278866302e6046c4518a67024e26cc0f585f3089e53a421480db133f1d4c19091e111ba0bc489948a3a36a11840938493136617cc16786ef0de61a1c2d18597231e0d9400388ef0712190c881476d8d2e1db2447d58d0de9178606f88ee832713c4331829102e6046c4928239133e178444788a303261afa4cfc1d318b1064e227832103260dfc2cf921929520fa2451c7a914cd223e2f08127139a26cc0f594e9089e10a406dc0b501b51db64da88a3296110c6524843114950a46148811b137d14ae2ba856907cd0a46447822d0cc6223c07a84f10bfe0b3c0b985010236307c148852b08a90a4633184f102e614042ff8c1f111e03d4167811b052214aeab0866b165e2a02148c4f10cc605cc280888f059e17fc60f80f50236524c4db830d0a56267c89d885b26fe0a443b6866b00d2297a4cfc7c5233d14ae29590c0925b528c5978a90911f13c433182cf023611644ed909a8f83270454145ff8f5205ca2ecc6bf111d046e278811b02e50d46198832b15d9046e08d822d02360c2c2ec83510f8217fc2f8835d0f861f14432913b29ea22e426a937f013e0c2c2518d4d2962049c34b81eb133e52b22ffc7c1061617fc1ae47c186620cb462643518bb2046c1858663081224b41ae83510bff1f1489d885b220a128c23782911a95176608d830b0cc614043d48c1f06ba1ea407a8501183e17642f987c52276216c88285ff0f8a44ec9bf809f0f8621942808c1f0bb210bc3e094b10d2e049c0f589b308511f06185838f1a9d17fe18594ad08de0a446a745d986160d7418587c5227653d41c78d1a8237046c2ec84a3061635146a68441295917663e08238823708e43318bf50a02046c4cc830b0bb217fc220835d295a0cac65c45ff9a92526c6a345d98f8a1f2489d885b0ece441423782910bfe11046a3411b86162fe426d833102361764407946b1a2d2fe668e94c519712fd64928223258d24b6195832d182d1f064928223018517fe1a68753059e049c8f085ff018a0434ab5814886a313b41a8872b018624b430b86be8cc7198c52c8663178628f2331c7c10cc62fd457981a509ba1dc489d911f101e227427a8c23088208b466c4bf58f82198c0e28cdd11821ea466f88e1261633323e0c66318d51d662518b1a8cc71f043ac8bf517f2069489d87c50cc655025fcc30b088235140d2822d227631243e291ea8eb31f045fa8bf909461d646a64bf997ea1f048ee84a3024632d25fac7c112d3128c644459192d216423e0c7c1086e2fd40c28ad116124c2c0e28b1c97eb2fd45fc87a90c024c2c4bc4bf997ea07140d2913b0f521f141ba8d4e97eb0c2c21b8c790f524c2c6468c8b071e526a3e0cbc30f811d6626d875909e92f0ea6781a48f830d7c0c28ad10f961f0427a84db0f5232325d3c4db1505272e4e584f4973703346114b67864a535a590c4a319f92c5600a8b6e95cf461c572ce2d0291243609384ed236a2434247443b8876110467d49b1a3f226c24c4c4db13112a2651b81c514b5262627a89891c311586090812b10fa15849504a85948a071454849e589422792535ca3f038a2a22531ca39038a29a24f2ca2914d6005c532498f829a263a091c307024606924f1c8e115f92776938814891bb237405a802093b729f421a8a6c93b313744fb49d593f2459c4fd49d3827a1bca4e7cf891e3a038c7de49cd8926527c9b68dd69397128c88a49c9a90a1cb22f6c5ed18de19ec67545ed8cee19cc63845e186a217842f68740938f185c2e149c194fa183c51649bf894629fa4dec4a3149d26e694b918106b526de2508a688a030b0c28049b589462a3a4d9c4b5265526c6546867b1481)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6430b81d886df44ec1b74c6194a646a262cc2c1025a1b2c15c857909251fee2518c4887e70fcc40740f581ea1fea5daca35176a318411a8c6294a7294c62c816d1845294e5298c590ccf05b4635424f8cce093a5a7c0a9014e2eda529c16d18b2294c619801702da2d3c49280c514b233645e5844110412d3e3d4816d002e01fc66d8a5917962d3c66e4c758b3e5412529cc5918ea05b4460469f8d3e294a63ac16d18b2320c66f8c7514b1320e62c8c8319bd323629586d6990731646198a5910ba005c19d84db059e33745e58261094219ac2808cc72b2a1c8263ac18719b1293e34d86a7149d31c621b941e87e70c6c53541d183a20fca637c441188d31961b08e9898b324ac1aa82329887506c5f84c33892e04da606cc0d28362a4260cc4970c192ad61aa82389257125c38f486b89aa55ca3c7c5b10f1d1eae0de8f9e8f3f047c8944657865e4f22314c2c9029116062c08ee9209606f4817461385ce4ba2308c00b000e04ca2c0c581037606fc77b4581a0e606e4792456fa0723bfc0df909c89973c641d88f0e8317062c55a4369a25e53c215fd29d241e1a4a104c56f06c9081e3d68738840b13542f7870f0cfa535c1728d6112c215fc694836483870afc12294910b4e2e742b482088317062455041698f564882057c34f1ac202bc31482e702d2059445f836482d319f48e140af8a22188c3cf40a383122da203fc92b0995015618584e306621be41ae886b0f861f143e4937f220a447c4328797014602bc5cf816327e63a14079805502d2184c3088205040e1cf4002874d0f360da432b88030486062c0e181c10b0201fa5f2cbe50efd0976188825c982b124c4d9873322d9042e085810d0041089688f822482fb549c0d2417b82f605f43b74bf9832200825f2c45f11ad1c56191871497c3496ca70499789c61be44cb920697a71a0428e46b38a3a45b230dc61b0d6520d605890a9262904e6196823f027220d25e0c69d087d239e46c88e696f70fa42b583e095c32e7c18e87da8ceb19d45974aa58d6a13f2065c4db0ee244ec3bd8865101e218c9f980cb09e92a8e5f2941b14e929ae1619506838f071c52647fb86461a1470282c3048a53e20f3c5c503cd054e0a987fa93ff2ebc5e049e583aa25e2170c2f705d209f212cc2e104b10ade98a8a18856b1bcc15b82b50b2e54224edc67d0dd907861988cc9061a089c1b481e12365272e198832f16252676195832f15c1266e538941b17c1174e2e981e8932f11743f341e98612452c16f81e8931f1184a304979868e48024b7c0b113d108ae1158a8092d70cc459d493f963a525c558491f886a2c6248ec98f004107a698a80b103d1241e35e82c70e511fae32987eb101122ae26d8b1e859b1a1416686ee91433064246488ba62a287a41cc0a9016228923efc8a114b11d2e4838a82866b0cd44b5426f837209ba28ac5150b5910ee21d891c84e7265c4ed426584e609923a0c53d11150d4619783508e3f005c3ef470d8d6225ba315c6e5115517861a3870c83bf0c540ef45b58a9620e22c3c52d16f50e3e18c838e8a470cb4198832f1595132e4b08323068a143c25a87110bd2147435f94fc885725e454143f5a62a2f2a1a2c3230a1e1c4a18ec0f3123d0aae3078cd88457525c50f41d9aa321a1c1b2415f87ea076206dcbd302ad005e06d822b002d01e643e806d091d005e06d823102be005c26589be802f057c4df815f01b605b403c8a2d002e53bc18e82ab182a4c2c1a2897f2a3210aa1a2c91d13c901e606d834509d61cb4621850903a60d9c29995550b7e05b406e815f141201e400d81f30076299c04e819d0ea61cea265c5b50e3d10ae5428a8114d614046de43c7807a0e2a1b6c99b0029005e50589ff1422217c00b431d8bc20aae4ed8a2d1506005c53e42a38ac618aa0afc0db0456057a125c6170e81057e2c380db04622fe4985815f05462a8c06e8087010a2a9446e875302420d9c3a5814108c601dc12589cb0c0e5294408876701e2027c15583d30996123c00d84b3097e10aa155cfe308de43c2151c58701b608c45fc815f02da03741b38aa521361d2c1b18231063a01e406f88ef0a460f1c38f812d133a05242499307055638b41b682a28a472e6c00e91ad000607d40f681f30a8637342d383030a2630fc2b4812d02560484947893f049d01e68ee8523173601e400e474b82da128c3a54aa58882198e2518d448b0f036c118843b09e2116c0af85ad21d605b406e8fbf12022a942c285870cc630ca367c6cf092531563318c488e830d143a0433f867e25da628c0c9018e1cf2627c48b029124fe04e893f03fd313609a813b009621f2621c0df290a503a4cec4930aee4bec4ce46c9878e1c7c09686c8987f0e542b4849296f312cc9244b5188c210722d7c50b0b5d2a963a5858316f11d2e5a8874b154930f636582b88d9f11843674c3b83a2027260fc6c306c926662308998983306dc2474a49a3024e3415c412f825e092a4ccc6c30f31057e06d822b02bd243e0668c4a920f2c7c0668c4c8ac31bd41ef8bf507cd057e06d82310a66037c551831d09e226645fc88ef182a15ec483842f08b60f444bf93670d5e12cc25f84d7092613d4088881102be1d1431e85c5121e07cc05b8560920f036c118853301be23bc60a83670b6a1c7c60c897f0d5e5464524801d03ea) (ReplayFast.packedGroup 6 0x13b6086827f007605240938c3284e309c4136833782da30ca138c16b02da0d340868271186509f610c8b9a84e313b409391e124fa09f2069c0d302da13c461982cf069a049c8f0826d021a09040a4890d2b2e00f425a84c52466109422d86990ed509b63a9899e81a705b4619827101a605b41a6812723c21d4c4cf826d028e0cdc53388f7199610f4211d55d17ad0cde3a9899f085e05b41c083e90476192c213809f118254943be427182da30cc0b5816d0ea6267c086827114ce23dc665955d2956228a138c3810bfe113c11d426384c61402136c10d02920904776827e84c7205c3a4880f22762334a0d8a0881a7034c0b5816d2ade49f4619842f069a052c276812723c21d4c4cf810d04fa098c13689b3092612440f58283098e11841c087810a8a108a069c16d18664c3c0b5927d2ade0d340ad847509da049c8f0875301a60354a68899f021609f40a3827109260a0c1d2844f0d1909f6120828309dd0906043814882d71bf4191816b048a0494160812928c6487c0ea81ad021609f20b5c24102da1a1461982cf09da049c3a9816b021a1de413f424182da30cc0b688ad04820cdc21587df0662128c63248b9886e1da68888bda866f0d348f0816d11721da45d389bd136a13d419b880f102e52cc89d87490d3a0dd45e84769818a0c8c3b48712848322b41a691e101aa034c0858753024e05b40a4873b14ce24a447b824119950ade15b8a56919b0d7c59f4769824e26cc34b88c1271e1da441c88cc91ab193438848b986461bf41a6814b1171140628084f49173098c10a8302915b080c98745e1a02e11ec87945378a4a091416185e10a6e145c17e933a81970c64065489989b22642448c84f1dd615dc249485f843a22b213dc24512f2000c13d467f8bc21a1c33f861d05fa145c292933a90a7239c46c889110a51fc680b847921a91f3e25a93c68eb704d43ad453b90be14ec505478d931229523abcb9b264a007213ec34d029647dc287827c8d9f39a4507913b283639a45a4468da08e04667f190170d1a046478f443592ba10d2280c4db172913be367848e886b43547df8f8b09de43ba125cd4908822a0a115c50b0a0e1b5a03fc7cf1425005e38f807f002e3184529860d2abe29e405f8187930603744c58f3a80ff1c7c0ae8a5318c2005c03f8187049608ac5fb424b89ba10d444c8a788457235453c418794a60574630801700fe08ac0c38d20845718344358187145e29e20c3c75714f101fe18d8b2314f2183438f8ab313be559c9f58b0a802f31840c3824b14a6057403f8501002e08aa2e6d4970f1908ae234822a8a03005c03f82cb10ba0fe405f84690ff602c47b9407f802e24fc42e807f002e1404407913b262a1d7a280c883086e2692125c15d0496061c280801708d229f44e089df144914060ae8187049611a426e8c610a66005c543917b101e44ec445424b830e294c00b83f9017e13c448f84591f1602a49c089e913b20b6a0c3c5cd02ba061c6308a53049614043f8801714da1374a70877f22760a8455147f190ba22e2280d55f002e0b2c19c87f11212266c515850109423a145138a609457137415094e0944f1a5c394499b89ba2a045f08c42921313743a581630efe44ec1508c0c8fe3557c513478d89462a32125c2cb0a6613ac8e8807f01ba092c32286470c821e343f88a6c8f1b1e3453387f1819a3ec23c6c37f07d2109c03b809f0fe2242454045cd830e05742e6801714da1374a7087570efe44ec4cd45cd94a6057463081870f1a28ac00b833909ba173439381630efe0a8489d8a81283630122e6c757150617345404a2b830e05744358a2a945f1374a70877f094644eca0d8c029457128c6a2875714fd1e360ae84eb0f1a14cc513c71d12130a84251889d14fd1c762518d4a8197032c0aa418798c2057452981868c1f4cec1b241878eb22c240c3886b002e0b2c58e8ab10c1e128457f460f8a6622acab885a3089e1ca433586970d3254f432888590c12219438e8b1e830f21ac00b8533030e183c4558ab1121227f419d8a928c1f183c58f4187966a27ec0c38b3c921322ac484941e8c1f183c58c4a1389462cca495c4a317dd22868bc88a09253128c2508cf49203128c53942a186320a8247bc4a30942344245ec0cd1501228e2518c088ff7128c510477d894635323afc4a315711c9e4808a7c8b9b14049fb43f390b2218488f910d02c244b4a9d4287921227da0aecc110ff6294c630815d12562eac14383f31582137416785cd067a140439084a10d2e1ca437791391451173614383f31582137451a941f04c210f43359571186d0fce14388a312521c1426e8501176a4fcc742855b067a0c6447b8a1317621104065860b09ea1df43af92e72a760fcc2e6802d020a1c9c62888bc925328b426e8c6f283d228e1438aa915962b1c26d823513d50a1e1438c4b0d0a2174ab88497094230ba143c28709ba289c49484dd10d6228ca0f8baa944f28cc5098a2f10d60b6c515428795922aa4565868510d6136c55f84a1157a55c416d8ac682bb24ac63087fb14a614cc0ae8497050d1c9e5d48a27275230720aec72702b924a65d9882918bd1c9e3938c4a82bb24a426e8533092e13c46298a79175a21ac0ae941e925314cc5648aa9158627ac435872709b2228ca0f4617821a05221c7c38f1c69076616789291bfe)) (q (ReplayFast.packedGroup 6 0x3c56842159e8a095c7c341c387ea33320d9ca25086e2f9a0cac00f144a2f9c5df88c509e905ae41c8a76829715d4956410da02a11e486940ad815a0cdc0b6810d09461ea466d410d866e02b4185810d14a61ea40d2913b0f8a128c8f58c48821b0cdc0569413021a54444954119801e2ee2086cbc3021902b60a5816b09b606540d281c50ee244ec432880f092e128c27a84a1023205b452c88e1085e308c3c6876d19b6333466e833b01590466217834d10e605b48f087df0f1a29643b68cdd19b617bc2d18118832b003c333416b82da337a0a5c14b001e533c069414b866226a4198800f021a44445dc410d801e28f2069c1a5148a506c5df40ad8b4634242f792b280ff0bf42e1401799da48a4650400f84a2003c24b801680d32bac59e8e55164d003e069810d00fe003c056807f001e1a1416780d3029621740349561092e2f620a5c0d30296125c5f4414b80fe003c06984dd10d6052c13984f4829755cc25984b5101a20449038745180e2894220819481a705ac069814b00fe003c05681b303860d44435821522962c3a10ac5d31611070e007807f10d601fc0a580d3001e02b40e18af528320b6c57841c380fe003c34282cf136e0b320a5c16b029506ce16783230dfa030435441958d0a0b3c49a414b829601fc00784970366065426e941b283e1dc421b957310d612d42598d2d240e34820caca8b032a29e4ab99315096a12cc59841b380fe003c26e82db105221ac536419590d629c20a5c07f001e02b61a782cf0d0a55cc0578e05096651e4396407f80fe02b450f40cf93fe2f32065c7fb032a2862056c0d300fe27dc0b5807f0296033c5408201054229f42e888851506255c06587db173e02b418e40cf83660b3c24b84a119fe033c69c41b3832a06cc197838e83670b3c24b84a1198e033c66a41958a66061624b8a7880ff01fc0ca81b3030a2fc426e8bed08821f520c2c185045e2f2a0d9c1950366070c109c5331831070e0ca81b3045e1374a0f84411a8e1374a0f941b0ee251bc13085310b961bdc432911f086e110426e824b13563a143ed93f30cde119c2ad80c7131a1f9a0d9d41b0ef6218c3b8911f09ba507c0c281b30eda187c9ef8c9d175e33520d9c865087a0614167876d036619ac96f8cdc8367337c74286970de2331a0cac0d31562034c58e81b3045e034c9d48b1882cb0d441ae40cfaa321ad496394e502c9003e4df800f09ba033c11784a31256507c2208d44819f003c251818519b5003e007807701a61d7c06780a72836227c3bb822f0ece0a1c078414b80fe26fa086c0d3156101fe38e807f036624ac26e8235094608bc6a2407f821a034c44f91fd0ebe506c3bd8863045e01fa099cc51039904361aa81b281ab02a40538aae819f1d7ca8889a4801f003c16581b280df213c8ce856d07cd003e06984f11b92033c37e80d5001e04340b983411ac61d5c1098265029609a49358710801f0524088816b01aa033c27880d31b92003c0b981331ac601bc09581c30eae00745cd819524ba16b42d38b7b085e2e6c2bd84f108b247342e2821511062034408911f0e8a2e7c31e8d48842b22ac3af941f1349070e37e919d0ada086413482670e261c4426a83a682671bf412281c31ac609f206ac0d3001e05ac29d8883101e44ec25180d4819f13c40698dc9001e090413580cf021a04d43ab826d04e101be30895830eae091c0378132819f13c40698dc90636052413581b30682003c0b5824104c609c409580cf003a2e6c2a193010b4e085411440cf840213c4427821d233a033c283856d24fa0f943ad957708b610ec21a427184e21832135c16b04d50c6e92e883104fd09c66ae8b25093a48a465a426d909e124cab792930a1653ea134cf01125e40fa131c21b011e1d5a120c4f101a637240d9816b0482391c0604241801e070c12280d326120524001812d2a1a18341348b9b230a08649558ea508ee39c2060c2450252088c085400f84c604340b5800f09e2034c6e4834f018209043ab426382d6003c27880d31b9209ac1a7826284d7034c060c53b09464454506941f168d003e27880d31b921bfc12281290446042c46d956d001e1a040b2817323a2030426186c0801f13c40698dc9001e46a2134c53b0d9e537a007c24502521bfc111810b001d098e12095931735035606a8b4681830d04060872b0c461884259834484830874109885f1ae25302007c245063655b41a38fc51f5246843388519067e0874261800e8447053c4f24215a4fa0b820d9c4f101a605ca0b5c0d309e24662069c16d0476389406940d5a8362832069c0d3048a05b406a81b3058205aa0d9c24505820504092921f035a14340d9827f00764ddc136928a836709141608125243e06b4286865d036623e20b5c81b1865035606982c102da0354619414b84ea09a206ac1270c2e09b2069c0d301aa0cdc167816b02da0d34278812723c209b408693c1048200f401d84550bfe1f7c46884310c4e2a0206ac16d01a609c409e8147028630cc13680bf09e205b411d834d23c2052c02580d508aa46ec9f881198446194206ac26d017e05ac0b6834d23c2052c02580d5074a085408c842b0fbe0cc445c89010b9a1fea08cc34d23c211d40ad90470436046210ac42f07ae0f2c131849324be00520a5c34d02960854135427182da09c4276826d1865) (ReplayFast.packedGroup 6 0x345dd4699801a31ea34ac00d18d91a360068c928d0b003464a4681801a325a338c00d178919be0068bfe8cd300345ef4667801a2f3a331c00d17f9189e0068b5a8c4700345a24621801a2a8230fc00d16d1185e0068b708c2b00345d045e3801a2e8a2e8c00d1705110e00684428b9b003461245cb801a339a2cac00d1ad116460068d668a77003462e450d801a3002280c00d19e113d627a85010376400423c908c8a03415423c8ff489eb3fac81a406180c25352279c6070cd113c6362869489db0e149ad803d1d69137626984fa89b71c04381836489b316842d184972b6112ae4458a6c8947029c0548b40892f125c24e44a189a61c6a24ec34f26dd125e255940a8557148415542db8dee0b6a24ac00d17d511a60068d3c88cf003468a4267801a3112048c4df06621be46649497223e21945cf87db1d0a4fcc352847d0fce02441334465801a321222cc00d1a7d0b6e084845f27a6216443087e7221a0b6c58644418bde34345bc88892a5510f60068d4127a6321221dc6770ce62b6a131c32f06ba1f1442d82631a9510de21b90ab213d10de33586dd2156428221ac41926b510c60068ce30cee31b2215c00d179e275c6364407801a4dca1fec00d19f10fd67bb83bd1f090fbe339867716bd0e9e0068a7a871f51741b2435991022ce21a2c00d1a810d060068cd6807f003401f433f8d621e6219bc00d162d0c6e2d1825913250c5e00688e280d700340354315801a32c2041c3a5010509ae527826a8147003405142df801a125216dc67b07fa0ffc3fc894a859b138446940a381462f12165d229148d0aae09285948543216c89d831925ce4b7c8d987d7014214c44c642938ab61ee2111d55f02e5030619082c104460304122930902522fe2143ca4329ea31fa139c9fb04e62b2212dc90f04b5003624b871f001909f66258273819a2c72138c0a9179109b61648521272d09ae34f8a8e84cb0b24130c5210de5096e45e8a3284b3141c2278c74830b5044177818505ca1ad41ac8c1513661a0c3894195a296062416f8194830712f40c1425183960652127c5172a55047e08f92228427313c379420b8556337a0f3c2ab1845074618391ea827f166c09f40c1858203020d9c31104b5065618a8834815b12fc0564187865e09820c2c6af131d05760ae8c12826703f41274119816a0742065c30b0f4902b625b8590801f447c19e87db02661dba006c00d001e04640e28bf0801f128c006818504260944aaf84dd001e02b4510836117c62c3421b941c815b00340c2821304a2557c26e8497015a065406581b303ce241c0c341b391c22f6a0c3c25105a2079c50b9561047e19ac10540cb94f223845ee40ad801a0944109822f092e557c05f8355015a14cc0c380ca832b06cc0ca400f84a2557c0078a15176e08bc1434213830a0034109811884970fbc064873e8427287c26e81a52276203c13241e78942286a0c2c24b001b061412c81e7001a4e849e9400d801a061438e41e7801e25a20c2c26b04260944ab8800d001e0b442d189930a8a1424283866b030a0c5c3848861221a125c3068271017e506c18b95710cd61c24430910d034a079a0c2c26b04260944ab8800d001e0b442d189930a8a142428387290d2e02b413684970c1a09c405f818504a109c629985a3089e1944117862c84db27ec52181a5092e1dc453c88650a663a145484213801a084c12c826d09ba07144148d4684db13740078829190d0966007800d046b28f40e28a8084270034056800f0426269411a81c523f908d656d93a915ad084e00780ad04a2003411a826d042602b40e28b35115620a2109c21304a108d64fd81c513d90036128800d2abe09ac12c84dd04e2128c11a8895283d08d626e823504a2557c05f95710b46029c084941f1e9a10bc0a0889a84e3128c135800d092e29e453f8251063e003c16887292ae2168c11789070cba1ae428e93fd096a12cc45093a30036282212cc00d04b2128c0568b1b04a2557c05f8185814e061212cc0ad13ed08d6128955f017e02b4007823503ce128c26e82512abe003c24b825918e231f212cc2512abe02b400782d10e5255c411786970cba1a0c0ae818709e6033423493311901079e51d84a3016229040c2c2d11ee500360068663030a0964056800d0eb106164df800d84d60614138827d04b20944168831f080e10dc0f3800d04e5079e053941b0eee125c3d08d211732079c8e6400d863e00346b091cd0bc6166c496427d801e321c13884dd04d620a40c2427184d606140568b1904a202b441488ab0a662262136cad71052136c26c8add0a662b4a0c2c251001e02b44fb82d1030a0944168831f001e4e8c3db8a08830b137418f8a3f05b628ec0068d61239a178c2cd892d030909ae13584a1164109ae05684a104a2003c135826d14c60a4c1388ca5223e22741178c2c84e3003c639426d84a2003c056826b0942557c11780bf04da09c4299827d09ba2344a0f428788d2057213ecacd13c62c1a138c0ad092e061a136c0bf04a20b4474a8f7284d7128424b8a6104d614cc136825919f509b65838b0309b620a2135c465080e2c0212cc4dd105104fe35c813e83cb09640f242678b6e18543ce883c84cb245c27a4263a7a63222130c33d067230a2128c0ad2351092e0568ab0848f447c43287a7173d09061988b1e846b))) (q (q (ReplayFast.packedGroup 6 0xb242b042258c8e088c14883df28ce0f9c1e382252abe4c2c11f42238446557c9858d0d047f07441194223840a1c14317806b04461a0c16486f4844715c4382862f040a01ac3238223044a19f40e88365047e1bcc1638233064a241425d8243182a0a7c14c94bc84870da4a53423f8d7a0da448142258e0a18bc102806b12821bb4aba85210c3208ca111c7050c5e081403585dd0e6614844ed42058c8208120cac19515f9081697a81d124a24efc119419595362b3457781951559076e3fd8bd483a31a0c47541cdaa3e30b20e0c32f044a20620b4c16919fe36045308cef299e555a0d9c1af0d6e328c1998cef19fe210467d41af9b0206ba08acaff19fe045467d41af84022ad20b4c75d16fa1adc6518169035e303c1d08123184106be6bf81ae82d305bc1d084e7036638045778a550e5a1ff4a088609178e05a409b41b38eba31cc35b8123194506be0578456822b195c5eb408d86aa077457f8137000b1384197830d0dee5474420835d2b46059c59787c30f8a171c88f817b22760584973811502260234016800506d61cf439c82cd039a1eb43cd87bb0cb2095412141a38d064bd20beca4714b6274451b415d874e08c401f4127859e0c72061c1a522a2252a036c06d25dd02ae055867b1a9502ae05581710e5502ae39580ab02de0d62055cc990bda0c3413140a38d860934279406b868a0e9c23480c3014608c41d3806b0156034e188830b0d2902ae1d380c300d602ac36786b102461a62055c3a700d602ac37894db0d2902ae23483a7068a030c051822d01561b143d5870122761f140e840ab9bd244ec3e294f70681028e03580a30c4e188c2e880ab0e7e188c0e585d1061e187c0b683330c4212b46f440a3814608cc960806b01a60cdc09380ab0d621c744d441278cce19a438e947e81a71a64055869e814701ac37e831f045e1cfc9d18d6306ce0d8c05181af0362004400985130a22076a051c709017e028c7ad81a30d9e094433840a38146068c7b040a381461bc2061c469074e0d1411185ef2abe01ac20380c32616535c6b082051a1a0cdc17282e90e3a19ac33e83570f8a44ec06982330a4a22fc1b285970ca210bc22781270c4e4dd430f4127866e0d5c3e487970ece1f0c3d987b70e5201ec07780f1018a47841148137034215dc35381c121fa0a340f1823f0d3d030e26a81271c4a2414061412780d6557c16984070e3a06cc09382df045a450c30b8cbf284a0d7c3db81b10f861f1489d815d0346417c7fa828913520c2c0be90530d190b7e38e9111092906ce38e955f05a604dc16f86d1062a390419b849508b2189c0d9861e88b3557c1698459207a4e2c68644598312198c6f78680862b08b41af87c310ca0c5472a86810a761df42f14407aabe0d0219bc40706221a52061d55f00d60cdc0618e0b29ae343435494250c121974182866b0e220d5c36987c5124a44ec062815d116e19c49ba869e866f0cec1a0835f0f8a0cdc9f0850c866f0d7c3e1806b080e0c5413387f908b105164068336805300a40a24317862e1a12384c0a90e1219a2406c0cd04cd1b5628184588d8301ac35443ef80d61b020acc3ef02b22e920f2c50b0da9056638283ef0cf62d72055c0ab2a221a52055d51103ba10ac0558109061e07940ac4709814e02c4384416b83ba029c0b547fb83ba029c74a44ed88a6168c1ef86f3109a54da1fac433015213b41fa463f8abe4aea138c0a704e1173679686311e61172e31f819105b10cee3fd85cd0676172a3fdc331065a14ea0aec1a502b905f6185853b02fa1a02354c6950d8a259435447f9a2e6444434f47df861653d40aa81090d311f56a3e89dc8beb17d445a46c18d2a071436047d3807a493a3dcd1c7070a00f40a446178c2e187c09186268e5326a439447b793521bc23d5d4f50d9d1df618391eb286a22ba39bd5510c76161439b416386321df427186f902c51ea62d38b7b0b591e9e3d38ec31f4e06e47d047a78f4e3afc0dd8ebc8f4f06fc3d547a58f4a419c0dc90428f4b06fc0de902a8f433f0c0df8fa28f3f411c8358f411de1132e26583c507860eb4788407580ea2372105c30d0415132e26583c9076643421d7d1e9075d1e7643f90908f3311dc23c901c8f1b41740dd909e8f030b948c1477d89c6350a140d3590502151c6e04403a106425c2018f6e8e5f499403894228417251439741e783ce082c61447798582517a3b7c1f500291db627382f1039e074c4e4936e83bf0e6c9cf857109f906ce11f81b303be0d7a3b5c30d0e5e4ed43e2475f89a622322e7c04325c9058e2e781628eb7113426e4759829a106c693879e8cc7198c0c4868c8e7f099c11784ff807e0e9a0f2c7770eea1e843d881e4855310e41544169867203340b49334889318d427f8448887710ec1ac447fa0d23ff423f907c8d132dcc0e28b5280f3053426184c9029e01e4010411981ba0462343c06b074d0c76343888f0ddd058e18c890b0a92255c42c802d223e05ec0b0831d02c50f6e34489710ae50dbe1b7953a83530f6c0d4418b8b6223f2006c00d03151cae00688928e53003443d471f801a1f4a38ec00d19891c4600694c8888b00342224709801a29ba254c00d0951112e006844a889300342244701801a306a378c00d18cd1b3e0068cac8d8b003464f46c1801a3392358c00d199d1aa60068ce28d3f) (ReplayFast.packedGroup 6 0x6320cfc1d119de232c530408d97ae07441fe818d069e1ff46bf819f06aa0cbc0d1813703b651343e1911f175e328c35b8cfd040a023467f42059a1e19d463b41db865e0c2c017952328da00bc5d780c11945068ea2683fd282633f43e2885b1c060d3c3fe8cfe831b3404007ca61001e108a092c84d0a49003e0c68cff061a0cc41ae830d14c2003c3e2913b29ea068c0928d1709c6234c1168c2a83470ff41aa81a319461f0c4328e55026e13940078e3b19f5068e0d193e519f9068e0ed81a318e5076e190830d066229ac9ab41a3838a06340d1819f1609068e0c6800f1a1e298418384e311a608b461a418d801e33ec1fe93bf031a0cc45eb914b19dd06361fe818d19fa068c101845112920d5409b954d18e5068e0078cfa831b003c0148cfa801f067c53083310df20c2c1ae87c30f8a447c432817b22762bfc2719545034652340b093f3018e182ca0d89a917ae4dfc0aa8c73014a03cc0c69579001d07461fe816f15fd068e27187871859067e0b783fc8333066487c86df2201066637086dd21f50656377857d0de506366518183868e00bc0aed52301810496a7a8afd29ea05bc2804099896a566a027c4e50a0900a63178705013201ac2698029009e04942cb86e924724bd438986490a3a060c27d4125809e049401487050c5e026403593bf0eba051c0a180bf031a0574102819502122d3ca404195832a3de41df8eb6832b11b41e48eb082bb1c14317809900d600a40928195031a25240ae8475277e02fc02781430db2076c31784a9100220ac0cc8f431e923d1c29685530b1506667c784a9100220ac2368f7d0a7219347bd41958e0a18bc04c806b024a4efc05f804f027a050c168802902de1d7409b81991946076c0c68195022e3d4c2368f3c83331c14317809900d6134c02782d1024a06640a3802909a61bf40c6801f10a613dc1cd85130a2207420ccc2eb1cfe45b20c6c38327e2068a07ac4d301e9049601487050c5e02640358451088238ea027c04f0b2e1674382862f013201ac269815d0c9e13ec25f864b01eb4bd48b6867d05d226b2027c7050c5e02640358171005205bc9df875d02ba213437a86f30d06049422880bf0706063407a91c10276214c027813712da17740af81991899013e23a894d0c22067c02740f58e0a18bc04c806b0de61bd4341818d00520494228838309ee4efc217884d02e205bc3ae8211026e4e7c4a680f5029201dc32687050c5e01ac26993bf22da0c1424c8ca303b6055c3b88777223e1d9c5d780f113e503d60a0942d10a603d2108c0290e0a18bc04c806b09a61d740ae896d0d7217748b682e90b86131424792d315cd06364b0857e81ab03544b789f4824b1c14317809900d61bd4379884d02e200a40b793bf0eba25245be8137129a4e7c0c686110276067c092418d8e0a18bc04c806b0dea1a0c9df875d033200a4382862f013201ac3798949273e21345be894d02e204dc0b7875d093203d627a80f4824b132c027cee101e900a6382862f013201ac26993bf02ba114c2d189671292049432885e90bba00a437a86f30ac200c42764029817e05c44a4813702de1d7436c8147028604f41f493e9046608041c583e725560e94011912f011e15442ba8029009e084423d8f271e5e3c740c68ec484233b7476b8ebb1db206360728448809f08441118225009e11ec8369079031a40c2112cff71ff603a42244223a0ea11ec7fc42118422089423d90e921ee41341118fc0844b404c80d8fef1f32088e0dc829c842306f42c9874e805308441118051044a06f462b80291e7d08967ab847b1f19088e75c847b1d5108467b2847b1e9d081610283c9077e3f72102cecd077a3b220e8c39d0022004c479412582ba17bc0e8865081eb328c5bf8b5506862a6a04cc0f50bba17a4132809909a603d432485970a3a566c3864099824a0b1c07a85e90bba148404c412582e603d42f882c90bba17a41a481250556244c28e81ad046503d6164815d01ea2cb41088905096e51741b2859704c103d6108815d01ea557c6b094d705ce0b94174933b044a0d9207ac0f504461a0c1028264844b09b4119422382ba081432892f50592558422a40f582ba081432880f511aa1c3c174893081eb057411184b70b86075c26983a7096a057c28882050ca202fc07a82250e120b240b680dd028a3cda111c15d02be1444102865101ea45b49fe82e90b861314111822588aa08940b98141024a488c39d422588aa089411f8173024a18a211fce2d114e45f2112c3e529e205cc16481250fa5088e0ae916d27fa0814328845302be0b2411982e905ca0b9c37986bd2b3e04dc111821b24fe0aca111c0bf04524614111849903b5088e7b484791ea10816108815d0b3a193c2cb8365044608cc10282fd09a6170c25f84fa844716742cb821106ca05749fe9575045e0d8c16384b70dca0ad417b85c2842319f438684b50e1d0816119834703ae170c25b870f22da1bac37282e7237907462cb859d02ba3434a6b867d05d2183a0aec64504461c14317820500d603d432386fd114e0b2437a86f30d0607449cf852107fa1704265822502ba0c9448284b302e60d2415682112a85089632382050e0a18bc035822305921bd445386f3273e07441fe84cb00ee0e9c11995972abe0fd423342238e0a18bc102806b0c8e088c1ef822506fe)) (q (ReplayFast.packedGroup 6 0x44649ea40d382da01ae1a0803f0d0e034c035846506761eba035c687007e01ac12f8681034a26a43ba82dd0f62097464885910052165212fc06b0d0e0e9c069833106ae1f1489d822d034a506c34f406b8d0e0e9c34a81a50eea1ec41f786870d2a0424069843104be08b4215403f828a05cc34383a702da18bc130803f030a01ac36087050e560fd2130c62f02da1a1c01f806b04c205b43438137074e00fc317806b099a17ac71280d30e220d5c3e2913b0fbe096418244cd8e0a0e9c39586c107eb1b1c1fa44cb8f1a40ea256c4d1259512662b385ad0b524d94ac6849889533ccc00790cc887b10f417b800f216d0c3e2b1830e894b129478282f72161129600782c71e1d127e243939e893313f424e920e892b208c9cc44898b8a45ba234ccd91a6a351c5f680911a910ff65c98b9517160ff4a0244679fde3b640dc8ff888071394427894711850746271958a8207100c0e8810288931af409689b2872746ec1a2c34521820c24786434584d6003c78f42678d7a26ca01fc3a7007e0d041c9835e807f0e9c01f8341074e4b041a28267222612521a2c68708ce2d9c1a2844908c9119e681817288b306141694407880e0bdc78b82bf21b511560d2913d06ed114e4a6801a889f111422a444b828e007a224c6d5068111160a28453089e119c22983410d0e0e9c06993f4871f15cc1c7410d821a11ec23b900c8887110c23d84771f2d110e7dc84791f35110615a8eb6887b3c341638f1688673ca41998f0c88471b9c169441188223eec16f8fb688230ad41748fb4880f3ca41748f16880b3ebc36e8fac87cf0f9c7c182c71ef10f9e17483331ee9025e04b83e685332f4c14c43ef80520fba200cf1708ee3cd21fecd9917210fd60e286f087cf10441fb43e38132139420e93f0879300f41c3850725a5054607480e729c6054218bc5570dc20c5a1b1c09911850c5e1b492f906910c4e93a837c861f016c14586aa846347cc1b5422f902a11e43ce420f88a625220a2c145031305c41d3414582e200360a2830f0e7e0034189822f062d00360c482310c460c3c0b6800d0e7e03340e58363041e207a0c4c30f03120c5e1188494841f447c10787db0bc50c3e3438464828b0514aaf831704620514aaf866f061e18540c4873f045f029cab187a3221a54e20a2c16d02e208c41e480a9045e051406e80bf06ce3cda1e4c17108cd0f165398a210bae2a321e1cd2f1ad6175c605415d868e05721dfc84f0029045e08b952d23d50ef690b8b768413197410443b98e8e0d7a1dbc14f029a1cea1d9c34b29710ec625a89b3271a230a1d6cd4f1afe312a1d5ca05087e28421d4cf8108f23d521d2c26b21890e869d3922305a50e4e3e2913b29ea119a1c8d0e3058e433a040c3a501010e0e1d2858a86fb0e942c7436b874a11121b4c3a509510d661d2844a869f0e941be4349874a0e4a19fc3a507210cde1d28442801f0efc0074333877a003a03dc07b001d0c7e219800e863b129400743158772003a184c3c5001d0c1e24f800e860b126400742f78766003a174c3b1001d0b7e1d6800e85ab0eac00742c78752003a15fc3c9001d0ad61e1800e855b162400742ab8b06003a048c657012108fe3cc823e82d720e40b5429f8642172a0efc18503bd02b626680ac835f15ac0d7429d80ae18fa07dc48501f506a62a081a885331d7c343428d89d613c2144c7150d0d07360e6871684e71d74343426d800e0b5212dc66d12f5072626d81c884ab474caa7801e83b3096c139418584aa504c55284eb04da13ec0c284d90c86483c94f41858d6a1bcc09e81d904aa1ad437684eb04da13eca098aa5030a191c15f426d84aa2a9427586b5096a26cc246807125a213644e9426b876e003a131cc87038a33a212ac255074e098c0ec835f0f8a216c21e4263805200fa130c69513a21b1212ac533068107660ec94130a6608e2098d16d02621c3a128c13727fa1832126c2c92339090e3578970847f403c23d90d8844b2a7c0668b4c8447012493788fe842f1f3ca95842909220fc460f42118906122420e41818af201cc0c0416b82d62f9a08ac217022a2b1479b420598aa29fa0edc7a9003f007c1f4800e83a3101465341cd89a61a1a0d9c4c508c630ec01041af87a2520a0d1c6730cf6326a0cfc67f05860264aa5833f0a6d06361358a7882d32d4428b411581ce0394757410787ce132c007410388063d9c2008f6a815f0f8c409800e811b214c007404d8be61144abd400f809a003c663404d82e20ff2007c00f1a02023467e80af065a459c0268cfe811b0134057808d0c5e06cc1fe404d815e0234026862f06aa2984a8f8237261633ba057c04d185902360c683fd011a360467d408d815e040c534804d1452023467e832d22cd040e02680af14520cb41fe8a7d14be4efc8a58a1a815f01340e68cee811b0634046816907f902360468a651a2e533ca7a408d87fa0634026808d035e30c2046cd8107f9013608a8cff07fa06341a7871518e606341a783fd09ce1cb4304819f015e33f404681db014e068c6bf842f03a20cbc1848e350f8a1f2489d87670e8a054407880ed19f625cc0838103009a031c39b41db822a06341a783fd03a20cbc0468a690e2a28e48ac8e34822b1c141fe818d1afe07440ad808d03ba04520d1c3fd031a35fc04681dd03a2056c08a83fd16fa) (q (ReplayFast.packedGroup 6 0x320b9c173001900c6018800c827304e400644ad895a003224cc499001913f68b7800c8807100c00643e387c600321b1c36300190136026800c841f083c00643bd877a003227dc8c300190eb61d6800c833f067c00641818302003205cc0b9001913e68b8800c89ef4bac00644f3a7860032278c9530019026604c800c809f013c00640f581ea00320efc1df001913b64a4800c89d71d6c00644e98eda003226cc4d90019137626e800c892f125c00644a18942003224ec49d0019139e30d800c89cb1ff400644d5927a0032269c4fd00191346424800c899b1f3400644a796ee0032244d2f500191196a05800c88c735fc006445b9b020032228c6b70019113e4d1800c889b2df40064447aaf6003221dd0ad001910ce71d800c88634f14006442ba77e00321fbc4a700190fd690b800c87df489400643e7a2ee00321f2c4e500190ee6273800c876313a4006416f82de00321d5c45100190e9e226800c872713ec006437389f200321b5c4f700190d2e269800c86731344006432384d641fa180c55d01350bfe4e2800c85970b2c52e42f595764ea459e42f3a3224a3a127c00d1c761144127406180c2482a178c06725dd02361f2808c85db23a46b98d8a85d7563429f86ee85cf41144964045851e011400f42c39076001c97242318ea21fdc1b5418ba366062c96f409b84620cfa049c09b012645da13dc70305fe0c0417682c30c3a09ea16ac95925cd0a9623188c284ef2d740e28ba484c342142368fd681ab05ac1b080d5240e4cc490d877101ca12aa0d1d5b109fd05ce19293c322da17dc32e897082e32c345de40d3a1ce0ccc85e406ba3ba09dc0358999137204b4069816f09ca05c4152814704c2050452484930d2e1b2c0b98e3b0b5a068c16282e908de3f82162c46f1fcd068e87082e921f105ce22b82fb058a05cc87082c7219905ce055843b0bda05cc21f81a282e719dc64540d381a6116c0a28172854b04b416a82a505ce101c21e82ad8fa651d2152c2d502de09dc03589b9025a0b0415282eb0566101c8568887055a4b448c3801525ea023c3658159226206641028fc685d74644249843d0a824b8a152c2a529e50b9e8c08c3d230d0b5613b806b025a001c16a81431c5a316417382b3080e42b48c088b085cf51d421e9181290622c216ac27700d626e43bc8447000e0ab415942c58a3a4bd2159c433057e003c86342ada15a221ca3a92f5080e460400a81591e660afc87c4277825a0034272804f06c613ec365938d09a2461c1c98007070a007a13ac171028a13fa0e5c30905be09ac78141aba11a06a483f4117838a2802056c3ab13cd02460488e77057e361a048c309056a3622035c091001b0e9c27f800d00d5025e43a8238812302444dc812d012e0b041629353284a48e4056849307820232056c60709a650949a984e5230202b4248861308c2256c8b640ada30e004426986fd09ca0dcc1758325090e0fdc71d823a812f024427289b9025a05240b89347022e023400f918109f20ae436186cb230e0044716827504ee544c0d582f105e60bd424380ad0fde45d428483f7012e38ec0ff8236822f045c0e584930e820d8a0e5c53f2302463c2b582b91c5a169436182ad0c55045e27281172302463c15c8e2d22de18aa08bc53f0926123c361862b096a04c2048c4e5137204b41d884fb028e292424986c305aa024448887410261024616a812d09ca051c524848f098a124c36586c3076226e404885f522da04c417382e50a960acc91f916081230b5409681471492124c36586c309ca0ec427d816f08ae1ee408b93bf05ce0b9405f82b322360f9c06a81cb0122287a16ac12d028e292424986c3137218ac9d5825e855b0c8c08b42618582050446d827f05ca3bf43ec41e1a02211ec87140d7941a1a6c508403188521f3c21381eb07e200c446140b18656459a048c09101620982048c1cb089e098401f816b028a295c1008445140e051c3278091055a428a048ca1d03c2292c5398139114e035c0488a7883c32f0409c81e101ad098601f814503962a0c52c833d1d31072e0e0842f028a01dc0e583b91795072e217807712b254e20e0c0a9014e2f6a09cd3bf00520d8206bca750162288a066ca03140228445068ad5141d00fe01f8d7f02b6466201fc2d5027204dc270803f088a035c228842f03960cbc0e08c39019a387c03d8b80838310bc01f845105aa035c09c81370396139c0e094f50ee2447c5d78261182d070621781c08397056c61185f9199a4cd43bf882122762f2caab93bf19b904e606b82d502b600fc228842f030a477409c85f9199a20845e593bf0fd2337209cc32f299604e20e0c0cd117504e61978ca91872346418580cd03820d5c0e587c517b6216c9df93991a35045e26986b281af0b5452c803f09ce04e4304872d05ca114453680d7277e2a04516803f09ce04e4304834b149a0c3401f84e70e5a0b54194811681af0b5452c8a2d01ae287c4038a8081af00fc269916d0b8a035c50f4139807e139c09c82618c8e0d2a09cc03f08a20b545368339017e09843238dad145a29645268a1f100e04e406b8a81091228f219cca2d007e4efc19c8a8114b2293418c8117868204dc27081168683061419dd16714fd0b560b8803e84c302c450f425fa146422416a909284bb01ec1dc40d381a613fa0b6c4df0662) (ReplayFast.packedGroup 6 0xf3c044429b8c6e0df214bc5ad0a2a0bac4e6428187ca09c625b839282fb051c0a0817c84c30c2c154417d9fb611b4844416982fa0ad40b4417d82fa0b7c13590b282fb05f485c41ad835a0b1c19990da84970024008808883d306b4163846d1fc106b685b82e9218d05fe46793f282fb0b1c868416985d20ccc85840b196de2e1c5c280b116c5054e0b481532b2204f41b1415382a605fc0d6951702f906b60bf816901220f9422692910926123409e813b08c21a2c13f85ad07ca12341f0935929ba1f3a0bfc16901220f94276817f072602641b184b7091a04f431586bf05c2271a0bfc16902a605fc0be85690b5505f61f2817c82ff13b43a983e50b3213bc26d813d027604ac1f0816b02fb0264246416b87ca1214315827f26b202848cd4169826a0d8a0a9c12d06c504be0a9847281a7050400f40c39a32352c62d8d4481472fbc8888cda81430ce40a7914481230f94280800b04ea333413a800b14b2171413a800b09da0efa03ccccd14b210e466c400b8016171403c84ed11960cbc185835d0f8a216c8d98d1a80f313b4051807914da29f414b8a8280f31134005832f06822a02005c16f13ee02840b78b1f00f2002c0b782750b8a1134579809101a62c42048cb1b01a6140c0b38acf0812267203cc16f04ea2bcc050800b02de171403c89f913fa11344fd8549021202c44f6840913dd01e604880990016028c061853d025e01e41ca926080f30ce41f2848d07c214ac20984210702136c03c84ce825f0f9409d839f091d030e04880990142028c0b78275163e04bc37f839502d204ec0be80c282d30f9400f84210702107403cc0791ad902461f280990016028c01785ad025e05a4048841d003d05a61f2938d08e104be27d813b020d036e05889ee81a702a44ab8b1c814309d40b78af301b605bc1f284dd1639002e0b783e509ba002c58e800b030a0f9426e8d4f067a1be400580d307ca1374051827519ba0c2ca65944d0f861f1488f886502f644ec3ed93f31a8e0324063860b26fe265c0aa80a50f5a041439c400b81a61714005812f06320cf437b83e512ae15248d983bb19e602840528859223e265c0bd81050fb616dc125412f8016061413a85c502fe337a005c0d3030a0f9426e80a3001605bc13a85c5025e2cdc57d8c5b05ea2c4c0b3832906a2148c096835b122606b44d0412f84ea05bc57980db8b8a0cc40b340d387ca13740b782750b8a034a016c02d15c1034e0c28a81063246cc431874914b2526ca2089fc8147002c13a85c507ca13b40b4813b0c9610cc02783630aea028c0c283db0dea19ac0698a6d01b60c64383886110c644343a488f1056e526c0b540db94b607a451140d382d20504a44800b0c96028c37a84ed02760f9412189c30a3e1d4c2a2866b0866013c1b1857507b602fc13a85c5025e346c05480d30eca44ec06d412f830a23c40b5947304e1034e03b80a901e203ac18f80c5132a1cea051c3e502d204ec027843329120504276800b02de09d42e2829b04fe028c0698c8b025e0eec567412f82fe0c0a069ca4113da290c1248a36814705a40a09489001613b4140813b009e0a6c13f80a313620982051c4ed04ea0c440b481412912002c140813b009e0a6c13f83630aea0f941c984bb097212dc219864b00ee034c19180a3025e15cc39d80bf064e08cc43c8d27018a0e9433b84cb09463dc21d2c361105d0c8e13f8eeb064602ac2658b90864719dc13040d381a619dc055430398d217b43b9429b8a8a45d2069c0d3056a0e92140c16907ca00f42a3821387ea0e4a066c0cd13cd05a6325821302d2151c276800b02de09d41f28393013210cc19193e326b20e2c0a4808f025a100c770811513ce283c5068a05049319cc3b5421382d2002c1f2843307264fc419185a3042615820b4c64b003d025e09686c3009d002e04b864b028e04f42828159012e0f9400f81070a8e0e5c26d800b2862145c90e81688017051c09e850502b2007c2a381070016025c276814302de09d414d82c1109e0924a2a860524ba1ccc2de93ab27960e2c0478229046509261f28573064211840be82490922366c140429b828e04f42828159003e151c26d800b012e13b413a82d3014615cc1b283270b7a39fc14d804e8017051c09e850502b2025c276816f04ea0f942198d5505920b3c12185a307b60e4c027832727d2213c00f84b90976465c2a3800b06ca19942de8303065214320ddc79f0f4e03940738eb71d5606ec756450d830a02b400a84a31d321a22282c097028e141400f83e508664fc2282c64b012f0f9404b850186720e4a0bec3e519a1030e4d0823a812f05bc13a85c507ca025c26e818505920b3c061817c84c7345c131828786a2532a061c287077e334c0618c68877f0eec66e428786a20d7c3e2913b2996059c6988601050d05f65368a7d150a05f4198884113f626bc52142978662210454040ad8d2e1ba405683bf020d025e1f284dd012d068e13a823a82b330fcacc4097828e05bc13a8501003e041c0ac82c1109e180c1908547259e365c1c58281011e025a0acc1470a02007c2a385fd0b7a4b3c41b84db0c0605bc13a85c5270e0e2c04781a303f21414169815901c20a5a282c1f905a63a8414b4501906e498227fd2d901590c8e02391968127024c16f832281274204163908a801b024c00642a5854a))))) (q (q (q (ReplayFast.packedGroup 6 0x282022c44502f2007c06680990089033605c92892ac101160bc8445003e011c09a8107072e56640b784ed01220f9406a833908b60dfc26d80a100420364085814d083e085c022806f1dc2045406640d5826a0f942488179088a007c1e08697008e0404acc838b0a120dbc07991dd02f2111400f827526b2041c1cb959902de13b404883e5236208b405f84b50ade0f0c06a841287870f0c1e28cdb0662028a25ac0bf1686104c5c840f3a3ba0244079893286df05e4222801f04ea4d641e0816f09da16bc23186c901ba3b845c88fab044a07644f3836f140912964f8914f134d0f062a584450a560f0432e917512c213b436644139f261b847c743fb939e03940748ec487773d9475c8f8d18ae3d2a149c41303120a4c18fc27502de2bca149c331031205bc4fb94cb1611062613a8189067a01e4149842b063e1da4666431f831201e4149842b04ea0c7c1078137048e1dc4a7a81c285330a6427e429384ea062403c862f05260cf46668d1b0cda30e4888822d17b50a4e19e829329963372149c33d09c61be418c9557130a0eec37d87710ef617241fd85d510d205ec43187e70e461c8496f86550525128e6668d1b1a3210fc3368bc1108a1a5c34d8c39195231e411e860c83130624536807914b2082c53f802915021bec49b420b94b2082c9f28a80841729b452c833d0856452c50f4079885e030c0b7844d0416128c03c89f708722c22251ca830872347203cc42f018609d403c834b074a04dc24fd44d048e1f0a105c27500f205bc68b8a7d11962c62061c0c304ea082a061c0c304ea01e2061cd1714da346c186816f1612127c19794410f8a44ec97380e52a3a18340c291670185082e105816f163229f44658078841710e403c816f0415127e21c89cb1a362c2468e84e302ce233c239c6330e45082e5368a7d13ee082c5404471807a051c0d487890de9110e2aa858d23ea016a20ec8971dc50c5680b8315203d104e68e831f1505100e2b3918a87b7283c33d8a00878f3b341748eca877f3b4c1998ed8874b0f941c94391847621dc11c436986fe0fba106c20d1e5a0bdc86e407f8c8a01fc1c78232841b05d40078f2c82eb0efc106839106d246041d283c707b64d3c0ba43dba30241c419c8e8f06124394207837d21fa0f6c9be825108f640621edc5631d1e11d41f284cf09064064145805b0f2248ac402944310123f949a390f4878f0d6c1d2c20d218615ac9a090092a9e11d41b4918120c60efc19c83911d1e0e941d585ad0db207ac24390fd0b52150c86490410ca606e418741eb87ca090c1f881eb2b1a0d921d2c3a506d10efe45990ca874b0c2485d43919cfa393c2a086ba81eb244407a4369841a3c24790835b8a82463c0038388841b3a3c2bd82bf1e12363415a8f1b06d23cac9a38ecf0fa20ce4207837d230243f477a835b08ea0f949a784cf02ea120c1068eda86d30ad478d8d8d1d1e0da487e838586fa15d48c3800707090df619c840f093d0da615a8f1b1b1a15ec74788b30672103c8c08ef506b611d41f2934f099e05d424183411db50d6e128937d08f63b6a1a0c6db05c10c9e1938f1505d23c9a193c2f7057e4362191c31721d20afc78e4317856a0c24793430386060c2417b90d486073c5c16f8f1e85eb0ce49ad42e18ca60c3a163c57f09a50af61a5916c8497092c0b79126856f111c13a82bc855f10cc02684bf2b2e13e20e5c1cb09490a965ca86a716c9018e031861101110516152810d028a05bc13a82390476073c40e856d0ace221ca3a934f0012001c3c09502854b15a41c8429b84ea04da0a2c1450ad209ac16f8309216a06a478a41458ad2434c17b82c71e3a06a485f410d8ad20514327809905fe04dc14d82a5021a434c17b813b1e390a9614d81450ad2193c04c82ff026e165c325830704d60b7c18490b51e2a490448a813b086654ac221816f2b2e08161168204853705142b4864f01320bfc09b825b08ee43541848f1684b704dc0eac147035704ec11741a193ee0dbc54040f3868e106c3ec810e80ff0d94292807e80bb280c5b18b6d152e2d8412d8b6a80670174079803282f304ec0be82a9054a068439d808b02f213ec26481a909260de40a3814108ea07540d590591faa400447a889101e6017481b828500674a040bb80330d59075609d817d05520a940d0873b02f213ec23084c9098e124c0a38141053641547e9889122360abc94b81d5254e0ada14dc13b02fa0aa40d083d901220a9439d817909f6132426284b50926051c0a084750aae0a6c448828505c22fd417a909920063f5c98c805d24950bd618b805d08de3f2a170c57707ca0dfc0e491d902bd0a6e1ec84751fea415c82d805d0c6e0c5c82e8bf507f21c7a0d0c17902fa04ec15481a9028e01ac448905505d241620bcc17d0352051c170817905d2428a0bcc2e10aca017c0bc813b02fa0aa427d84b503520a942498147028209d423a83d90e760d2404887dd03420c0c80041a188ea159402f83490fc21ffc1b487e310560f640d081a9062e0bd45fa83c726b2429490d84cb0a4e0a6a17ac6d900be0fe41bf84ad016a0bd4852921b0c6e1c7a17ac2f522e90c0e04581a91faa03cc2378735213e00cc5fa8031206e02d492e42e1827605f4154803d028e05047e982e107b20d8a17ac20f04750b863c482b788de423a154c03d00ce) (ReplayFast.packedGroup 6 0x29b4270877f10b644ec01f845f1c06069403f8a7f147a0b3c3359560815709d452c407f863244ec42d88d702ae0ffc383404b84ea296403f804b007e05bc22d80ab13fa0cbc05682cf24d25582056d167151d02ae03f830d0096025c6f78a7e812f00fc16782a72ac101fe025803f08b6010413a8a9114b60c2c6f78a8d0b460b3c379869702d901be09d84f4809709d452c803f02de116c0208009088a09d402585a30636051c6aa83e925560a3c00a8117141d012e4d88a850662012c5978a8c8097137c34d843f0949010613a802902de29640208203093627e44d78a40808300fc13a844502de11340208a83041627da020c02914fd00fe020864f001201041d5803f23a6248c159403f80120a6c203804b00de101c01f800900820eac01e838703ca0752037c1ad00820ee4203803f0756002401e83870c8e0ecc269403f801201bc01f86f3273e101a01fc06f007e0aca023c3bf057e119a01fc2c9059e0b440378009008200a430683ab085e4654491807f0dda011c1c38507045605bc231803f0362025c0558a9913ce2a7411288ba808f1bb48ca82cf000e010c023925f012e02ac05882bf1dc60f1c75980ad1e2502c67ef90431f06435c056c25716ae02a450040ab8f4a107204bc2e908f20bdc09e8ed881272dbc5ac8b8114122d9418894da80ff248c211854b070e05bc308823f05d208fc19382bf08f63b52037c14700820eac37a806f007a4ef2037c00923a6012e0a081e880830024025806f08e2051c020816905761bca020c04b00de11c400491b9055e167409d8275026e19140208519058e0a4c3f840418c9616742cb807f097e0102037c00900de553c181406f8012041c00f839d25c2001c9e68650809b0c2418b82b508f63b62024c79f00921e9a025c2750012013403781470126210caa7801f09a24b844918651089e17cc92e80150095024e0378147060501be13a800900de0954049806f815601bc04b82b505be436a04bc097015700244219265055202ac9a78ee081570aa49cf9265172210dc9a3937d029101be03780ab00120e741cd80070a0e0e22055c06f012e002409b810702761fc204bc10d24c501be00482550125013e19c8428809b025c027806f02de56042088039009a0224a6c82050012013c04b816905ea49e41838250812f01bc01c80970176022204bc09708420ada04bc04f009a0434931844680df013c181404d809e01bc0269597060501be05d92dd0396173c083404d809e01342388302809f002402789270be64b84aa78650809f02ec1ce404b87fa2dba004c3e50866012c00482fb2376101c00480b91166012e004804b02f20aca025c64f001205e41a2404981ca039c220404596ae4dd45b140418b2e193c138807e80130f9413a8445041e0024020809102de05e409e814302b210cc1b1804f072e01140c282cf0b460fa435e824d0ca24d64a3d8b1506a2143400a822d17260894597846f1f290116004813d088a0e9425b804f04ea05e40b780910082083c03780450096118c06e85f9012e167c0244097888a09d400f83c1296e336a037c3e5086609d40b78041008a083c57c8af715e20c646f4877b10c64e72025ccdd19be336c27181c5273231ac42c82c110ca4e5464e4045888a13b40b7800904ea01040228463009601bc197809107ca353ca26868f29961f0c04f84a30f9e481a037c32f22ce08b4051404b963a01bc198804a80df2cec8b381c506a20b0456e404582f201040b780448097459c58d404581ba1114276835f0f8a44ec42d804518aa380c0ec40459f7e3b1c074937e808309d452c8041030a09d42228009027a050c276816f23ba05e4231809901ba013c34b8363072e0e9425b83e51142046c16983a104660d7c74c87c50f8e027c89d885b0e8630ec53f91050dc60084701857b03220054507404184ea1114004816f09da010416482c1150a2a2419889d5067a26c4597860114850106004813d02f205bc2228275008202e42d183e9009e4d640564041888a13b413a816f008229641a88a7f22ce0c2c54181d114a100261f28433001101064fd89f101b627e2004c44504ea01142d1816f09da024402080090162012c27f828716dd012e2cf84450095002622280450b3e024413a800900970e9425b804988c61914119945d0bb10026222817901560f841cb804100de0024024822d0ead0126222804502f202ac1f08397008201bc004816f04ea0d4c2cc859f088a0e9425b84bb0c8a08cc1c7801d0cf207b40f894c08083111413a80450b32167c04883a5012e12dc03f4009888a05e4055816f0122002404780410faa1114025404182de11140bc80ab011e0f841cb80450b46167c048812d026a122c03780490096010400e4049811e0124020804b822a040c5364049811e13b402580bf0092181c91b829e809313b413f804909da08b4112840504ed02ae022859f088a168c0bc816f079a0e2c9ac8153000e010c3e9812d00de13b4047801d022a01265018a0f13a22802022c179088a13b404883e5020e007c0228149025a120c24580cd0156035402489471dc21bcc02180d90c0e48dc14f8b431ee5036621b8b9081571114083848b0906007c27683e50a96153cab0843704fe02ac4a38581172103561f28445042503362228179020e120cacc801f07ca50c41bf887d09b6)) (q (ReplayFast.packedGroup 6 0x172056c3dd0a35029e285959c812f2d8c62d8b6a81270e9c1ec9289029101ee0048456809702a458940418566553c21e402982f210bc020802909321e2c21e92a906ce464c8c081b5035e521c98581cf04521e041a6809f09520b3c0258a8919ba01ec16a404b84ba11bc0d0402982f200a4020c2b30dd60a5c01fd341087900a615981470f1500660e28b92801300fc00c85a3088a002401483e912063f3a014c03f0032168c13a8445012e051c16482cf1aaa213c147802906fe005404940298032025c167828f007e11140a38d550592213c0258041027a168c00480ad077a0fd405c80290a261464956917d019a209c33080cf0842029c15287a70f3e11ec07380e51d51033e00c803f088a0e4c26184c1097e168c214865129b207dc110862c819b00fc04b81470172111400c8d55001202b41de80290a264ab48be801307ea0e4c26184c1097e0b3c16485a30d2e199405384290ca253640fb82212489029e147803f088a00646aa884f014e168c0b78275009601042f984210376033454c8b7516c20d0c5a940cda80a2d2c4548b6c8053006416782c9007e051c014844500121a4c646882681730e2c056c019012e0b3c01f81470b4600a42228009225e144c2958693104d025e00c803f088a55842a585a3015a0a441c58019007e1114ab0854b0b4602b414883f50726135c25f83bd1aaa04ec03b866b109a0264014816f04ea264c9d3873b0172067c11685250ca217149f18879018a09d40258041014e0c640048f390e0e216488f8097291a033a04bc0a7003205bc13a8abb012e2aaa05cc119046502b600c803f088a168cab0854b0de61a5c42680a702de012c020800925560f3c2ba83a3225e45f40a483bd07ea004c080928923561b5c1c9810f0a2e093c29b8ee109ae544c328809f044a0ca43048319127654ecaa4877102a221943928aa6814f029c0258041003200a405680a91a3502b60568275003200a466e40ad8d1e02b2053c0ad007e00642d1802902de09d40258041088a002419c845b086612fc12c80a7017210a4328947b019a08b40f9827d030e523c3bf878322761d9c07580771aaa06043d3937f16e5033601f80190b4609d4222800929b24bbc6aa8147024a08ca05cc03f0012006412c80ad0b4600a402580410bbe17cc1328bf1196e53fc5d740a7807e0064219802900960104222809f2a5617cc0538bf0815b05bc00c8029163900660b7803f088a006422680ad163a02e40568019007e11142268719009601041d6830b059902e602584e1015a00fc00c8445089a118c22d82750082309c05c94e0815b03340568054819b0334124830d0096033400c846308b6010406a82cd1881035600c846300960104054937f0ee2447c99a8c48819b0064231845b02de012c020831f1636380c4308863221a1d248ed94f5157d02e63bf913b04ea337413a842b038502c613a8cde80330064056c49b0095006600c805584ea336a00cc16f0096010402a842b061602b406c80b906ae1f1489d8019017e080c06a4019807e012c0208055061605bc05680d9017200641ab87c90ece04f40a181470162111426e8009089e033407880ed208e0ea47aa80c508f606044e78f630da214ac95181b9058208545ae40b9813e113c09c4019807e015400c813b0172012c215834b0012035c05f85ef1a1a0964098865d045d035e01f8055003204ec05c804b015a05bc222844f0752033658d81891a99006602a803f017211140838599053205bc05680d90096010421584dd09ae0334227809f0032542c06b40d9865e25aa06bc0d702c226a456c40d78efe44ec06ad41b02e1033602a803f0172111408383e10b3e10ac0b7804b008202fc1c5808f022902e602a80b1015a00fc22284dd0012060405c926501a23b845c840b9807e111402a80090172007c5bd94230e5e0a6457240b9807e111402a84dd030209d40258041085602b425f830b013205bc0048077010a021c0a0813b07aa0bc44818651057217bc1198351017e0d8405c80c510f221d44ba40b981d61d9c3e48356816310ac1a5803f088a2cac92e84fd053250ec5bd40ad80aa012c020842b02de02b40589511157502c64f0804a815b012c1858def00960104a2687c5227601fea0d8bf280ab012c03f89e10616012c02080ad00fe05b4197835d0f86447ca1e847d02265474270862f00aa352a03fc0ad065e012c020862f016201fc6b540b1815a09246a740ad82de012c020862f061602b459d8b3d06be1f1442d939c815b0c2c26f83311bde231c59c80ad293650140ee8167165e1f0ca6586a50d4214c4432878f0e4502b68888ab880ff0c2c1ae87c3223e50f4089951d09c2117c02ac30b06ba1f1442d913b0e921f0ca6586f7165e506c97391b302f612c429880a518a216cc41985da8097002414d404180822a04055807f0e3202c402580d72809012e055830d00fe012c53680ad0162229489d84ab0dee0cc43eb8def00aa08b451840b1815601fc01f8d2b0b460c34222870b0b8a1944304895e815b02ac03f84df061a012c536816f1bde27e404b82db13d901fe03f80ab009602b45418baf01620cbc19d40b188a22932056c16f001200fc22289fd08c627ac1969167135227e44f685a309ce049ca75407f82de02ac186911f0f8601fc4fe846323d627aa03fc0ab0096) (ReplayFast.packedGroup 6 0x25621780d280af025402b802a812b10bc18a837900c3025427c4057a03e18d48118637204210bc18a81fb017e0fe403494d91ba24bbc3da8ffd20223e742b28057013500ae07580610056407c296842f062a0fe41ac87f522d60d3c01a80c0805710bc18a901f1dbe03ac01583f923ca47541ac4061885e0c5480f837901d60fe403480611dbe02bc01580e71f3a01b481185530b0e4aac05b4061885e0c540758069203e14b41bc84f107be240ca5383b103020bc481385510a2601847fe90230dbe000c7ce829d23ea0e0a060c1411f9902de0de8ffc816b039c0368f9c816718dc81040ad9dbe0afc1e5900b08da029e7e680898286401a039cdf3037e06f47f990071ffa01cc0cb4075890e45fa037d0fd21f618c487f406987ca13c2033c40f00cb478c2a58731099d018e03282e900c501966c482f71cc5018e15f8d82807b16e4076403b8076000c053810706720e94034403b8006142c0ed838127de4c5ca9584f0802f0c6467440038006005c01d83a7007a0f7c08180d926f100f601d83a70672005c01e8da501c100f695780168077005c9a78003087a00e613a8179060a04da014c0090471005e0048039002e051c014856d007616b417585a88077005c01c8029034e05bc03293110ada050413a8009074e021c006823b134223740c9811e801b00348934029802e00e40018029074e092c00483a7093202b413a823902f204dc0a3816f07220d1c031822e805300a42b4827502f2096a014c275001208ec01483651342150422340298a1214441f888ef0bce4c7405984f6802f00e413a800900060ce4014816f0206150401d838109e20e9426084c3077201bc2cd897f00ce1ba436b803d047208ec1a3841b11de005c06081f728f603e403a4067807200ec001802900de25fc01e8003005209d419c83a500ce04da037c27506720e9409b81030a8200242d38b9d0ad2019e200801d027a261c0dc847e807b09d4004823904760874477403b80060c0c014c03904ea000c01d803d026e00241d38028807b00e41d38003007611d4020403b80120e9c28d803b092609d409b85410b52051423b81e0807704f41d380090a8216a42b68417081e10642d68275067237f4348823b06d604d43c582d90b6900e6001803b0072041c20c808c807304ec13a8179026e051c01d8039000613d40328089074e0f7c1bf8421045e15dc88d82fd06ca211c99d403b800600f401d814702f209d40378136807b00f400183a707be0dfc01d8275001205e409b81470476005c2bb81aa807b000c01d814700ce0194044803d04bd019e13a8003007605e409b814700dd011e0048cd88077041c1d38406800702dc0018579016a0aa4023803b0012019c00a40b784ea011c05a837f007600241d38017047502d6023803b07ce025625f84f080cf15ac1e683e707de0fc44bf9260807700240d18047074e00ec033856b1342111a033c03b016a02dc02383a701e6019c010800904ea05040bc816f25560bc404a839103f60bbc0c981ee81e700ec0798046817b0bb40c788e50372386a01dc2a90006011c1e68339074e02dc05a837f082a00ec034d2ab002900ee1f29599072e136c48e400380764abc01d925d008e0dfc1d380170732000a00bc33906ca268405e40038076011c00b800312360a3c1c083a7059e04f46d2827506721f3c96583a1004100ee02383a7002e112c0014017874e0ce42b583cd0a860d941f8910303fa13e2001c0470006019c1e7803b02f245f428380d90335000e13a8003008e0e9c19c801f04460dfc1c0828f24ba35e498b93ef064207b43e792cb2a5610a44aa83eb06ca15c42ba8395073204dc8cd88250ec20ca40048239040223ec3df955b043e4e9c085811109d6005c03482cb13e1005e0868069021e138400b8be52879043e56f86a715f501a6185835d0f861f1488f8865287a39a4034410d87f60eea06cc1f503e60fba023c04720520362023c049021a011c0bc80d9809204341594047a302474c9cf937d04ea04dc02380d908f60ccc15f8f0a821b0124aa7810d001200a62d68009005104360249487088d013600485ac80930124aa783e502190126024810f009a4d3c08a833908520a049704115855200bc43391811aea4b841f283390132133a026c43b083254d400492d100e2001c97082a9230235d4770837d25520d9c1c4937122a60c84309845880930124026918105523b8420c841700124aa43c0836707222464283838902de023a026c43b00930ce402680490a9e4c5c070d52b0725012602682a923021e7c0178339056a0c24791811705520de40ba85b123021e7c3198309056a3bcc2af8ee50a6a3b846ba83e5027a03842408575083e0a0c024811481c31e7c15a846707ca0c2477281771de60c8c248828b0f9e22243f58580809b0aa48c08da50f3e17140709279056a0c246c58119023621549cf8049009a29e208dc30905520ad46c583e2823308449be4117a73e4df40268250822b002453e410f8a8e1cca086c43324cd040e1f081ca8203213c45392aa81e70e9c00f40f188f60d02076c545041103ae004807881b72a540918a9681b3119c23d8f2720ea06e482640d7953e0cd45b240d586165134ab28b36819f03341308a9c819b0cbca65843f171102e605c94cb170102e65368a0f13ce058c508405d91be))) (q (q (ReplayFast.packedGroup 6 0x447c3e1911d01aa079a039c07900c200141f2813709ae55140398c2280f301841dc8005001201e203fc7c102fd01e63e093f310de1d240444061800a01841d883b9030e135c3a5895080c30ee466f4005877201840048d4907720184002832f19bd00161dc806119be01841dc8a8307ca0ee40308137289a532c3e187c51a3a447c89d8baf00fe0ee465c8347098607740e78005172a353c001832512ed018603c87c300c20226a268a58810711e486f407987ca04dc0309229067a135c88f8865291e05849f98e85018a044403c8a4c80c30f9409b849f00c101e6304869722624aac02e407388be0cf437c944d29960c2c3e187c5224a1f5c467911f0fce44ec06480c727e605849bf860b02260294103406180e60f9409b9229001232740408cdd0112020c0308079038202fc1b58f8a81130f9409b849b00a9020e25e870d00f902069148c9d27224ea40e28cdb1796016c635407d80062dba039c00919b201cc1f281372452002403e820107ca00241dc8d451966351c23481c500b6321a03ecd851a8d01ce1f2813700e6233c9ec407387ca04dc0048d4504e6321c0d282470ee101b6a658d1680c309cc63583e5026e12cc38d8b2d137617947188305193a166c132405f801208ea02ec00d08f2078202dc27b02b9015e004823680a7014437a401fa31a133a00cc053001209d416482cf028e0a6c00f8107051e213c02b83b90762006403c879f01ae54fa00cc2c9028e0b3c13a80090d22007c083884f051e005400c405984ea0174a9f835f17f6036a02bc05709ba051c1648107109e0b3c00f828f0012030c3cf801880af13c40284053801213b402b80530185015e0a384ed030a0144004801f020e56641cb827505920b3c126828f0f3e014c0b78b6f06a202e41318a7c80a701a4028401980322d62028c13d001d01265cf8d48807f00fc0074037874e00ea015cae908a22cda00bc30b002d009e0bc800d053611ec00783cf07aa0f4c0a38903215d003e013817d001d009e007800d004e05e414d91d308f206a486a82b521b5009e007817928920dcc1828250801f003c012c303068a0d6c01290eb06123ca2012c2bf056a3c7a007c00f004a101c01382b3005e0e12013cd93057e3a1a012c00f05660034015847b05360f94249849108c210ec4438435041a00943e887890092001c8c092d1004e3ca477c85cd0a521b7c2214027857e413c7c790770a6a078c1514025805611ec1598199004a009a015cf35057e43ea013c027057e3ccc2378ed0804f0b1487c4025a38e01248c08025057e41dc17090f8804b3ca479980f11df1003e007838d087a00240068479053616b424986e90559003e004800f004e09d40128136804f1454249400f801e001c8c8400fa8ea003c21e80090ad6009c29f85a8804f11ac25440258a360782007c00908ae002421e85ad0db206d47d9800d1e1a15ac72d802f06724604aa7906508ea0f940f584870486133c867800308ba016c145830f0f221e4c329922b0eaa519403e812e801b003480b8027074e00ac80f8025202246441cf80071dbe003ca3a900a804b003480b8027074e009417b8ede804b0e34015901f001a405c13a880b004900ae0069017004e0e9c19982e9057e402c80882a91dbd009e0158fcd004e3b7c0069017006e0f64236900a8057009c0a08ede804f00ac80f800d202e01dc056808d004e10ec7f940278056407c006901700ee02b40288275004a1a5c0a48fcd004e40440298557006e37d429781bf1b86020c370874d04a640948f48ffd069211d491740518056407c006901700ee02b4808808d2512409437080511b863fca028c02b203e003480b8077015a10ec04640378056407c19982e9057e402c80883c91dbd00ae00690170012115c006901707ae402c1e8800904ea009497d846b204900968089027092611dc09b400d801201e4012800d05be4042006c02b004a00341ad900a8057009415a901e804b0fe4006900b00d213c41dc83b10056407c01b80251dbe0344808855700a229e423b89f726622a0a028c059013500961fc8069001a402c27883b1005600dc80f8381085e01dc08392ab00e63ff402880571eb20094118808080af1564006900b27c602248108fcd0a5218dc189842c806f407c21780372046015c76f80b5020d015e006900b01a24044a3d8f9d01ca01647ac871f27c602ca01bd01f00ae00dc7ce40578c6a003480580e71dbe0cdc06887f3075e404201bd01f0c6a003480580dd043608047fe80371dbe0344808805f0e3d00de80f8c57014d00ae006900b09e20ec41fc81a9079a3b7c80880530056408c180855d01ce03a419f8f9d1eb21f94a6e92c901ba1e547f98ffd040206e4962402b801a402c0d48edf09e20ec401580e728f63e72015c00d201613c41dc840300d20f34808833904a211dc813923d09124094217952b0012455406f884b05c6000c37492af07b60874458400d84d6003476f80eb00d20fe40158379085e13c4081844704da06044908ffd1f3a039c13793ef1fe50036075833907f200ac1bc842f07aa13c42239011097e0ee41d88425080600340fe90231f3a3fcc2ae8059006e493419f402b81d610bc18a837900c2015c217831500d2407c2968379005618dc31a9021204602547e680351ba23ff49a2901100da0bc47ce80e71dbd) (ReplayFast.packedGroup 6 0x2a03cc439001501d6071800a80e3002459b406f800a133a036c0091a2d01260028392802b0024002802f00060004015835502f202341d188a7030a0d4403d813f06e6040400a823b173605cc05c40158012002c0178003000205e4046810100f60e5c0158481114e06141a8813f06e61b9c02492a9086202e400a80bd03ea07cc03a801f00e2019c2e68b97037a2bb2033c00b1e523f0c0718f8e8057001403d83550de61bb409e82c9028e0b3c04681010056061409f824306a2019c250805e80cf02e4349854d002900ae00486f306aa04f400682cf028e0b243768137255200a424e8351005615c406b801503ea11ec037402ba2fa128400380b9265e0052000c07b005e0d541e8800100560106249805d026d00ae002800100f6166c2d084db07ba0f4426c857b06e610bc017835500061b94024802b099e0724020929700be018618581650f921d1431d863d0c121714a2e40418dd2052407b93ec805700140068355098a123c09b84792b4a42da000c07b0b361364017813d005604b40958351233a000402040499cb611ac750401f800a456c00f40418012001403d83d126ce25fc1ee859b0b4213641b9802f06aa000c179848d099208ec25080b9032a00740e98191262e07d40d9947b0b8500ae017813d00f60f441aa81370002424c23b90ae800700bc057800b0012000c0208ab722220024198832b00550106197800b222202fa001c00900160304197800300d9005e465800a8007030400183a701be04ec00b818508a2077c308804128ea03a200bc00901be04444a780488007019c0028339094e1374030800b0616138c46983f9065e07741aa809b0166005c05a88ed02c2044403c80b705920d1c489800301a501e621f855b0616089c351818a80cf0024005832f00d900be13a802f008d019608e800a805f09d466d802f00be001426e82732616029c59684a10186179403d859b04ca019c09b805500ca0de403c92ab07a61dbc5b74079826e023409d8147010e01745b7819d08a5019e2cd82e70d720e544384065a61602b4218866b04e6117c00580a9025e04246354055864a01e2017caf319ba002c62d80ad005e551402a8c2300ca020409b4065838a31aca8c807c805f00bc66d818519bd00be0058c5b015a039c0048339074e037c9be813b080e10f420c840f19be16b42288005001600bc5c68dcd00ca025200bc009223e1f0c00b9565008d00e6a65800a805b2c445cf8d30801709d452c800500ce002c01c8a7f09ba09cc03d8a3d005a128459684310a22166c335826526ea2932016c00914fa00e40168a6c80f313340144071801216fc312400b82de002a016c5d3143d002e1858355001601e474c835d0f861f1489d910513ee2a0c0048865223e29f437c817b0059002e0048a7d007229b42e9830b143e019c19283f709ca113419484f3014e10bc2a285c50bca002c1ae87c90e8a18e430485d914f228f40e389f680170024033803914da29f42e98a1f001627da033ca81001200e45368a7d29da25f2005c3250dfa056c36c8355005213340ae84ff06be1f1489d9105001229f41af87c70e861f243a28585064a1b64371818d057a002401c8a7d0b8a002c217863c8073038401c406380a603a201cc0df007201fc055835500c64df409d8067093a015a033c0050dfe0ce407d8071001216b4ac68497046d018e0bc80ab06aa01fc01c806300cd01c606e810680cf002403f81850b5a101a031c00900e2461c1468236807301fc072803900a7037c1d1807125a2134a01cc00901ca01fc37f833901da129c0c2805109d200e402982eb01e2125c0798567253a0d941f8843d000a4d3ca4e873123f607fa029c005067206b4029806300cd00e6072803881e723bc16340f180a20bac2f38857058d03b6072804d01d300e420340e7800a1402072c00509e1038626a807e81bf0014278800e80ff2a0c03f80e1015628f422a8a1e80ff05bc4fb8009150629f403f84e301560c2c3c38a2d119e3a1434b823d149a2f0453f95190006282203fc16f13ee2a0c06f80ab14f2039403f9229015629341a382c1048a4e0c4a140e5800a28f40e284eb1501037e54180ab005e05bc53c89f700fe037c72a8a4d001202ac1aa823b02ba0386985823481bf27dc53c886910da21bc89d87850e9206941bb8baf147a287c0c18a4c80ff002403f40dd811a018c9a6406980d2003a06cc00505f209e2016d3f7005903561a580f480630ce4018409580a20252019c4790065034e0048b8e81a30f7c0b440c9879a0b0a063c0090931030e1a592da8183002458c40bf80122fb205bc009196502d60048c46816700246a340af80123512056c2751999029e1a589ba814b197c9aa409b801226aa04ac0090f1502261a3875880f301e419e832f14b901e64f8833113f901ce00284c7052a136a002c275000901860048d48800b0ec41dc8005163e01cc030800507ca04dc1d8869b163501ce039830b07720ec400283e5026e05b458f4073876200145794061800a0ec44fb800507622bcc030800507ca04dc1d884d7061601cc37c83312aca05b4a6587c30f8a1f2c35286a110ca44ec391860b00f22c7413981a515a101e61f2813709ae0a8422f87bc80e70ee41d88005163d01861d880091632001603083b9000a061c1f28009026e0ec40398727291e)) (q (ReplayFast.packedGroup 6 0xe4185913b0e862c4c00b8b290036055200ec375000209d400387c310ca4f6409b87c70e861f1489d801900720c2c0aa8b090037000400d83a705561b8a00dc005000e05e4009803b153d006600380c0802f00040728306802b000413a8007002a125457c4015802a0cac74c4015800e000457588231c05004e18e800080231f1489d80b6801b0244256804f0f9e21f41f886bf0101001e13a805f0002001c00680ad00fa09d44b1804701d602cc66e86fd014e0c9427985c50bca19ac0328c23099a337c008913b0fda02a406180ab0816103416b8c6b095e0fb401a865b0a1e05742a88c9d020a0dec6be80dd100500460008275008e03ac41f93af16dd003619780390002001c036944d0f921d14075800d014e17149d78b80801b000419791671a35001e00380050019001e98580071a9e02c41248000800f00049858275000e3374185944d1bde1f0c306911f130201a2003c001067a138c9c8829b00d205e409e83f32731001636c800182de00bc002832f06aa001c000944d0f8a216c00885c52366352c2fd80a2802300bc002944d0f8a44ec1978355000200440098179014606949bf8c89013e00549a7804d0565005619080d6802700bc002944d0f86447c1978355000e04dca1e811101bd00460728006801f0134031400d81be039409d804d00a6101a003c0011a3200bc00b800580022c6a001c381000a21f2000c001005e0d54003800f001a000c1f4802701a1000e017835500060004003800d001e012425b857b09b20044860805f002604dc13380e700c225fa009c5e10dca561a008c33901d500360078049067200342d083f50fa600441e68362802304dc064809b00b90036024833900321f4ca7886f4800f000402484b906720264078802f000604f409d8135004a001c9ac800d030a1124090812b00220f3406982ff003a1a5c0b580a101b5004602483390ac2122c379400d80920ce4012811106aa04dc00685610de615d495c400d8092009407884d9001a426a003c001000d003619c807913960c2c1ae87c3223e2194a1e802d1626059c26f8472800f04d4024833901d617fa000c02f00020e9c06f813b000e00fc1d3835501be04ec003805105d604d41b98419082e103c0638011001a1bbc2b480b511de4cec0eb8056801b103c20b8419074e014417583890876023c006856d00be1e0407a400d85d603540064011829e49fc057400d812a02fc1b2851f2675001e02880e923821bca000c02f06aa01ec00083cb07ae0f640068029043a001c379813d0081001e00386f505920b3c1b680db065e00e45c040078d2e152c37384971736001a006c07b00020f641eb83cb005e0d540018013002a04dc00686f50de6024c34b801b06aa0044014401ba30a2e6a006c13d05920b3c006805f00520a3c01b8083014e11942e6863100b206fc8284015805e000c000801300f60f641eb83cb06e60d540c288a706a2005409e82cf0926017c14786b901de02e41b694d3233a02ec03385cd0f4206fc03a8f5e802b0f641eb83cb06e6000c37a86f30126152c4b6812102561214039815f003e21f48cd8023008609a403385cd01da18c429483b521bd004e03d83d907ae0f2c1b985471b76004c03980150dea1bcc17380930b7604ac242801f015e01ba00ac355114e06141a8813d059e124c27d805f00521ae4264813301de07e410c836d0171004e03d83cb06aa04dc009813d0592017402f80290dce119421880e101e61b5a009c07b07b20f5c37a86f3109a024c00982b1036e11944a6401386aa00a45cd86f30d2e0046232800781422a7a000c07b085e00bc1aa8003000200ac00a813700be001c0468077027605040a38087001a00a401b80210106004400980c5043607d403f801b0ec62a7c88f832f291d00861aa80290dea04dc34b803d043a029c01080e3019a016c99784f480431bd43358451092e049c2a6801b012e01141958038802300040178355002a04dc003808d0276003401b81410006020c0098dbb005e0d54001807b0002005402f8007011a050409b813b001a020c01b801303f207d401481cf028e0edc1b98011098a131c04e873b01fa022406c821900950046017800306aa000400a807b0056017c003808d028204dc09d800d010600dc00981f5005211940a386f5109a0edc0438085002200840458879006621d490f921501c209cc025c01b16b22a7c4168b64806f11e486d4033811a15dc4a689390fde0a1400990db1fce00cc82740138c623fa423690ca802303fc911894d10e9001e017800306aa000400a807b0056017c1b9917f07a60e8c0a58575255600440098007017602bc2508029006e0b2416793ed0096119407a86d704560b94079819d01ad00de00886f50292029401b804ba38a54d4037403788ca21d409492148013002401b400b8096002a066c0cf00150286066800a812f025c005403b801200ea002c0050141028e051800a81eb00241c840f380124e12078c00509b903be002817281db2e5c00540e7800a090a071c00905c50386004883681bb314400540cb8196002a06bc00926e1034e00289468187232400540bf800a16d205ed111001502dea7a800a816b00140e440b398b6002a057cdcd001502aeaac800a815337a4005409b8012522a04ac00523c50206002849080ff03bc005407d8152) (q (ReplayFast.packedGroup 3 0x1400780028017001c0088b10800709d40038af30006002c1d3801306622144001800b074e1f1489d80b7000e2c22009c275000e2bec589801180220d7a005c007163e000413a8007002e1a7434d813700d62b8a001c00704ea2bcc00183311d32002c003807d1611002e13a80030662006c09b80910026005c34b8e99013e1f3c256842701020e0443e400384ea00040038013003604dc57d835f01221f1489d885b034a4dfc9cc8add013e002c59e81cd00621f3c21386fd0005006e000800704ea005c009869b15f60d7c3e2913b016e03945894017802e09d40038af2802f001c1208007003a01c41af87c50f8e) (ReplayFast.packedGroup 2 0x5bc003827515e60044000800700120014001800b17b602f4065832905122b3a005c27500060154004c0070012001400c80b3161100260058005800e0014001800f074e1134009817901220024006809f002a3a6420482dd06e100361d3836907de0e04006401384ea000424d8136801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31708 : (runProg 6 (evenMask 217) (s31708,get4 s31708 0) p31708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h42 h44 h64 h72 h76 h80 h84 h88 h103 h106 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,(R Z7347 u28 28),(R u1 Z4 1)⟩,⟨Z1148,(R (R Z4786 u72 72) u84 84),Z1148,Z1148⟩,⟨Z1936,Z5502,Z1936,Z1936⟩,⟨Z2783,Z6366,Z2783,Z2783⟩⟩,⟨⟨Z164,(R Z4011 u72 72),(R Z7689 u28 28),Z164⟩,⟨Z1358,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1358,Z1358⟩,⟨Z2229,Z5624,Z2229,Z2229⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨Z459,Z4326,(R (R Z7852 u64 64) u128 128),Z459⟩,⟨(R u93 Z1498 93),Z5271,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1751,Z1751⟩,⟨Z2644,Z5992,Z2644,Z2644⟩,⟨Z3463,Z7001,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7391 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u88 Z1183 88),(R Z4810 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,Z5532,Z1969,Z1969⟩,⟨Z2828,Z6436,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z249 14),(R Z4043 u72 72),(R Z7721 u28 28),(R u14 Z249 14)⟩,⟨Z1393,(R Z5203 u84 84),Z1393,Z1393⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5661,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3011,(R (R Z6706 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z542 76),Z4368,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1531 93),Z5298,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z5803,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3234 u64 64),Z6869,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z936,(R (R Z4627 u39 39) u103 103),Z936,Z936⟩,⟨Z1815,(R Z5410 u84 84),Z1815,Z1815⟩,⟨Z2668,Z6068,Z2668,Z2668⟩,⟨Z3531,Z7089,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z7526,(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),(R Z4835 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2050,Z5556,Z2050,Z2050⟩,⟨(R u88 Z2870 88),(R Z6527 u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z298 u78 78),Z4231,(R (R Z7747 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R u76 Z1442 76),(R (R Z5227 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2320 109),Z5699,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,(R Z6737 u28 28),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4440 u39 39) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5318 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3331,(R Z6906 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z4648 u39 39) u103 103),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6138,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3613,Z7161,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1335,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z5583,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4270 u84 84),(R (R Z7795 u64 64) u128 128),(R Z352 u103 103)⟩,⟨(R u29 Z1477 29),Z5249,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z5739,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u44 Z3066 44),(R Z6795 u28 28),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4518,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5352 u84 84),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),Z5864,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3388,(R Z6960 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z1105,Z4726,Z1105,Z1105⟩,⟨(R Z1866 u108 108),Z5477,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,Z6220,Z2764,Z2764⟩,⟨Z3647,(R (R Z7264 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7357,(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1946 u46 46),Z5506,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2787,Z6386,Z2787,Z2787⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R (R Z7696 u28 28) u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1376,(R Z4899 u72 72),Z1376,Z1376⟩,⟨Z2233,(R (R Z5629 u39 39) u103 103),Z2233,Z2233⟩,⟨Z2990,(R (R Z6672 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4336,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u29 Z1502 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z5777,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6843,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z894,Z4597,Z894,Z894⟩,⟨(R Z1762 u106 106),(R Z5389 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2648,Z6006,Z2648,Z2648⟩,⟨Z3488,Z7014,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z7490 u28 28),(R u1 Z38 1)⟩,⟨Z1200,(R Z4816 u72 72),Z1200,Z1200⟩,⟨Z1974,Z5541,Z1974,Z1974⟩,⟨(R Z2837 u103 103),(R Z6494 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4192 u84 84),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u14 Z262 14)⟩,⟨Z1400,Z5208,Z1400,Z1400⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5672 u39 39) u103 103),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3020,Z6715,Z3020,Z3020⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4391 u39 39) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z5808,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3259 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z960,(R (R Z4632 u39 39) u103 103),Z960,Z960⟩,⟨(R u44 Z1820 44),Z5419,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2677 u84 84),Z6084,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3540,(R Z7120 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,Z7552,(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R Z4839 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u39 39),(R (R Z5563 u39 39) u103 103),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,Z6536,Z2878,Z2878⟩⟩,⟨⟨Z305,Z4242,Z7760,Z305⟩,⟨(R u76 Z1449 76),Z5233,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2324 109),Z5711,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z6754,Z3044,Z3044⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4452,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1591 93),(R Z5325 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R (R Z5834 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z6913,Z3339,Z3339⟩⟩,⟨⟨Z1042,Z4684,Z1042,Z1042⟩,⟨(R u44 Z1838 44),Z5455,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2742,Z6156,Z2742,Z2742⟩,⟨Z3617,(R (R Z7172 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R (R Z7604 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1343,(R Z4866 u72 72),Z1343,Z1343⟩,⟨(R u42 Z2146 42),Z5599,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2942,Z6586,Z2942,Z2942⟩⟩,⟨⟨Z366,(R (R (R Z4282 u39 39) u84 84) u103 103),Z7806,Z366⟩,⟨(R u93 Z1486 93),Z5254,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z5748,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3087,Z6803,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4524 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z5868,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,(R Z6983 u28 28),Z3397,Z3397⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4769 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5482 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2771,Z6238,Z2771,Z2771⟩,⟨Z3668,(R (R Z7286 u64 64) u128 128),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R (R Z7369 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),(R (R Z4798 u72 72) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1954,(R (R Z5513 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2802,(R Z6406 u28 28),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z207 1),(R Z4032 u72 72),(R Z7703 u28 28),(R u1 Z207 1)⟩,⟨(R Z1384 u28 28),(R Z4903 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2238 u108 108),Z5643,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2996 u106 106),(R (R Z6687 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5283,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2511 113),Z5787,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3206 u128 128),Z6850,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z926,Z4606,Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R (R Z5394 u39 39) u84 84) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2652,Z6020,Z2652,Z2652⟩,⟨Z3503,(R (R Z7030 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,Z7499,(R u1 Z42 1)⟩,⟨(R u88 Z1242 88),(R Z4823 u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2041,Z5547,Z2041,Z2041⟩,⟨Z2841,(R Z6502 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z267 14),Z4206,Z7733,(R u14 Z267 14)⟩,⟨Z1406,(R (R Z5214 u39 39) u103 103),Z1406,Z1406⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z5682 u39 39) u103 103),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3029,Z6721,Z3029,Z3029⟩⟩,⟨⟨Z557,Z4408,Z557,Z557⟩,⟨(R u29 Z1557 29),Z5306,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z5816,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R (R Z6880 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4638 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1826 44),Z5427,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2682 49),Z6092,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7560 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1307,(R Z4847 u72 72),Z1307,Z1307⟩,⟨Z2070,Z5574,Z2070,Z2070⟩,⟨(R Z2887 u128 128),Z6554,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z326 u39 39),Z4250,Z7770,(R Z326 u39 39)⟩,⟨(R u76 Z1458 76),(R (R Z5239 u39 39) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2357 109),Z5722,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3048,(R (R Z6763 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4466,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),(R Z5337 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,Z5853,Z2575,Z2575⟩,⟨Z3353,(R Z6921 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1076 93),Z4692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5461,Z1850,Z1850⟩,⟨Z2749,Z6178,Z2749,Z2749⟩,⟨Z3632,(R Z7216 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,Z7618,(R u65 Z129 65)⟩,⟨Z1348,(R Z4872 u72 72),Z1348,Z1348⟩,⟨(R u42 Z2156 42),Z5606,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2953,(R (R Z6598 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4296 u84 84),(R (R Z7816 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z5756,Z2435,Z2435⟩,⟨(R Z3102 u108 108),Z6810,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4556,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5368 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z5958,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,(R Z6989 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u88 Z1132 88),(R Z4773 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1905 109),(R (R Z5486 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,Z6280,Z2775,Z2775⟩,⟨Z3679,Z7318,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,Z7383,(R u65 Z28 65)⟩,⟨(R u88 Z1179 88),(R Z4802 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨Z2817,Z6426,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z232 65),(R Z4038 u72 72),(R Z7709 u28 28),(R u65 Z232 65)⟩,⟨Z1389,(R Z5197 u84 84),Z1389,Z1389⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5650,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3000,Z6694,Z3000,Z3000⟩⟩,⟨⟨(R Z534 u12 12),Z4358,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5288 u39 39) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u84 84),Z4616,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1801,(R Z5404 u84 84),Z1801,Z1801⟩,⟨Z2660,Z6036,Z2660,Z2660⟩,⟨Z3521,Z7062,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R Z7517 u28 28),(R u65 Z62 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z4828 u72 72),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2046,(R (R Z5551 u39 39) u103 103),Z2046,Z2046⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6516 u28 28),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4218,Z7742,(R (R Z294 u72 72) u78 78)⟩,⟨Z1410,Z5219,Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3033,Z6729,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z594 76),Z4426,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1567 29),Z5310,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z5826 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨Z992,(R (R Z4643 u39 39) u103 103),Z992,Z992⟩,⟨Z1830,(R (R Z5435 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3589,Z7143,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R Z7582 u28 28),(R u1 Z101 1)⟩,⟨(R Z1328 u28 28),(R (R (R Z4851 u39 39) u72 72) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5578,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u49 Z2913 49),Z6564,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4258 u84 84),Z7785,(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z5244,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,Z6773,Z3052,Z3052⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4496,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z5344 u39 39) u84 84) u103 103),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2579 49),Z5857,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3372,(R (R Z6931 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1088 93),Z4715,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z5467,Z1857,Z1857⟩,⟨Z2755,Z6196,Z2755,Z2755⟩,⟨Z3641,(R Z7246 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z147,(R Z3992 u72 72),Z7628,Z147⟩,⟨Z1354,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1354,Z1354⟩,⟨(R u44 Z2198 44),(R (R Z5617 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2964,(R (R Z6627 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R (R Z7841 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2476 80),(R (R Z5763 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6817 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4560 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z5978,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3456,Z6995,Z3456,Z3456⟩⟩,⟨⟨(R u88 Z1136 88),(R Z4781 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨Z2779,Z6350,Z2779,Z2779⟩,⟨Z3710,Z7326,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7350 u28 28),(R u1 Z5 1)⟩,⟨Z1161,(R (R Z4787 u72 72) u84 84),Z1161,Z1161⟩,⟨Z1937,Z5503,Z1937,Z1937⟩,⟨Z2784,Z6368,Z2784,Z2784⟩⟩,⟨⟨(R Z165 u12 12),(R Z4016 u72 72),(R Z7692 u28 28),(R Z165 u12 12)⟩,⟨Z1359,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1359,Z1359⟩,⟨Z2230,(R (R Z5626 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2983,Z6664,Z2983,Z2983⟩⟩,⟨⟨(R u14 Z465 14),Z4331,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1499 93),Z5273,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),Z5774,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4590 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u106 106),(R Z5385 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2645,Z5994,Z2645,Z2645⟩,⟨Z3464,Z7003,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R Z7394 u64 64) u128 128),Z35⟩,⟨(R u88 Z1184 88),(R Z4811 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1971,(R (R Z5534 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2831,Z6440,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z256 14),(R Z4044 u72 72),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u14 Z256 14)⟩,⟨Z1394,(R Z5204 u84 84),Z1394,Z1394⟩,⟨(R u44 (R u42 Z2254 42) 44),(R (R Z5664 u39 39) u103 103),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3012,(R (R Z6708 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z543 76),Z4371,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1533 93),Z5299,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2520 113),Z5804,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3235 u64 64),Z6870,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z941,(R (R Z4628 u39 39) u103 103),Z941,Z941⟩,⟨(R Z1817 u103 103),(R Z5411 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,Z6070,Z2671,Z2671⟩,⟨Z3533,(R (R Z7094 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7533,(R u65 Z68 65)⟩,⟨Z1278,(R Z4836 u72 72),Z1278,Z1278⟩,⟨(R Z2051 u39 39),(R (R Z5560 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2872,(R Z6528 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4232,Z7754,(R (R Z299 u72 72) u78 78)⟩,⟨Z1443,Z5229,Z1443,Z1443⟩,⟨(R u109 Z2321 109),Z5700,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z6742,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4446,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,Z6907,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4676,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u44 Z1835 44),Z5448,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,Z6146,Z2731,Z2731⟩,⟨Z3614,(R (R Z7162 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z7592,(R u65 Z116 65)⟩,⟨Z1337,(R Z4863 u72 72),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5586,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6578,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,(R Z4274 u84 84),(R (R Z7796 u64 64) u128 128),Z354⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5250 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2398 45),Z5744,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6797,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4521 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5354 u84 84),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2590 49),Z5865,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3392,Z6963,Z3392,Z3392⟩⟩,⟨⟨Z1114,Z4730,Z1114,Z1114⟩,⟨Z1867,Z5478,Z1867,Z1867⟩,⟨Z2768,Z6222,Z2768,Z2768⟩,⟨Z3649,(R (R Z7271 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z7361 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),(R (R Z4795 u72 72) u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1948 u46 46),Z5507,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2789,(R (R Z6398 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z194,(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z7697 u28 28),Z194⟩,⟨Z1380,(R Z4900 u72 72),Z1380,Z1380⟩,⟨Z2235,(R (R Z5630 u39 39) u103 103),Z2235,Z2235⟩,⟨(R Z2993 u106 106),Z6676,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4338 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5279,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),Z5778,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6846,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z898,Z4602,Z898,Z898⟩,⟨(R Z1763 u106 106),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z6008,Z2649,Z2649⟩,⟨Z3489,(R (R Z7015 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7492,(R u1 Z39 1)⟩,⟨(R u88 Z1229 88),(R Z4817 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1975,Z5542,Z1975,Z1975⟩,⟨(R Z2838 u103 103),(R Z6496 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z263,Z4196,(R Z7730 u28 28),Z263⟩,⟨Z1401,Z5211,Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z5674,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,Z6717,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4392 u39 39) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),Z5303,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z5810,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),Z6875,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z979,(R (R Z4633 u39 39) u103 103),Z979,Z979⟩,⟨Z1821,(R (R Z5423 u39 39) u103 103),Z1821,Z1821⟩,⟨(R Z2678 u84 84),Z6086,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3542,(R Z7122 u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z7554,Z87⟩,⟨(R u93 Z1292 93),(R Z4840 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2056,(R (R Z5564 u39 39) u103 103),Z2056,Z2056⟩,⟨(R u88 Z2879 88),Z6540,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z306,Z4246,(R (R Z7762 u64 64) u128 128),Z306⟩,⟨(R u76 Z1451 76),Z5234,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2325 109),Z5714,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z6755,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4455,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5326 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R (R Z5835 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1044 29),Z4686,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z5456 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2743,Z6160,Z2743,Z2743⟩,⟨Z3618,(R Z7177 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,Z7606,(R u65 Z126 65)⟩,⟨Z1344,(R Z4867 u72 72),Z1344,Z1344⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z5600 u39 39) u103 103),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z2946,Z6588,Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4283 u39 39) u84 84) u103 103),(R (R Z7807 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5256,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z5750,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3093,(R (R Z6805 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z776,Z4534,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5361 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z5872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,(R Z6984 u28 28),Z3399,Z3399⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4770 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,(R (R Z5483 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2772,(R Z6250 u28 28),Z2772,Z2772⟩,⟨Z3670,(R Z7309 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7371,(R u65 Z25 65)⟩,⟨(R u88 Z1175 88),(R Z4799 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1956,Z5516,Z1956,Z1956⟩,⟨Z2805,(R Z6408 u28 28),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z221 65),(R Z4034 u72 72),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1385 u28 28),(R Z5194 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2239 u108 108),Z5644,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2997 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z525,Z4352,Z525,Z525⟩,⟨(R u29 Z1507 29),Z5284,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3207 u128 128),Z6853,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z927,Z4608,Z927,Z927⟩,⟨Z1789,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1789,Z1789⟩,⟨Z2653,(R (R Z6026 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3505,(R (R Z7035 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R (R Z7500 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4824 u72 72),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2043,Z5548,Z2043,Z2043⟩,⟨Z2843,(R Z6504 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z270,Z4207,Z7735,Z270⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3030,Z6722,Z3030,Z3030⟩⟩,⟨⟨Z564,Z4414,Z564,Z564⟩,⟨(R u29 Z1564 29),Z5307,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R (R Z6882 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4639 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1827 44),Z5429,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2687 49),Z6094,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3572,(R (R Z7136 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7578 u28 28),(R u1 Z92 1)⟩,⟨Z1315,(R Z4848 u72 72),Z1315,Z1315⟩,⟨Z2073,Z5575,Z2073,Z2073⟩,⟨(R u49 Z2895 49),Z6556,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4252,Z7774,Z340⟩,⟨(R Z1461 u84 84),Z5241,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2358 109),Z5723,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3049,Z6769,Z3049,Z3049⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z4482 u39 39) u103 103),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1604,(R Z5341 u84 84),Z1604,Z1604⟩,⟨(R u49 Z2576 49),Z5854,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3355,Z6922,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z5462,Z1851,Z1851⟩,⟨Z2750,(R Z6190 u28 28),Z2750,Z2750⟩,⟨Z3633,(R Z7239 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3983 u72 72),Z7620,(R u65 Z130 65)⟩,⟨Z1350,(R Z4873 u72 72),Z1350,Z1350⟩,⟨(R (R u42 Z2161 42) u46 46),(R (R Z5609 u39 39) u103 103),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u42 Z2958 42),(R (R Z6599 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4306 u84 84),(R (R Z7817 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2440 44),Z5757,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6812,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4557 u39 39) u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5371 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z5960,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u88 Z1133 88),(R Z4774 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1906 109),(R (R Z5487 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,(R (R Z6290 u64 64) u128 128),Z2776,Z2776⟩,⟨Z3689,(R (R Z7319 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,Z7384,(R u65 Z29 65)⟩,⟨(R u88 Z1180 88),(R Z4803 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨Z2818,Z6428,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z233 65),(R Z4039 u72 72),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1390,(R Z5198 u84 84),Z1390,Z1390⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5651,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3005,Z6696,Z3005,Z3005⟩⟩,⟨⟨(R Z536 u12 12),Z4362,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3229,Z6858,Z3229,Z3229⟩⟩,⟨⟨(R Z932 u84 84),Z4618,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5405 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,Z6046,Z2662,Z2662⟩,⟨Z3524,Z7066,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R Z7519 u28 28),(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z4829 u72 72),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2047,Z5553,Z2047,Z2047⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6518 u28 28),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4222 u39 39) u103 103),Z7743,(R (R Z295 u72 72) u78 78)⟩,⟨Z1411,Z5221,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z5693,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3034,Z6732,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4431,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1568 29),Z5311,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,(R (R Z6900 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z993,(R (R Z4644 u39 39) u103 103),Z993,Z993⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z6114,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,Z7146,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R Z7583 u28 28),(R u1 Z102 1)⟩,⟨(R Z1329 u28 28),(R Z4857 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5579,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2916,(R (R Z6566 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4260 u84 84),(R (R Z7786 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1472 29),Z5245,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R (R Z5729 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,Z6774,Z3054,Z3054⟩⟩,⟨⟨Z724,Z4502,Z724,Z724⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5347 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2586 49),Z5859,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3375,Z6946,Z3375,Z3375⟩⟩,⟨⟨Z1091,Z4718,Z1091,Z1091⟩,⟨Z1860,(R (R Z5473 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2757,Z6212,Z2757,Z2757⟩,⟨Z3642,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z160,(R Z3996 u72 72),(R (R Z7629 u64 64) u128 128),Z160⟩,⟨Z1355,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1355,Z1355⟩,⟨(R u44 Z2199 44),Z5620,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u42 Z2965 42),(R (R Z6628 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R (R Z7842 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5267,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5764 u39 39) u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6831 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4566,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u42 Z1729 42),(R Z5376 u84 84),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2628,Z5980,Z2628,Z2628⟩,⟨Z3458,Z6996,Z3458,Z3458⟩⟩,⟨⟨(R u88 Z1137 88),(R Z4782 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1927,Z5499,Z1927,Z1927⟩,⟨Z2780,Z6352,Z2780,Z2780⟩,⟨Z3715,Z7328,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7351 u28 28),(R u1 Z18 1)⟩,⟨Z1164,(R (R Z4788 u72 72) u84 84),Z1164,Z1164⟩,⟨Z1940,Z5504,Z1940,Z1940⟩,⟨Z2785,Z6378,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z4017 u39 39) u72 72) u103 103),(R Z7694 u28 28),(R u76 Z176 76)⟩,⟨Z1360,(R Z4896 u72 72),Z1360,Z1360⟩,⟨Z2231,(R (R Z5627 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2985,Z6666,Z2985,Z2985⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4332,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1500,Z5275,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z5775,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u106 106),(R Z5387 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,Z5996,Z2646,Z2646⟩,⟨Z3465,Z7010,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R (R Z7396 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1186,(R Z4812 u72 72),Z1186,Z1186⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨(R Z2834 u103 103),(R (R Z6446 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4046 u72 72),(R Z7724 u28 28),(R u14 Z258 14)⟩,⟨Z1395,(R Z5205 u84 84),Z1395,Z1395⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5666,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3016,(R (R Z6710 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z544 76),Z4378,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),Z5300,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z5806,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,Z6871,Z3237,Z3237⟩⟩,⟨⟨Z945,(R (R Z4630 u39 39) u103 103),Z945,Z945⟩,⟨Z1818,(R Z5415 u84 84),Z1818,Z1818⟩,⟨Z2675,Z6078,Z2675,Z2675⟩,⟨Z3534,(R Z7096 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,Z7537,(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z4837 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u39 39),(R (R Z5561 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u88 Z2873 88),(R (R (R Z6530 u28 28) u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z300,Z4238,Z7756,Z300⟩,⟨(R u76 Z1445 76),Z5230,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),Z5701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z6746,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z605 76),Z4448,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1583 93),(R Z5322 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R (R Z5832 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,Z6909,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4680,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u44 Z1836 44),Z5449,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,Z6152,Z2734,Z2734⟩,⟨Z3615,(R (R Z7166 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R Z7596 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1341,(R Z4864 u72 72),Z1341,Z1341⟩,⟨(R Z2133 u106 106),Z5592,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),Z6580,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,(R Z4278 u84 84),Z7803,Z357⟩,⟨(R u93 Z1484 93),Z5252,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z5745,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3080,Z6800,Z3080,Z3080⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4522 u39 39) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2591 49),Z5866,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3393,Z6969,Z3393,Z3393⟩⟩,⟨⟨(R Z1116 u24 24),Z4732,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1868 u108 108),Z5479,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,Z6224,Z2769,Z2769⟩,⟨Z3651,Z7278,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7362,(R u65 Z22 65)⟩,⟨(R Z1171 u24 24),(R (R Z4796 u72 72) u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1950 u46 46),Z5508,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2792,(R (R Z6399 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z195 1),(R Z4028 u72 72),(R Z7699 u28 28),(R u1 Z195 1)⟩,⟨(R Z1382 u28 28),(R Z4901 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2236 u108 108),(R (R Z5631 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2994,Z6680,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4339 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1504 29),Z5280,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z5782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3202,(R (R Z6847 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z906,Z4603,Z906,Z906⟩,⟨Z1765,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1765,Z1765⟩,⟨Z2650,Z6012,Z2650,Z2650⟩,⟨Z3498,Z7025,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7496,(R u1 Z40 1)⟩,⟨(R u88 Z1231 88),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1976,(R (R Z5543 u39 39) u103 103),Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R Z6498 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z264 14),Z4202,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u14 Z264 14)⟩,⟨Z1402,Z5212,Z1402,Z1402⟩,⟨(R u45 Z2304 45),Z5675,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3026,Z6718,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z548 76),Z4402,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),Z5304,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z5813,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z980,(R (R Z4634 u39 39) u103 103),Z980,Z980⟩,⟨(R u44 Z1823 44),Z5425,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2679 u84 84),Z6087,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3559,(R Z7125 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3855,Z7555,(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R (R Z5565 u39 39) u103 103),Z2067,Z2067⟩,⟨(R u88 Z2882 88),Z6548,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z308,Z4247,(R (R Z7767 u64 64) u128 128),Z308⟩,⟨Z1452,Z5237,Z1452,Z1452⟩,⟨(R u109 Z2326 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3046,Z6758,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4458,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R (R Z5836 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3351,(R (R Z6916 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1065,Z4688,Z1065,Z1065⟩,⟨Z1847,Z5458,Z1847,Z1847⟩,⟨Z2745,(R (R Z6166 u64 64) u128 128),Z2745,Z2745⟩,⟨Z3619,(R (R Z7187 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,Z7610,(R u65 Z127 65)⟩,⟨Z1346,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1346,Z1346⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5603,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z2947,Z6592,Z2947,Z2947⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R Z7811 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),Z5257,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z5752,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6807 u28 28),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4538,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5362 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z5954,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3424,(R Z6986 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4771 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z1879 45),(R (R Z5484 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2773,Z6256,Z2773,Z2773⟩,⟨Z3672,Z7311,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,Z7375,(R u65 Z26 65)⟩,⟨(R u88 Z1177 88),(R Z4800 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1957,Z5521,Z1957,Z1957⟩,⟨(R Z2810 u39 39),Z6412,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4035 u72 72),(R Z7706 u28 28),(R u65 Z226 65)⟩,⟨Z1386,(R Z5195 u84 84),Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z5645,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2998 u106 106),Z6690,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z530,Z4354,Z530,Z530⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5286 u39 39) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2513 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3208 u128 128),Z6854,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z929,Z4612,Z929,Z929⟩,⟨Z1799,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1799,Z1799⟩,⟨Z2654,(R (R Z6028 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3506,(R (R Z7052 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R Z7513 u28 28),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z4825 u72 72),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z2044,Z5549,Z2044,Z2044⟩,⟨Z2846,(R Z6510 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z283,Z4210,Z7739,Z283⟩,⟨Z1408,Z5217,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R Z5684 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3031,Z6723,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4416,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1565 29),Z5308,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R (R Z5824 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,(R (R Z6883 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4640 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,Z5430,Z1828,Z1828⟩,⟨(R u49 Z2688 49),Z6096,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3574,Z7137,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R Z7579 u28 28),(R u1 Z99 1)⟩,⟨Z1317,(R Z4849 u72 72),Z1317,Z1317⟩,⟨(R (R Z2078 u72 72) u103 103),Z5576,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2901 49),Z6558,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z343,(R Z4254 u84 84),(R (R Z7775 u64 64) u128 128),Z343⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3050,Z6770,Z3050,Z3050⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z4483 u39 39) u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1606,(R Z5342 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z5855,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1082 93),Z4706,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5464,Z1854,Z1854⟩,⟨Z2751,(R Z6192 u28 28),Z2751,Z2751⟩,⟨Z3635,(R Z7242 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,(R Z3984 u72 72),Z7621,Z139⟩,⟨Z1352,(R Z4874 u72 72),Z1352,Z1352⟩,⟨Z2189,Z5612,Z2189,Z2189⟩,⟨Z2959,(R (R Z6600 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z420 1),(R Z4310 u84 84),Z7834,(R u1 Z420 1)⟩,⟨(R u93 Z1492 93),Z5264,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5758,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6813,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z830,(R (R Z4558 u39 39) u103 103),Z830,Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5372 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z5974,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3454,Z6992,Z3454,Z3454⟩⟩,⟨⟨(R u88 Z1134 88),(R Z4775 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1917 109),Z5494,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,(R (R Z6291 u64 64) u128 128),Z2777,Z2777⟩,⟨Z3690,(R Z7321 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,Z7386,(R u65 Z30 65)⟩,⟨(R u88 Z1181 88),(R Z4804 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,Z5528,Z1967,Z1967⟩,⟨Z2820,Z6432,Z2820,Z2820⟩⟩,⟨⟨Z244,(R Z4040 u72 72),(R Z7718 u28 28),Z244⟩,⟨Z1391,(R Z5199 u84 84),Z1391,Z1391⟩,⟨(R u44 Z2248 44),(R (R Z5655 u39 39) u103 103),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3006,(R (R Z6700 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z539 76),Z4364,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1528 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3232 u64 64),Z6861,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4625 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5408 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,(R Z6058 u28 28),Z2665,Z2665⟩,⟨Z3525,(R (R Z7067 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7520 u28 28),(R u65 Z65 65)⟩,⟨Z1254,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1254,Z1254⟩,⟨Z2048,Z5554,Z2048,Z2048⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6520 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4223 u39 39) u103 103),Z7745,(R Z296 u72 72)⟩,⟨Z1412,Z5225,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z5695,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3035,Z6734,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4435,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1569 29),Z5312,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨Z999,(R (R Z4646 u39 39) u103 103),Z999,Z999⟩,⟨(R u44 Z1832 44),Z5440,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2714 113),(R Z6126 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3594,Z7150,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R Z7585 u28 28),(R u1 Z103 1)⟩,⟨(R Z1330 u28 28),(R Z4858 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4262 u84 84),(R (R Z7790 u64 64) u128 128),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1473 29),Z5246,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u44 Z3055 44),Z6775,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4506,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5349 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2587 49),Z5861,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3380,(R Z6948 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z1095,Z4722,Z1095,Z1095⟩,⟨Z1863,Z5475,Z1863,Z1863⟩,⟨Z2762,Z6216,Z2762,Z2762⟩,⟨Z3644,Z7251,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3999 u72 72),(R (R Z7632 u64 64) u128 128),(R Z162 u12 12)⟩,⟨Z1356,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1356,Z1356⟩,⟨Z2205,Z5622,Z2205,Z2205⟩,⟨Z2973,Z6656,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z452 65),Z4319,(R (R Z7848 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),Z5268,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R (R Z5765 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6833 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R Z5380 u84 84),Z1735,Z1735⟩,⟨Z2635,(R Z5986 u28 28),Z2635,Z2635⟩,⟨Z3460,Z6997,Z3460,Z3460⟩⟩,⟨⟨Z1140,(R Z4783 u72 72),Z1140,Z1140⟩,⟨Z1931,Z5500,Z1931,Z1931⟩,⟨Z2781,(R Z6358 u28 28),Z2781,Z2781⟩,⟨Z3725,(R (R Z7331 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z4790 u72 72) u84 84),Z1167,Z1167⟩,⟨Z1943,Z5505,Z1943,Z1943⟩,⟨Z2786,Z6380,Z2786,Z2786⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7695 u28 28),(R u76 Z182 76)⟩,⟨Z1374,(R Z4898 u72 72),Z1374,Z1374⟩,⟨Z2232,(R (R Z5628 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2987,(R (R Z6670 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u14 Z476 14),Z4334,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1501 29),Z5276,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z5776,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3180 u64 64),Z6842,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4592 u39 39) u103 103),Z883,Z883⟩,⟨Z1761,(R Z5388 u84 84),Z1761,Z1761⟩,⟨Z2647,Z5998,Z2647,Z2647⟩,⟨Z3467,Z7013,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R (R Z7397 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1193,(R Z4814 u72 72),Z1193,Z1193⟩,⟨Z1973,Z5540,Z1973,Z1973⟩,⟨(R Z2836 u103 103),(R (R Z6448 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4190 u84 84),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u14 Z261 14)⟩,⟨Z1396,(R Z5207 u84 84),Z1396,Z1396⟩,⟨(R u44 Z2259 44),Z5667,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3018,(R (R Z6712 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4390 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1552 u78 78),Z5301,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2522,Z5807,Z2522,Z2522⟩,⟨(R Z3258 u128 128),Z6872,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z959,(R (R Z4631 u39 39) u103 103),Z959,Z959⟩,⟨Z1819,(R Z5416 u84 84),Z1819,Z1819⟩,⟨(R Z2676 u84 84),Z6080,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3536,Z7101,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R (R Z7545 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z4838 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2053 u39 39),(R (R Z5562 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2876 88),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z302,Z4241,(R (R Z7758 u64 64) u128 128),Z302⟩,⟨Z1446,Z5231,Z1446,Z1446⟩,⟨(R u109 Z2323 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,(R (R Z6747 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4450,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5324 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R (R Z5833 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,Z6911,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4682,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1837,Z5454,Z1837,Z1837⟩,⟨Z2736,Z6154,Z2736,Z2736⟩,⟨Z3616,(R (R Z7171 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7599,(R u65 Z118 65)⟩,⟨Z1342,(R Z4865 u72 72),Z1342,Z1342⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5593,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2939 113),Z6584,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,(R Z4280 u84 84),Z7805,Z360⟩,⟨(R u93 Z1485 93),Z5253,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z5746,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3082,Z6801,Z3082,Z3082⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4523 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5357 u84 84),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2602 113),Z5867,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R Z6982 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4768 u72 72) u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),Z5480,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,(R (R Z6232 u64 64) u128 128),Z2770,Z2770⟩,⟨Z3665,(R (R Z7282 u64 64) u128 128),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7364,(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),(R (R Z4797 u72 72) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z5511,Z1951,Z1951⟩,⟨Z2796,(R (R Z6400 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z200 1),(R Z4030 u72 72),(R Z7702 u28 28),(R u1 Z200 1)⟩,⟨(R Z1383 u28 28),(R Z4902 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2237 u108 108),Z5638,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2995 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4340 u39 39) u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1505 29),Z5281,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3205 u128 128),Z6848,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z907,Z4604,Z907,Z907⟩,⟨(R Z1787 u39 39),(R (R (R Z5393 u39 39) u84 84) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2651,Z6016,Z2651,Z2651⟩,⟨Z3500,(R (R Z7026 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,Z7498,(R u1 Z41 1)⟩,⟨(R u88 Z1236 88),(R Z4822 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2030,Z5545,Z2030,Z2030⟩,⟨Z2840,(R Z6500 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z265 14),Z4203,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u14 Z265 14)⟩,⟨Z1404,Z5213,Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3028,(R Z6720 u28 28),Z3028,Z3028⟩⟩,⟨⟨Z554,Z4404,Z554,Z554⟩,⟨(R u29 Z1556 29),Z5305,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z5815,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,Z6879,Z3263,Z3263⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4636 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨(R Z2680 u84 84),Z6088,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3564,(R Z7126 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3857,(R (R Z7556 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1304,(R Z4846 u72 72),Z1304,Z1304⟩,⟨Z2068,Z5572,Z2068,Z2068⟩,⟨(R u88 Z2885 88),Z6552,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z323 u39 39),Z4248,(R (R Z7768 u64 64) u128 128),(R Z323 u39 39)⟩,⟨(R u76 Z1455 76),Z5238,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2328 109),Z5720,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3047,Z6759,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4462,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5335 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1070 93),Z4690,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5459,Z1848,Z1848⟩,⟨Z2748,(R (R Z6168 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3620,(R Z7204 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R (R Z7611 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1347,(R Z4871 u72 72),Z1347,Z1347⟩,⟨(R u44 (R u42 Z2152 42) 44),Z5605,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u42 Z2952 42),Z6596,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4294 u84 84),(R (R Z7814 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6809,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4550,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z5956,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3427,(R Z6987 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u88 Z1124 88),(R Z4772 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1894 u39 39),(R (R Z5485 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2774,Z6270,Z2774,Z2774⟩,⟨Z3675,Z7314,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R (R Z7376 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u88 Z1178 88),(R Z4801 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1962,(R (R Z5524 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2815,Z6416,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u72 72),(R Z7707 u28 28),(R u65 Z227 65)⟩,⟨Z1388,(R Z5196 u84 84),Z1388,Z1388⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5646,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z2999,Z6692,Z2999,Z2999⟩⟩,⟨⟨Z531,Z4356,Z531,Z531⟩,⟨(R u29 Z1509 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3209,(R (R Z6855 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z930 u84 84),Z4614,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,(R Z5403 u84 84),Z1800,Z1800⟩,⟨Z2659,Z6030,Z2659,Z2659⟩,⟨Z3512,Z7059,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R Z7516 u28 28),(R u1 Z45 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4827 u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2045,Z5550,Z2045,Z2045⟩,⟨Z2852,(R Z6512 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z292,Z4215,(R (R Z7740 u64 64) u128 128),Z292⟩,⟨Z1409,Z5218,Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3032,Z6725,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z593 76),Z4418,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1566 29),Z5309,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z5825 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,(R Z6890 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z988,(R (R Z4642 u39 39) u103 103),Z988,Z988⟩,⟨(R u44 Z1829 44),Z5434,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2693 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3575,Z7139,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R Z7580 u28 28),(R u1 Z100 1)⟩,⟨Z1327,(R Z4850 u72 72),Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),Z5577,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u49 Z2908 49),Z6560,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4256 u84 84),Z7784,(R Z347 u72 72)⟩,⟨(R u29 Z1469 29),Z5243,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R (R Z5727 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3051,Z6771,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4494,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5343 u84 84),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2578 49),Z5856,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1083 93),Z4708,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,(R (R Z5465 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2754,Z6194,Z2754,Z2754⟩,⟨Z3639,(R Z7245 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u72 72) u84 84),(R (R Z7622 u64 64) u128 128),Z141⟩,⟨Z1353,(R Z4875 u72 72),Z1353,Z1353⟩,⟨(R u44 Z2197 44),Z5613,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u42 Z2962 42),Z6606,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4313,Z7838,(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z5265,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2470 80),(R (R Z5762 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6815,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4559 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z5976,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3455,Z6993,Z3455,Z3455⟩⟩,⟨⟨(R u88 Z1135 88),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1920 u103 103),Z5495,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,(R (R Z6292 u64 64) u128 128),Z2778,Z2778⟩,⟨Z3691,Z7324,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3771,(R (R Z7387 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u88 Z1182 88),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1968,Z5531,Z1968,Z1968⟩,⟨Z2822,Z6434,Z2822,Z2822⟩⟩,⟨⟨Z247,(R Z4042 u72 72),(R Z7720 u28 28),Z247⟩,⟨Z1392,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1392,Z1392⟩,⟨(R u44 Z2250 44),Z5658,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z541 76),Z4366,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1530 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z5802,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3233 u64 64),(R (R Z6862 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z934,(R (R Z4626 u39 39) u103 103),Z934,Z934⟩,⟨(R Z1814 u103 103),(R Z5409 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,Z6064,Z2666,Z2666⟩,⟨Z3528,Z7082,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R Z4834 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,Z5555,Z2049,Z2049⟩,⟨Z2867,(R Z6524 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4224 u39 39) u103 103),Z7746,(R (R Z297 u72 72) u78 78)⟩,⟨Z1440,Z5226,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5698,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z6735,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4438 u39 39) u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1580 93),(R Z5316 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,Z6903,Z3327,Z3327⟩⟩,⟨⟨Z1005,(R (R Z4647 u39 39) u103 103),Z1005,Z1005⟩,⟨(R u44 Z1833 44),Z5442,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2719 113),Z6132,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3595,(R (R Z7151 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R Z7586 u28 28),(R u1 Z104 1)⟩,⟨(R Z1333 u28 28),(R Z4859 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5582,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2927 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4265 u84 84),(R (R Z7793 u64 64) u128 128),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),Z5247,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u44 Z3060 44),(R (R Z6778 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4510,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5350 u84 84),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2588 49),Z5863,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3385,(R (R Z6958 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z1101,Z4724,Z1101,Z1101⟩,⟨(R Z1865 u108 108),Z5476,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2763,Z6218,Z2763,Z2763⟩,⟨Z3645,Z7259,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4006 u72 72),(R Z7688 u28 28),(R Z163 u12 12)⟩,⟨Z1357,(R (R (R Z4880 u39 39) u72 72) u103 103),Z1357,Z1357⟩,⟨Z2209,Z5623,Z2209,Z2209⟩,⟨Z2976,Z6658,Z2976,Z2976⟩⟩,⟨⟨Z455,Z4322,(R (R Z7851 u64 64) u128 128),Z455⟩,⟨(R u93 Z1497 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6834 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4583,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R Z5381 u84 84),Z1750,Z1750⟩,⟨Z2643,(R Z5988 u28 28),Z2643,Z2643⟩,⟨Z3462,(R (R Z7000 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1146,(R (R Z4785 u72 72) u84 84),Z1146,Z1146⟩,⟨Z1934,Z5501,Z1934,Z1934⟩,⟨Z2782,Z6362,Z2782,Z2782⟩,⟨Z3729,(R Z7344 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31708 ok31708)
