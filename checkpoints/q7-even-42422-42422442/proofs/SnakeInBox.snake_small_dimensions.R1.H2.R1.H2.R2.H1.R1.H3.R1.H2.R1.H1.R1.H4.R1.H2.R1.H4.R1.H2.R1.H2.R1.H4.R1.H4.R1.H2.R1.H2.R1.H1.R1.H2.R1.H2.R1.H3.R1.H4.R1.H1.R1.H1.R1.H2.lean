import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s25252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530458210348) (lf 57349) (lf 57349)) (node (lf 1026913085091496068) (lf 8265096202707324796972) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 118759604289584) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143286557491204) (lf 7379400274593406222360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 10402988040) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 140747018207246) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 1153049061244076102) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358739894408) (lf 711654508266242076) (lf 114358739894408) (lf 114358739894408)) (node (lf 105015642742935) (lf 134150821691414) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 127554355527716) (lf 119311441748119) (lf 119311441748119)) (lf 3227943)) (node (node (lf 7896026205551489900678) (lf 7379562407478526738462) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 118760544624710) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 17181769832) (lf 1827031) (lf 1827031)) (lf 878288799225069596))) (node (node (node (lf 1335435) (lf 100060793167926) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 1008901980485697582) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455598217) (lf 1062968268442927112) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 134155988697136) (lf 7047258185) (lf 7047258185))) (node (node (lf 110512261243017) (lf 6420223625954293252120) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 10403020812) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432137) (lf 1098987170662236180) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 140753327816812) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 7527055294175667142684) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 747687708499165220) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 12348489776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211591)) (node (node (lf 828746454143238280) (lf 963857187447881758) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744825) (lf 1071984265065775208) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 828752495148138532) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 954848888547205148))) (node (node (node (lf 10000343173) (lf 918844288233209928) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 954863182198456374) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 6789140486433576091660) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 134154915610680) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887797121270128132100) (lf 7084333434206809341976) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 698140415144149006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 16375791638) (lf 1744981) (lf 1744981)) (lf 140753998954686)) (node (node (lf 954846693886673028) (lf 7896107269240841109532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107875993) (lf 936839992360697894) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627771322520) (lf 130854232637496) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195245)) (node (node (lf 103914386137229) (lf 8265006128515753967656) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 127552476479496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8560181053094384680996) (lf 1892547) (lf 1892547)) (lf 918821190502998046))) (node (node (node (lf 4764852231) (lf 117653516173379) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 8265096213702441074752) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724033677) (lf 91268994875406) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936173) (lf 1071975471724216388) (lf 17248936173) (lf 17248936173))) (node (node (lf 1171471) (lf 7822320290746845429784) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 747682760227078164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330671253) (lf 1098992668354674710) (lf 121510330671253) (lf 121510330671253)) (lf 3260681)) (node (node (lf 118207768879251) (lf 7379472335485979164702) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 882806692436803640) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 130855172161606) (lf 15101305037) (lf 15101305037)) (lf 756694357796782104)) (node (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1098969577670623240) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 1098979475288686630) (lf 15638241477) (lf 15638241477)) (lf 1008913530189774888)))) (node (node (node (node (lf 548871) (lf 900827139535339566) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 8264961095818015064110) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 7674737322161552801800) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 140749836845104) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152083657170948) (lf 8264843990133075312664) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926672416781) (lf 828747552714588168) (lf 59926672416781) (lf 59926672416781)) (node (lf 4058707078566841499662) (lf 1153052356020912142) (lf 4058707078566841499662) (lf 4058707078566841499662)) (node (lf 1108019665060905138) (lf 1062968273274765392) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1204243) (lf 6420223628153316507676) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1269808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 135250937036836) (lf 119311441649815) (lf 119311441649815)) (lf 3178801)) (node (node (lf 31337759301653) (lf 7896071241543333707806) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 134153707413574) (lf 1581247) (lf 1581247)) (node (lf 6510329936) (lf 17181802604) (lf 6510329936) (lf 6510329936)) (lf 878296495806578716))) (node (node (node (lf 7158066364012550996100) (lf 900825489529700416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 7527136373262611120182) (lf 1384489) (lf 1384489)) (node (lf 128107668971721) (lf 1153049057083326472) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241481) (lf 135256305745968) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 7822176175558769311768) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 828747552983023628) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206729) (lf 1153035863748902932) (lf 15101206729) (lf 15101206729)) (node (lf 16577650871) (lf 1153056760107286632) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 7379517370382741323804) (lf 5704491029) (lf 5704491029)) (node (lf 4362543145) (lf 891802890870751259) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509769) (lf 1769520) (lf 123709622509769) (lf 123709622509769)) (lf 3178833)) (node (node (lf 972878684850651272) (lf 8265105202209998159902) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441922748) (lf 1108015261108060268) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564909264) (lf 1071946878650023972) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 1008892084880957468))) (node (node (node (lf 11074117765) (lf 954873085252239432) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 8265105215404137693238) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 828739301008605196) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7674737355146901635140) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758472331) (lf 7895990173451506008088) (lf 13758472331) (lf 13758472331)) (node (lf 26941189365801) (lf 85221681004558) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704810516) (lf 6789140491931134230550) (lf 5704810516) (lf 5704810516)) (lf 2105537)) (node (node (lf 17044108140563) (lf 8265060165114212745244) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532897432) (lf 1071947981182058534) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 114362363281476) (lf 1827037) (lf 1827037)) (lf 3162479)) (node (node (lf 990895282651873428) (lf 7896107275837910876200) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115943859833552900) (lf 17180983304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 134154915446820) (lf 1925283) (lf 1925283)) (lf 963857187447791646))) (node (node (node (lf 10134560903) (lf 123158389325902) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 1008916274136858696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886822541) (lf 130851414065166) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936145) (lf 1153051260133146692) (lf 17248936145) (lf 17248936145))) (node (node (lf 10671480971) (lf 7896125281440327368728) (lf 10671480971) (lf 10671480971)) (node (lf 3758506004) (lf 118757658886164) (lf 3758506004) (lf 3758506004)) (node (lf 9003002018649834406036) (lf 140751985098774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244301)) (node (node (lf 100615582834823) (lf 8264916051025648255006) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 134152767078427) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 14497218640) (lf 14832738461) (lf 14832738461)) (lf 864780748853870616)) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 118756382998536) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 8707800042780114944038) (lf 15906676901) (lf 15906676901)) (lf 878297596391964716)))) (node (node (node (node (lf 1204357) (lf 918841538044854318) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 7527172397661583638574) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 1098987169856929800) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 118760543928368) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001325703) (lf 6715326495137909162008) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 1044920334828765192) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 101165002326036) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706416615636) (lf 8707908152260916215888) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12013707411) (lf 8264898035527627112476) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 13959913552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 107763280150566) (lf 135804116164759) (lf 135804116164759)) (lf 3326257)) (node (node (lf 101715094462613) (lf 7822320294045380313118) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 1044949473161969744) (lf 12819226783) (lf 12819226783)) (node (lf 794704) (lf 747687701318516772) (lf 794704) (lf 794704)) (lf 878301993364799516))) (node (node (node (lf 2483101701) (lf 105558351306816) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 900819986267308086) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 140753864032264) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 8560172056890246201400) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 6715389545532692463640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 118757658820620) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1099005862360186900) (lf 5839167571) (lf 5839167571)) (lf 966712)) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 117108525670547) (lf 117108525670547)) (node (lf 466985) (lf 1062939682415673380) (lf 466985) (lf 466985)) (node (lf 123709622493337) (lf 1998896) (lf 123709622493337) (lf 123709622493337)) (lf 3318163)) (node (node (lf 1286299) (lf 8264916056523206393896) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 90169080578056) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8560118002699601379364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 774708756708950046))) (node (node (node (lf 13221798021) (lf 112161125417036) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 7896107289032050409536) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 972885281047347212) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493358686254) (lf 1153030369411907652) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 13758472325) (lf 8264961083723387158552) (lf 13758472325) (lf 13758472325)) (node (lf 1369121227842879528) (lf 118757658837006) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704470319301) (lf 8560027923010472411158) (lf 134704470319301) (lf 134704470319301)) (lf 3187075)) (node (node (lf 47832447000599) (lf 8265096193911231774748) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 108862053597232) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 130855037943876) (lf 1827027) (lf 1827027)) (lf 3342703)) (node (node (lf 423372451913875478) (lf 8265096200508301541416) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 117111747289221) (lf 1098968478158979080) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1099008062457217060) (lf 7315726437) (lf 7315726437)) (lf 878296496611885096))) (node (node (node (lf 11208351879) (lf 1008923975214694486) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 7896161338824648720460) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 6789140487533087719438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248886993) (lf 8560226107782356140102) (lf 17248886993) (lf 17248886993))) (node (node (lf 11745353871) (lf 8265096191712208519192) (lf 11745353871) (lf 11745353871)) (node (lf 4353710855362368127014) (lf 738675561106538518) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 1761367) (lf 1153056754604359702) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 118208171532435) (lf 783713201815928862) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 118760410406980) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 16376266832) (lf 6510338127) (lf 6510338127)) (lf 107212584894488)) (node (node (lf 3020234789) (lf 8265042159511796252716) (lf 3020234789) (lf 3020234789)) (node (lf 8486466154191170060422) (lf 7231952413996934955016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 140751985229862) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 918828887084204067)))) (node (node (node (node (lf 1204359) (lf 1008901984982138926) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 7896125293534955274286) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125705) (lf 8707800026287440527368) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 129756868476976) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 7822131139562495524888) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062944631225090188) (lf 140747891343368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256791076936) (lf 7305649324896429572116) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986896951) (lf 1062977069904658536) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 7822194192156302082076) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 15973179502) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 129753513033766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227973)) (node (node (lf 101715094446217) (lf 7822338308443889827870) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738289111088) (lf 140751448268880) (lf 35738289111088) (lf 35738289111088)) (node (lf 123709890961617) (lf 8560036937906308562980) (lf 123709890961617) (lf 123709890961617)) (lf 918841536836894748))) (node (node (node (lf 4630618117) (lf 1008911880586788928) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 918834384776822838) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 9395634188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 8560181064089500958776) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 7822194189957278826520) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971407) (lf 134150821609484) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 90170020102166) (lf 16309215443) (lf 16309215443)) (lf 17248936127)) (node (node (lf 117108525670533) (lf 8265006121918684200988) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543129) (lf 140748495478820) (lf 4362543129) (lf 4362543129)) (node (lf 8265118743802991411352) (lf 114361557975096) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3211625)) (node (node (lf 1286173) (lf 8264925063722461151272) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 107761266884616) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 972885282657959972) (lf 1876163) (lf 1876163)) (lf 878301993499017246))) (node (node (node (lf 1543577607) (lf 963882476215304259) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 8265060184905422045248) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 1153051256375050252) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 1098992671441682500) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 7822284261949826400280) (lf 95118293049477) (lf 95118293049477)) (node (lf 450611) (lf 134150821625870) (lf 450611) (lf 450611)) (node (lf 134704738771141) (lf 1098979474214944790) (lf 134704738771141) (lf 134704738771141)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 756691604051656734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 129752774836272) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 114362497499206) (lf 1728667) (lf 1728667)) (lf 105564055560256)) (node (node (lf 855771350710796430) (lf 783720898397323308) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 7674593206973476683784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1044926379994775590) (lf 7315693605) (lf 7315693605)) (lf 864783498371137576))) (node (node (node (lf 13356032135) (lf 6346382606463792283672) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 698134917183275016) (lf 15772016811) (lf 15772016811)) (node (lf 52232238784583) (lf 8781388847497343172622) (lf 52232238784583) (lf 52232238784583)) (node (lf 140753462165712) (lf 1044953874094161990) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14026924169) (lf 6715326497336932417564) (lf 14026924169) (lf 14026924169)) (node (lf 135802102669463) (lf 891797948437413910) (lf 135802102669463) (lf 135802102669463)) (node (lf 423386199232135190) (lf 107763145932836) (lf 423386199232135190) (lf 423386199232135190)) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 7379517371482252951582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 134153572483099) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 1999064) (lf 6375989279) (lf 6375989279)) (lf 1008889885857701912)) (node (node (lf 125905424130181) (lf 8265060173910305767468) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 8707691939896383438856) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1099008062591434790) (lf 7047274567) (lf 7047274567)) (lf 107213927071788))))) (node (node (node (node (node (lf 90117) (lf 819750800632234030) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 8265105209906579554348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 8707745983091911983112) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1044936275599491120) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152082650513412) (lf 7526974227183351070744) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 738675560167014408) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 1153029266276384782) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1108019662040252486) (lf 16577880275) (lf 16577880275))) (node (node (lf 13959807116) (lf 7822131141761518780444) (lf 13959807116) (lf 13959807116)) (node (lf 135802505322663) (lf 11007123492) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 129753378816036) (lf 122610110881991) (lf 122610110881991)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 7527136360068471586846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 1044943975603830854) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 130857722298476) (lf 14967038111) (lf 14967038111)) (lf 756694358065217564))) (node (node (node (lf 1597579) (lf 107214598160438) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 8265096203806836424750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906181) (lf 134154915217416) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 140753058463792) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793297612932) (lf 6715371531134182948888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 738675560435449868) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206733) (lf 1153030366190682132) (lf 15101206733) (lf 15101206733)) (node (lf 135805995245751) (lf 140753462034542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1946361877) (lf 783712102304301084) (lf 1946361877) (lf 1946361877)) (node (lf 31339772715033) (lf 90170355744804) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509781) (lf 13153894448) (lf 123709622509781) (lf 123709622509781)) (lf 3227975)) (node (node (lf 972861642219094152) (lf 1008893184392675358) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728441) (lf 134155989114984) (lf 141300197728441) (lf 141300197728441)) (node (lf 1013431976714764496) (lf 891802890870849572) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 963859940924637212))) (node (node (node (lf 11074084997) (lf 109962102161480) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 963870381587415094) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 7305649320498383061004) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 1099005864776106040) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887797121271134789636) (lf 7527055291976643887128) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1071952929991475342) (lf 10403037198) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704925252) (lf 17181098006) (lf 5704925252) (lf 5704925252)) (lf 140753462083774)) (node (node (lf 954848892909928580) (lf 8265042150715703230492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288604825) (lf 118758397141030) (lf 106115288604825) (lf 106115288604825)) (node (lf 778323) (lf 16376070200) (lf 778323) (lf 778323)) (lf 3244397)) (node (node (lf 121508719730829) (lf 7527172394363048755240) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336097181701) (lf 129751499767816) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 9076689887159191650340) (lf 1892515) (lf 1892515)) (lf 86866653634590))) (node (node (node (lf 2617434119) (lf 117660831105102) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 8265105220901695832128) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 9529851918) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960209) (lf 134154915708996) (lf 16040960209) (lf 16040960209))) (node (node (lf 43433863667727) (lf 8265042148516679974936) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825623061) (lf 882790749048438804) (lf 3825623061) (lf 3825623061)) (node (lf 134704470204565) (lf 1153035863883120662) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 87421443301511) (lf 7527046288075924013086) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564827) (lf 891813891691561016) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 16376184902) (lf 15101304989) (lf 15101304989)) (lf 774708756306296856)) (node (node (lf 303139) (lf 7896026213243641315372) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1153012773199069192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 9076626837863919976486) (lf 15638241445) (lf 15638241445)) (lf 783720896249823267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918829986595848227) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7379562416274619760686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 972886380290555912) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 118760409694256) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 6198817661073102192664) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 882790748243132424) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 90169885884436) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 1071975472529522768) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1543675923) (lf 7379454319987958022172) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 12349300792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 17181212708) (lf 135804250415255) (lf 135804250415255)) (lf 3211569)) (node (node (lf 31337759285257) (lf 8265006123018195828766) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 1107994370387132486) (lf 12819292335) (lf 12819292335)) (node (lf 6510329936) (lf 17181818990) (lf 6510329936) (lf 6510329936)) (lf 783715955829489692))) (node (node (node (lf 1089541) (lf 918839888039215168) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 864791189248278582) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 8781713103371979554824) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241449) (lf 17181868080) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 7895963151853741735960) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 882790748511567884) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 1062968269248233492) (lf 15101206729) (lf 15101206729)) (node (lf 1112522164304265398) (lf 1099009166800699500) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5704425477) (lf 7527091322972686172188) (lf 5704425477) (lf 5704425477)) (node (lf 4362543129) (lf 891802896575283236) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 15570108464) (lf 123709622509721) (lf 123709622509721)) (lf 3211601)) (node (node (lf 1269787) (lf 6420241649148895789096) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 140753327317100) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214430691536) (lf 134151424835620) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 1008913529384468508))) (node (node (node (lf 13221601413) (lf 963880284506996808) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 7527172407557188288576) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162629) (lf 118756651433996) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 972886384317087812) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049483) (lf 8264925054926368129048) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622125) (lf 882790748645785614) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 7231862349700968775702) (lf 119311307530437) (lf 119311307530437)) (lf 17248821441)) (node (node (lf 17044108140551) (lf 963856087936253980) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717040758936) (lf 134151559929894) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810643) (lf 14497120324) (lf 1810643) (lf 1810643)) (lf 3211631)) (node (node (lf 990895282651873420) (lf 8265042157312772997160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747322053) (lf 6789140484234552836104) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 140751985213476) (lf 1990851) (lf 1990851)) (lf 1008893184392585246))) (node (node (node (lf 11208302727) (lf 963886874261880899) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 8265105225299742343240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132676) (lf 16375726094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919785) (lf 140753864523844) (lf 17248919785) (lf 17248919785))) (node (node (lf 11745222795) (lf 8265060162915189489688) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1044920335634071572) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 8707908120375079010326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303)) (node (node (lf 118207768879239) (lf 6715398556030482104350) (lf 118207768879239) (lf 118207768879239)) (node (lf 855787295240175770) (lf 140749837656120) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008927826794610844) (lf 127557308317776) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 900809545872900120)) (node (node (lf 1400995) (lf 7527172396562072010796) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 1044909887320358920) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1044953871946678310) (lf 16443547845) (lf 16443547845)) (lf 864785697394393132)))) (node (node (node (node (lf 1335429) (lf 95668451000366) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 900815588220796974) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311039013063) (lf 1153030365385375752) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911047) (lf 118761215098928) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 7084261376612771282968) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 1062934733338279944) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 14496727060) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615636) (lf 1153049061915164752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14161191059) (lf 6420241642551826022428) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1769627) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 108862791794726) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 101715094462601) (lf 7896107270340352737310) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564847) (lf 1062963871671484496) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 6789149506826970382372) (lf 123710025179345) (lf 123710025179345)) (lf 864780749122306076))) (node (node (node (lf 4630585349) (lf 107215269249088) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 7822320307239519846454) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 6051171644292049518604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8707746009480191049784) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 7084324427007554584600) (lf 1155085) (lf 1155085)) (node (lf 2287612463763440320526) (lf 1044920335097200652) (lf 2287612463763440320526) (lf 2287612463763440320526)) (node (lf 102158438002440724053245970) (lf 1153049057888632852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 852024)) (node (node (lf 86321931657349) (lf 7527136358968959959068) (lf 86321931657349) (lf 86321931657349)) (node (lf 466969) (lf 1071946881670430756) (lf 466969) (lf 466969)) (node (lf 119311307448473) (lf 2097200) (lf 119311307448473) (lf 119311307448473)) (lf 3162467)) (node (node (lf 1302683) (lf 7379481348182792060968) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 91268592222216) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 8707691955289546227748) (lf 1892581) (lf 1892581)) (lf 774706001822973982))) (node (node (node (lf 7231862348606289805445) (lf 112163272900684) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 8265042170506912530496) (lf 101716168335525) (lf 101716168335525)) (node (lf 486432745389113412) (lf 972891878117212172) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1958123) (lf 972891881875308612) (lf 1958123) (lf 1958123))) (node (node (lf 11611119757) (lf 7379562404179991855128) (lf 11611119757) (lf 11611119757)) (node (lf 1369129474381430828) (lf 1044920335231418382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 8781388851895389683734) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 47832446984211) (lf 8265105201110486532124) (lf 47832446984211) (lf 47832446984211)) (node (lf 417835) (lf 114359611818032) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 16376168516) (lf 1827019) (lf 1827019)) (lf 3252619)) (node (node (lf 423372451913875470) (lf 8265105207707556298792) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 125908377182341) (lf 1153011673687425032) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 140753864261668) (lf 7047258181) (lf 7047258181)) (lf 783718705078321192))) (node (node (node (lf 13355835527) (lf 1008923970718318659) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 8265096220299510841420) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7231862345302922264590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198504) (lf 8707800060372300988486) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 783713206178758790) (lf 8265105198911463276568) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4353710855362368126998) (lf 747682760361295894) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 47834326425623) (lf 91270471270436) (lf 47834326425623) (lf 47834326425623)) (lf 3178789)) (node (node (lf 100615985488007) (lf 7822203200455068467230) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565801250972) (lf 1044942876092203076) (lf 105565801250972) (lf 105565801250972)) (node (lf 6510338079) (lf 17181573200) (lf 6510338079) (lf 6510338079)) (lf 954852741401444376)) (node (node (lf 88255274378863047984037892) (lf 918828887218683948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 7305739390291907379208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 8707908129171172032550) (lf 1892455) (lf 1892455)) (lf 918828892922937388)))) (node (node (node (node (lf 1335431) (lf 1008901980485607470) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 8265060175009817395246) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1098992667415150600) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 16376332336) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342651529) (lf 7895918115857467949080) (lf 11342651529) (lf 11342651529)) (node (lf 1062952877763674252) (lf 698136016963354636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791060552) (lf 1098979474080727060) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986798647) (lf 1071984269159415912) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 7895981168451274506268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 1998875) (lf 466999) (lf 466999)) (node (lf 9076798002144061571222) (lf 130853024677926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293509)) (node (node (lf 119307280490633) (lf 7896125284738862252062) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362584120) (lf 127557845606504) (lf 4362584120) (lf 4362584120)) (node (lf 141302345474265) (lf 8781397866791225835556) (lf 141302345474265) (lf 141302345474265)) (lf 85767142006812))) (node (node (node (lf 4630683653) (lf 1008911876090257472) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 7822338321638029361206) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 108861046964236) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1098987173078155320) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217674757) (lf 7895981166252251250712) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403384938639) (lf 1107970729880502284) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 101165136543766) (lf 14430134419) (lf 14430134419)) (lf 16577847487)) (node (node (lf 702645114753925252) (lf 7527172387765978988572) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825541145) (lf 91269867372582) (lf 3825541145) (lf 3825541145)) (node (lf 1008925627905638552) (lf 14497022008) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309929)) (node (node (lf 15944663597068) (lf 7084369471799921393704) (lf 15944663597068) (lf 15944663597068)) (node (lf 1663171) (lf 108860778528776) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8560172045895129923620) (lf 1876131) (lf 1876131)) (lf 864780749256523806))) (node (node (node (lf 2617319431) (lf 1008918477656555596) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 954868679756595264) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 1098959682468478990) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958063) (lf 1153035866970128452) (lf 1958063) (lf 1958063))) (node (node (lf 112710479093893) (lf 7896071238244798824472) (lf 112710479093893) (lf 112710479093893)) (node (lf 942131) (lf 140747891392526) (lf 942131) (lf 942131)) (node (lf 119311307415701) (lf 1153022669743390742) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 84023517546408279848181766) (lf 7895963155152276619294) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 130852286480432) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 14497136710) (lf 1663131) (lf 1663131)) (lf 734172511369134104)) (node (node (lf 999886538786652302) (lf 7895990184446622285868) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 972868788104249352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 134151559053350) (lf 6778560549) (lf 6778560549)) (lf 918841537642201128))) (node (node (node (lf 1122313) (lf 6420169582758764707864) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 698136016694919176) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806791) (lf 1098968478561632270) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753327947984) (lf 134154915725382) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14026907785) (lf 7084261378811794538524) (lf 14026907785) (lf 14026907785)) (node (lf 100617327796375) (lf 936833944711200790) (lf 100617327796375) (lf 100617327796375)) (node (lf 531476438915366934) (lf 108862657576996) (lf 531476438915366934) (lf 531476438915366934)) (lf 3326245)) (node (node (lf 7895918115861830975622) (lf 7527091324072197799966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 134153573195844) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 2097368) (lf 15101321431) (lf 15101321431)) (lf 1008913529116033048)) (node (node (lf 774711505958748292) (lf 963864884029276204) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 40136939708425) (lf 7305793433487435923464) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1153052357631524902) (lf 7047274535) (lf 7047274535)) (lf 1008900880973791267))))) (node (node (node (node (node (lf 90119) (lf 864786796906020910) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 7379517380278345973806) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1098986070345285640) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1062950674377408560) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 702645109988229144) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 747682759421771784) (lf 26941055082509) (lf 26941055082509)) (node (lf 4058707078566841499718) (lf 1044953870336065550) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 16577880243) (lf 140753864540230) (lf 16577880243) (lf 16577880243))) (node (node (lf 13959807112) (lf 7895918118056491204636) (lf 13959807112) (lf 13959807112)) (node (lf 135801968320663) (lf 11141341222) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 130852890460196) (lf 122610110881943) (lf 122610110881943)) (lf 3309863)) (node (node (lf 1253401) (lf 864777995108745246) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 1062958374113345606) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 16376496236) (lf 1826975) (lf 1826975)) (lf 878294296783290396))) (node (node (node (lf 1335443) (lf 1008906378532118582) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 8265105211006091182126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 140751984984072) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 134156257165360) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 7084306412609045069848) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 747682759690207244) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206733) (lf 8707800032884510294036) (lf 15101206733) (lf 15101206733)) (node (lf 16577781975) (lf 17181868248) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 7895990175650529263644) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 828752501791981604) (lf 3825655849) (lf 3825655849)) (node (lf 119311441764553) (lf 13288128560) (lf 119311441764553) (lf 119311441764553)) (lf 3293511)) (node (node (lf 972878684850667668) (lf 7896161313535881281566) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624304824) (lf 140753058881640) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 118758262046756) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 963877533110681628))) (node (node (node (lf 13221568645) (lf 109964249645128) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 1008906378532208694) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 972867688861040652) (lf 15772246155) (lf 15772246155)) (node (lf 15906676941) (lf 1099008063799394360) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537246859) (lf 783709903281045528) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 738675560569667598) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734747664404) (lf 6125057705276382412822) (lf 46734747664404) (lf 46734747664404)) (lf 135255903944894)) (node (node (lf 954848893111279748) (lf 918820091125661724) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 864792845495894168) (lf 1044926383417786406) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778315) (lf 17181376568) (lf 778315) (lf 778315)) (lf 3309933)) (node (node (lf 846763051944411276) (lf 900812289685913640) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 16375676936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1044953871812460580) (lf 1990891) (lf 1990891)) (lf 107212987547678))) (node (node (node (lf 4765048839) (lf 123156241842254) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 918844280381472840) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960629957) (lf 101164599672846) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936169) (lf 140751985475652) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961593105863866925062) (lf 918817892102406168) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825508373) (lf 891797948303196180) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406084) (lf 1062968269382451222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 100615985504407) (lf 774706002561171486) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 1062950677531951160) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 135253218738246) (lf 14832804045) (lf 14832804045)) (lf 783715955561054232)) (node (node (lf 319523) (lf 8264961094718503436332) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 828737101985349640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 972885282792177702) (lf 16443613413) (lf 16443613413)) (lf 783720904101576748)))) (node (node (node (node (lf 1106053) (lf 918829992434565166) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 7527136368864564609070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 8560181037701221892104) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 134153572483120) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520455) (lf 6346391613663047041048) (lf 11342520455) (lf 11342520455)) (node (lf 486415151055323148) (lf 891797947497889800) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 44535523156041) (lf 91269397528596) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443654372) (lf 134154915807312) (lf 16443654372) (lf 16443654372))) (node (node (lf 5570207763) (lf 756690504540028956) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 13154607172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 11140464678) (lf 135804116164807) (lf 135804116164807)) (lf 3244337)) (node (node (lf 30788003479560) (lf 7527172388865490616350) (lf 30788003479560) (lf 30788003479560)) (node (lf 12819292319) (lf 140750777180230) (lf 12819292319) (lf 12819292319)) (node (lf 794718) (lf 16510779510) (lf 794718) (lf 794718)) (lf 878297595318222876))) (node (node (node (lf 872488965) (lf 918841539252813888) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 8265006136212335362102) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 1099008060578168840) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 7305793459875714990136) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476787339) (lf 8264898033328603856920) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 891797947766325260) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712329) (lf 134154915315732) (lf 1712329) (lf 1712329)) (node (lf 7986815033) (lf 1108019664724607086) (lf 7986815033) (lf 7986815033))) (node (node (lf 86321931657363) (lf 819740899323330588) (lf 86321931657363) (lf 86321931657363)) (node (lf 532537) (lf 118758262923300) (lf 532537) (lf 532537)) (node (lf 119311441666201) (lf 15838576688) (lf 119311441666201) (lf 119311441666201)) (lf 3244369)) (node (node (lf 237595) (lf 7527046293573482151976) (lf 237595) (lf 237595)) (node (lf 140750441906360) (lf 134156391768174) (lf 140750441906360) (lf 140750441906360)) (node (lf 843877) (lf 140748494602276) (lf 843877) (lf 843877)) (lf 756694358199435294))) (node (node (node (lf 11074183301) (lf 1008916278633300040) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 900825483825446976) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388872717) (lf 134149814222860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8560181070686570725444) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 7084369463003828371480) (lf 10537246853) (lf 10537246853)) (node (lf 35737416622121) (lf 891797947900542990) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704738771155) (lf 7305649325995941199894) (lf 134704738771155) (lf 134704738771155)) (lf 17248821441)) (node (node (lf 30238650343447) (lf 1008892084881047580) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495894168) (lf 1107976778201088038) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 127556503011396) (lf 1810635) (lf 1810635)) (lf 3244399)) (node (node (lf 8117414155484147122316) (lf 8265060171711282511912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 972867688592605192) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1099005863433928740) (lf 1990819) (lf 1990819)) (lf 1008913529518686238))) (node (node (node (lf 13355786375) (lf 1008922871206674499) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 963882476215320652) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8117504253868195217548) (lf 6125057700878335901710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709713) (lf 1153056757691367492) (lf 15906709713) (lf 15906709713))) (node (node (lf 10671480967) (lf 963853888912998424) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 1071941933398343700) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1153049058022850582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 118209782161559) (lf 7379481342685233922078) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 891820488761327684) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 129756331606096) (lf 1826911) (lf 1826911)) (lf 900827138058944536)) (node (node (lf 1466531) (lf 900814488709169196) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 134149545787400) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 1062968270456193062) (lf 16443547813) (lf 16443547813)) (lf 900814494413422636)))) (node (node (node (node (lf 1597573) (lf 107214061289518) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 8265042160611307880494) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035271) (lf 972891877848776712) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 134154377887792) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 7526983234382605828120) (lf 11342520453) (lf 11342520453)) (node (lf 846771849111306380) (lf 1071941932593037320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513254010252525640) (lf 129752305074196) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443539668) (lf 1099008065410007120) (lf 16443539668) (lf 16443539668))) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 15570526312) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 114360350015526) (lf 135804116066455) (lf 135804116066455)) (lf 3178821)) (node (node (lf 119307280507017) (lf 8265042151815214858270) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564831) (lf 1071971070926241872) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 7305658340891777351716) (lf 141302345490649) (lf 141302345490649)) (lf 878307490923020316))) (node (node (node (lf 1409392645) (lf 954868685058244672) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 7896107283534492270646) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 1098959682334261260) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1098986073566511160) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932939) (lf 7527046284777389129752) (lf 42333143932939) (lf 42333143932939)) (node (lf 4058562945784431853582) (lf 1062934733606715404) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 14430150867) (lf 1099008061383475220) (lf 14430150867) (lf 14430150867)) (lf 17249001711)) (node (node (lf 117108525703317) (lf 864776895597117468) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953443865) (lf 134151425712164) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622395033) (lf 107764488110136) (lf 123709622395033) (lf 123709622395033)) (lf 3342691)) (node (node (lf 1269907) (lf 7527055300772736909352) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 9127198728) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1098979475154468900) (lf 1925349) (lf 1925349)) (lf 878296495940796446))) (node (node (node (lf 1105927) (lf 954875276826345539) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 918839882334961728) (lf 92919941079177) (lf 92919941079177)) (node (lf 486432745389113356) (lf 1062968268711362572) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 16040943791) (lf 8560226106682844512324) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758603405) (lf 7527136356769936703512) (lf 13758603405) (lf 13758603405)) (node (lf 1369129474381414440) (lf 1062934733740933134) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134705007239381) (lf 7305739397988488773654) (lf 134705007239381) (lf 134705007239381)) (lf 3219847)) (node (node (lf 47832447049751) (lf 6715371534432717832222) (lf 47832447049751) (lf 47832447049751)) (node (lf 34088216248346) (lf 14496784432) (lf 34088216248346) (lf 34088216248346)) (node (lf 1826971) (lf 135253084520516) (lf 1826971) (lf 1826971)) (lf 3187075)) (node (node (lf 3468267126078467915790) (lf 7379481350381815316524) (lf 3468267126078467915790) (lf 3468267126078467915790)) (node (lf 8412670172896167502018) (lf 747672308155727880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 828753594659766310) (lf 7047258149) (lf 7047258149)) (lf 878297596123529256))) (node (node (node (lf 11208417415) (lf 1008923977362178134) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 1008923970718318670) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 7305649321597894688782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723298000) (lf 1098992671575900230) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9597722761) (lf 6198817663272125448220) (lf 9597722761) (lf 9597722761)) (node (lf 101717107859607) (lf 85222217875478) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 11006246948) (lf 65426781003799) (lf 65426781003799)) (lf 3195173)) (node (node (lf 118208171532423) (lf 7895990176750040891422) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 1062957274601717828) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 15571026024) (lf 6376054863) (lf 6376054863)) (lf 954846689523949592)) (node (node (lf 95119098552453) (lf 7822338316140471222316) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 7674674271766769500168) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1099005863568146470) (lf 7449944167) (lf 7449944167)) (lf 918841537910636588)))) (node (node (node (node (lf 1597575) (lf 1008913530592428078) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 954858784151945262) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 1153035862943596552) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 17181638704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490135177) (lf 8264852997332330070040) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763625100) (lf 698139315498287116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556937) (lf 1098986071150592020) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 134155989614696) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 1999003) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076770979996205891734) (lf 16375922726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3342661)) (node (node (lf 119309428007061) (lf 8265060166213724373022) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362584112) (lf 130856380489838) (lf 4362584112) (lf 4362584112)) (node (lf 141302345474257) (lf 1098969579549671460) (lf 141302345474257) (lf 141302345474257)) (lf 107212853329948))) (node (node (node (lf 4630814725) (lf 1008913531800387648) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 7896125297933001785398) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 127552744914956) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 1098992670636376120) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 8264916047727113371672) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 140747891376140) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 14496743446) (lf 16309182611) (lf 16309182611)) (lf 140753999085790)) (node (node (lf 7822122132367603810436) (lf 900805692616146972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719529) (lf 882796796832153638) (lf 106115288719529) (lf 106115288719529)) (node (lf 977398781112287384) (lf 127555697705016) (lf 977398781112287384) (lf 977398781112287384)) (lf 3342697)) (node (node (lf 1946370068) (lf 7379517376979811090472) (lf 1946370068) (lf 1946370068)) (node (lf 1728707) (lf 114358336749576) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1098986072224333860) (lf 1925351) (lf 1925351)) (lf 900809546275553310))) (node (node (node (lf 4764803079) (lf 1008918479804039244) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 963875879145553984) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 6789077437138304417806) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1044953873959944260) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 8265006119719660945432) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 698140415546802196) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 1098986071284809750) (lf 134704738771093) (lf 134704738771093)) (lf 3211529)) (node (node (lf 87421443301523) (lf 8264898036627138740254) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 16375832624) (lf 1548443) (lf 1548443)) (node (lf 999920077649821850) (lf 127556637229126) (lf 999920077649821850) (lf 999920077649821850)) (lf 878287699444989976)) (node (node (lf 999903581552459926) (lf 8264925065921484406828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 8560036922513145774088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 140748628820006) (lf 15906709733) (lf 15906709733)) (lf 92369916117032))) (node (node (node (lf 40134926082057) (lf 6715317487938654404632) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 698139315229851656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 6789149494732342476814) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 140751985492038) (lf 1990771) (lf 1990771))) (node (node (lf 9530605704) (lf 7379409283991684235292) (lf 9530605704) (lf 9530605704)) (node (lf 135801968418983) (lf 1044920335768289302) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 114360215797796) (lf 119311441748167) (lf 119311441748167)) (lf 3162407)) (node (node (lf 7896026205551489900690) (lf 819741998834958366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309039) (lf 140750642962500) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 129757942218856) (lf 1843423) (lf 1843423)) (lf 734173611149213724)) (node (node (lf 1026915284316102818) (lf 1008900880974069804) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874311) (lf 7674728314962298044424) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 1108019659892768806) (lf 7986864231) (lf 7986864231)) (lf 1008900885470511148))))) (node (node (node (node (node (lf 155655) (lf 900815593925050414) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 819750794927980590) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1153029265873731592) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 134152767078448) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152083657170950) (lf 7895909108658213191704) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926672416805) (lf 85221278351368) (lf 59926672416805) (lf 59926672416805)) (node (lf 3468348217263261270030) (lf 1062968268845580302) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 16309182643) (lf 1044953874765250640) (lf 16309182643) (lf 16309182643))) (node (node (lf 13959790728) (lf 8264852999531353325596) (lf 13959790728) (lf 13959790728)) (node (lf 7010591510958326464662) (lf 393243) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 16375906340) (lf 135804250415303) (lf 135804250415303)) (lf 3326247)) (node (node (lf 13745439023113) (lf 7822284265248361283614) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 1071965573368102982) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 135255768875116) (lf 1843297) (lf 1843297)) (lf 774708756574732316))) (node (node (node (lf 1597587) (lf 1008913531129298998) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 7379562420672666271798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 140753461166128) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 7379454317788934766616) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 85221546786828) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712333) (lf 1098992668220456980) (lf 1712333) (lf 1712333)) (node (lf 16577781943) (lf 1153051262549065832) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 8264925057125391384604) (lf 5704458261) (lf 5704458261)) (node (lf 3825655833) (lf 882795697320525860) (lf 3825655833) (lf 3825655833)) (node (lf 119311441764505) (lf 13959299120) (lf 119311441764505) (lf 119311441764505)) (lf 3342663)) (node (node (lf 972878684850667656) (lf 8265096195010743402526) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 1071986464089030764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1044925280483147812) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1008895937198424092))) (node (node (node (lf 10000375941) (lf 954873083104755784) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 8265096208204882935862) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053954476615417994) (lf 1098968478427414540) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676909) (lf 140753864425528) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 7822203197156533583896) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664227982) (lf 747682759824424974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704925204) (lf 738672805482364950) (lf 5704925204) (lf 5704925204)) (lf 2105569)) (node (node (lf 1237015) (lf 7896125283639350624284) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 1062940781927301158) (lf 105565532897448) (lf 105565532897448)) (node (lf 51682550038554) (lf 108864805060676) (lf 51682550038554) (lf 51682550038554)) (lf 3342701)) (node (node (lf 990878240020267148) (lf 7822320299542938452008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 135249057988616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062968270321975332) (lf 1925315) (lf 1925315)) (lf 954849988058832926))) (node (node (node (lf 9597689991) (lf 123151745400899) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 963880277192065096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793800333) (lf 108861181181966) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 1153049061109858372) (lf 16040927441) (lf 16040927441))) (node (node (lf 9961593105864873598982) (lf 7822338305145354944536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3758506020) (lf 936833944576983060) (lf 3758506020) (lf 3758506020)) (node (lf 8117540287063797563540) (lf 134154915332118) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195149)) (node (node (lf 118208171548823) (lf 7822194193255813709854) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 1071957876786708536) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 17181491270) (lf 14832803997) (lf 14832803997)) (lf 819744752580083736)) (node (node (lf 1351843) (lf 7527136367765052981292) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 936823494652854280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 1153029267886997542) (lf 15906676933) (lf 15906676933)) (lf 783720897659125804)))) (node (node (node (node (lf 1138821) (lf 918829986596020270) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8265006131814288850990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 8707754990291166740488) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 140750642249776) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 6420178589958019465240) (lf 13490004103) (lf 13490004103)) (node (lf 486413501586505740) (lf 936833943771676680) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 53331750412365) (lf 9932505108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443654356) (lf 140751985573968) (lf 16443654356) (lf 16443654356))) (node (node (lf 10134659219) (lf 7822176177757792567324) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 13288824902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 101166210285606) (lf 118211661586583) (lf 118211661586583)) (lf 3309873)) (node (node (lf 84122774184073) (lf 900806792127774750) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 118761215713360) (lf 1564855) (lf 1564855)) (node (lf 6510329936) (lf 2097396) (lf 6510329936) (lf 6510329936)) (lf 819744752848519196))) (node (node (node (lf 1409359877) (lf 105564055650368) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 7527172402059630149686) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 1153051256106614792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 7674728341350577111096) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 6420241640352802766872) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 936833944040112140) (lf 34637770711055) (lf 34637770711055)) (node (lf 1843409) (lf 8707908119275567382548) (lf 1843409) (lf 1843409)) (lf 7919697976)) (node (node (lf 117108257235091) (lf 8264961085922410414108) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825541145) (lf 1044925283906158628) (lf 3825541145) (lf 3825541145)) (node (lf 123709622493385) (lf 15972810800) (lf 123709622493385) (lf 123709622493385)) (lf 3342675)) (node (node (lf 253979) (lf 774711500119310376) (lf 253979) (lf 253979)) (node (lf 565315) (lf 1108016360619688046) (lf 565315) (lf 565315)) (node (lf 876645) (lf 7305739405685070168100) (lf 876645) (lf 876645)) (lf 878294296917508126))) (node (node (node (lf 13221666949) (lf 1008916280780783688) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 7822320312737077985344) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162573) (lf 8707691942095406694412) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 1098987173883461700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11610988677) (lf 819738700300075032) (lf 11610988677) (lf 11610988677)) (node (lf 35737416605737) (lf 936833944174329870) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 972867689532129302) (lf 119311307530389) (lf 119311307530389)) (lf 3162371)) (node (node (lf 47830836387863) (lf 7896161312436369653788) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532782744) (lf 107762541953072) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810587) (lf 129755526299716) (lf 1810587) (lf 1810587)) (lf 3285391)) (node (node (lf 423355409148067854) (lf 1008898681950814248) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 125908377247941) (lf 8707601867903835865096) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1153049058962374692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 774711505823563816))) (node (node (node (lf 10134610055) (lf 1008922877850550356) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 1008918473160114252) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707800064226900869260) (lf 738668407435853838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919761) (lf 972891882009526342) (lf 17248919761) (lf 17248919761))) (node (node (lf 11745222791) (lf 1008889885857792024) (lf 11745222791) (lf 11745222791)) (node (lf 2287648496959042666518) (lf 10403102742) (lf 2287648496959042666518) (lf 2287648496959042666518)) (node (lf 9003002018649834291348) (lf 1099009161029337110) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391)) (node (node (lf 100615985488019) (lf 7527055295275178770462) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 936856485035114564) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 130855843250256) (lf 6510338135) (lf 6510338135)) (lf 918841536568459288)) (node (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 140746615554056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 134154915463206) (lf 15369543845) (lf 15369543845)) (lf 900827139401121836)))) (node (node (node (node (lf 1138823) (lf 963865988708352046) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 918829986730311726) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906183) (lf 8560226073697495678984) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 127557845188656) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 711652309242986520) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763674276) (lf 1107970729612066824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256791076940) (lf 16375775252) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023543) (lf 140753864622160) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 774704903049543708) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 15838961772) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 127554489745446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195205)) (node (node (lf 119309428007063) (lf 918821190637289502) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581121) (lf 134154378502224) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 972868789983297572) (lf 141302345490641) (lf 141302345490641)) (lf 900827138327379996))) (node (node (node (lf 2483134469) (lf 1008911876090232867) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 8265042165009354391606) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 90169349013516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1071986469458493610) (lf 7674737348549831868472) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 42334217674763) (lf 774702704026288152) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218744414351) (lf 1071941932861472780) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 140753864130580) (lf 14295916691) (lf 14295916691)) (lf 17249001695)) (node (node (lf 117108257235077) (lf 7896071240443822080028) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543145) (lf 1107975678689460260) (lf 4362543145) (lf 4362543145)) (node (lf 1008925627905638600) (lf 108863999754296) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178857)) (node (node (lf 1269899) (lf 783718699374067752) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 101164197019656) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7305793448880598712356) (lf 1990885) (lf 1990885)) (lf 783715955963707422))) (node (node (node (lf 1006706695) (lf 954875284275494988) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 7896125303430559924288) (lf 128104447402149) (lf 128104447402149)) (node (lf 486431095920295948) (lf 1153049057351761932) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 1958119) (lf 8707800059272789360708) (lf 1958119) (lf 1958119))) (node (node (lf 13758734477) (lf 864774696573861912) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 1071941932995690510) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 972878684648570902) (lf 121510599237781) (lf 121510599237781)) (lf 3326211)) (node (node (lf 84023517546408279848181778) (lf 7379454321087469649950) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564861) (lf 127553751547952) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 17181474884) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 105014031999119) (lf 7527055302971760164908) (lf 105014031999119) (lf 105014031999119)) (node (lf 7822338331541218279556) (lf 6789149491433807593480) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 936839987327270950) (lf 7315693637) (lf 7315693637)) (lf 878301994170105896))) (node (node (node (lf 13355901063) (lf 5829873772398985314328) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 8265105231896812109908) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139599) (lf 8560027918612425900046) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753462198480) (lf 1153035867104346182) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14026924173) (lf 6346391615862070296604) (lf 14026924173) (lf 14026924173)) (node (lf 135802102669479) (lf 882790749182656534) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 101166076067876) (lf 65426780905495) (lf 65426780905495)) (lf 3227941)) (node (node (lf 118209782210711) (lf 8264925058224903012382) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 1071964473856475204) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 15839461484) (lf 6376054815) (lf 6376054815)) (lf 1008895936929988632)) (node (node (lf 125905692598437) (lf 7896125292435443646508) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 8560117987306438590472) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1153049059096592422) (lf 7986815079) (lf 7986815079)) (lf 94568939372588)))) (node (node (node (node (lf 1204363) (lf 864791194952532022) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 963865983540903982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 1044953869933412360) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1062977062656868400) (lf 1908841) (lf 1908841))) (node (node (lf 13490266249) (lf 6346436649659320827928) (lf 13490266249) (lf 13490266249)) (node (lf 1433647) (lf 698140415009931276) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1153029266679037972) (lf 14027432137) (lf 14027432137)) (node (lf 16577880279) (lf 140753059381352) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 7379481341585722294300) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 2097307) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061472918) (lf 17181229094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162439)) (node (node (lf 119309428007049) (lf 954849988058923038) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362534960) (lf 1062977065811017832) (lf 4362534960) (lf 4362534960)) (node (lf 141302345441489) (lf 1153012775078117412) (lf 141302345441489) (lf 141302345441489)) (lf 954852741669879836))) (node (node (node (lf 9463472261) (lf 918844286085726280) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061861) (lf 8265060179407863906358) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302214667) (lf 129751768203276) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 1044953873154637880) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9887652997285959254020) (lf 6715398552731947221016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 698139315632504846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 129752439291926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140753999085758)) (node (node (lf 954848893111279762) (lf 7822320292945868685340) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 106115288719513) (lf 891803996086911014) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905540248) (lf 129754720993336) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178861)) (node (node (lf 1946370060) (lf 8264961092519480180776) (lf 1946370060) (lf 1946370060)) (node (lf 1613893) (lf 14496628744) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 972886382169604132) (lf 1990887) (lf 1990887)) (lf 918823944785068062))) (node (node (node (lf 2617368583) (lf 116561319460942) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 1008911876090347584) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 90169483231246) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960233) (lf 1062968272469459012) (lf 16040960233) (lf 16040960233))) (node (node (lf 7527046286980775231620) (lf 900803493592891416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 738675560972320788) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 8707800033984021921814) (lf 134705007206597) (lf 134705007206597)) (lf 3227913)) (node (node (lf 100615582834835) (lf 6420241643651337650206) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 135250333057072) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 129755660517446) (lf 15101305045) (lf 15101305045)) (lf 734173610880778264)) (node (node (lf 999903581552459918) (lf 7379517379178834346028) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 8707610875103090622472) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8560118003799113007142) (lf 16443580645) (lf 16443580645)) (lf 107213658636328))) (node (node (node (lf 9740061028098481635332) (lf 7084252369413516525592) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 698140414741495816) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 1153012773601722382) (lf 52232238784527) (lf 52232238784527)) (node (lf 16577896691) (lf 8707908146763358076998) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358739894408) (lf 7526983236581629083676) (lf 114358739894408) (lf 114358739894408)) (node (lf 135801968418967) (lf 1071941933532561430) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 14496858148) (lf 135804250415315) (lf 135804250415315)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 8264961087021922041886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 936857584546742342) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 16376463464) (lf 15101321375) (lf 15101321375)) (lf 711654507528044572)) (node (node (lf 8412490009117514285188) (lf 7896161321232462676012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 972885280778911752) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 140753864278054) (lf 7449927751) (lf 7449927751)) (lf 1008900880973979692))))))
set_option maxRecDepth 524288 in
private def p25252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa47ad4ef983d20c1477c4f7183d23dc27c3c6171f0d3f9630c82f71e21138603c8ee889a7138426943c7875e0f1a3a8c5d30ea108360f2820c9fc7174c3124fa983ca3f241588fa89ecf01d40f483051ecd3f862f28ee09dbb07a476e4fa383ca3e8a76ec2f51db93f7e2fd8fac815702ac2ae4fdd80e63baa7dcc5d30bea1892044c67f0bd602227b8c6191f711d462fb86248e9b3dc437245139ebe01fa286c5130a19133e267855c8ddb0ee403b851507e10fbe2b284e8841f0ee403683ee81cf0a9c30381e50762120c7ed874d0ea21d4c38987230e021bb41f3820f02aa039a7edc4831fb318c432747418eae1d027ebc7530e993f5614485d708a23f027e9c6fd05a13f4602080a29f9f193c38387130ea11bc62f086f09f9b1b1c7d7c57d0b4d1d3e144845101811bc626d8fae8dc31bc43a786e09f970e247b54fad83ca08d47d64fc98bfe120c1f14fc78772183420d83ee89df07a476e44eb89d6152c27743db876e0f6a375c3e301cb039437587228e13159c0e346fd8e121bf27e2c6c907553eee2138fba8ddf1d543774fbd876e012c7de4fc385f20d327e0c6310c7d3efe08581588e4b17042e180288a0b0ec41768f9b1f6a14143924fbd88d20f6222ec46708ba1572286c50d0ab9137e1dc860b082e137a181c5810d850bf617e830306d508960f482249f771784317408989c61a42043c01f01bd0006043800101113ee617b82249e4306447904faf876e3eba0a1c1c102853ede0f2860505da08327d7c04f1f5d3ed60f2860704193cc63078f309f6719947d8c3950b0a1b027d7c42307b53eb6153820a9f570a7c0794fa98e4a14141054f43808e3d0a7d3c3951f4b16140ee473d801a00742f584d907b51cc637287130e7a1892282c7310e09140628285010ab93e8e154820a8a3f1714345451d8a3a154428f4fa180f23bea7cfc527096a146a7cec5eb09b23d4a7cdc60309ee0f92371c7310dc50c3e0ca806901450c36186835f061d3e662ef862e8dd71d4c3754f97802200340bc4f95801a05ea1f5c3b907d53e4e3a786f09f2301cc1f74f8f8abe3e362bd85a29dbb01e476e4f8b82ce160c28d4f89826a159c2744f878a0e0faa7c2c54919270e3c36041819a76062c649417d830200640be4f8383ce01240fd4f818ae616327bfc32f062e0ca44664189992634ec0c48cbc8d2b157c29785a28d1f1a542db868e856b09c415a4f7d8bde080a269c4d30ab93dee33f868c9ef319fc2f5868c9eef16ac7bb4227871a0e441134f778afa168a7bac38b060d043e087817a9ee71b1c2d44f718e261cf20f9c1e3006e0a2c0f94f6f821e05027b6c6330c953dae36483a89d9b06cc766855c9ecb04c47b24f6983d23d9e30c82268b570edc2af856107b916a62d585490b513d962b38eb0839706c40e5427583d609d40144f5580ba3d527b1c34302753d8630383e387620f8a7afc7330db53d7604186f58dea1d5c36e470d8ea61c32265c4cb0ab93d6e312820b1eb31ccc39b47098eaa1c227abcf4d0e513d561d883e301061c7e38f87550db53d4e1db8425008a0f6a7a8c5cf0d0615727a7c37907310f161d783c49e9b1d5438f4f4b9e963d3468b822b1a013d36121823719e53d2e67a8d2b046234327a4c54f0ab611b27a3c1e303e53d161d785d308060f12061c0c30dd21bda7a1c10f02793d062c283950d853aee1c68eba9e7f15941e5846c9e7b160435486c09e7706bc1bf814d03a13ce60d7838101c6074a0eec1b303b93cde2be86cb028b0e24361413f827e00440a243ad83ce010c2f6825f04010eae1d6835707551b5602783d68da7002c36a86d287e701dc1dc85150c2e0fca79ac3930d893cce2f083d49e6307a417a825b04493cbe2ea81f28df70ee437d4f2d871e1afa26fc50707e1134626884df0ab93cae33f82f90d553ca616f836a9e4f15942384f25809e0502791c01f02f53c86087817e87db0ee41f64f1f876e079c02880289e3b12d42ae4f1b8bce11941ee4f1984e60a523a4c7550e913c5e56b855c9e2b17bc02883d88e371cc438d4f138eae1bd2788c67f0d550fb6284841307d93c3e20a8f0d8c1a3c2237dc50908260fc2088c11106d51b6636c86fa816306dc0584f0b87720fb2784c3b907dd3c1e3098f058c360b0277dc3b91df53c0e2b9857913f93c0600f81829dff089c30a8efd8c321b1277dc61b07dd3be630c82249def07a41134ef586e20722779c139026200a2778c12f026e00a2777c273058907262b381c89ddb15942734eeb87720fca774c3b90c360fca76dc1b11db53b9e0f4861b044d3b961b783a89dc71c64374c7530dd11d0e3a987429dc319fc3454edf8ac211b238bc7570e2d3b7630d82248013002400085d70c7e0f143a187530e313b6e2b4836f03953b6638d87310df103762b480dc9daf1c5c3ab87389dab09cc1604ed383d607b41b54ed184e60a6a767c3771d7d3b3608b81dc9d970eec1de855c9d930b641744ec78962131a27dc4b109f53b161928d3a837b06b40de4ec3865a0e62760c141038d28161bc837714093afe16c82f29d7b0d040d34ebb836605940ee4eb98de61cce3aa86fc8da31b4439985b09d6f043c01441df8366077a75ac4b509d103760d880dd06e2072a0e4c1b1026a0722759c5c50b7a06cc0ee816702ca1aaa758c1b103913abe31b83690ab9) (q (ReplayFast.packedGroup 6 0x17c0738cc719ee01ac1fa8d010bf21ab467f83e31a12342c21287231e9a186435a8cf91fae1cdc68285d30c4a1944114829f0445138e27183dc815302a413e4ccd870e0ea202fcc5f19e6039c02f8cc7885a33fa02fc0e707ea299c67e8cf500be08dc6804cb9988626f263dc5d7014a00e414480c11dc60f12533ca6701cd31de2258f4494cf33fc20c8cfa8e330d6c0e546e78e321b9c24a498f8c263baa02fc05f1ff51d267ac90128e2b0e542d6c58503bd11ae2b0846a81cf317c2d6806b18ee1d24073410d8592368a073ccfd021a31dc07385ad131e01ac7d6871519f526f601c900c931f33440358fad199a17e4030847d07c61c8c3738fdb199d16b662f85ad18ee04340738cb90e2b33f423e871511bd16b62d68a6519f51c565338151029e28c438a898e8b5b16b462f48a789b60f6a2d6ccfd021a039c59489bd18ee31ec7a585ad0e2a229a63dcb2901ce33f480e8229200d26f6666847d198d229e45389c9029e255a2d6c8a7139205444de4477854e082a073c0e719fa33fc63d8a650b5a11da63dd0110b5b3e7463d40e798ee039c2d6806b0e930974051803f020516b6073806b19fa3eb480040e798ee36dc2d68b2919fe043467e853f0b0e36e43a48cf3020633f463a8cf51f763ef43048d0301ce3412662c04518e717841ec474988fa31cc66280450bc23eec30383d90c121124669849705621ca43a486509b732ca467d4db796523b3c2d64db18aa6169a6cac60b0c5d31de62f8cff033e2ca463b8d95013633ec6d8860f1f32341a6d8ccfd08fa33dc679900f200d36560cf8cfd19f611f404d8cf7138a36546804daf86de3ac26ccc38703b136561268cf4998f331402f8ccd19a2331c11b900498ef33f463b8cff1f3a341a665c2dd023532666cc8db11b2608dc6d04c77965231d667d83f719f131ce66683f7199531c6273855708d931be2c281da98871b9c38c4c33821600d405286d2965301b47854a6580da3ea238ac38d03b116b667e900900da400223fcb2b0ab90c3e1e285ad07c50436086901f00d20c3c008817f02f60e3423f803f008a33f462f847d14c9043608680691f5233ea23fc069021a3ea41878045002233f46dc819502f605fc1c68fed03bd11de63a83f718e50436187803f008a00ac008806919fa406c6dd9019203e05fc810810d1df20bd423b8c7718ea30cc6398c710bf2403438b8c6f0e7209347f1447788fa37046e186ad1b5d0436020803f008a00ac67e8c5f08fa11dc23f8dc11652310c6db8c991b2a02941d7900d03ca017c38a800b021a151a810d01f00d20c3c008817f02f60e3467e8045007e36ec532ccfd03be15242a9846d14ca33e42268c36a03f024c187501d88fa33ea6ddc0691b75406e04a830ea03301a47854ed79dae3f8a7accf591fc536ee7858dbb1b82100c6db4fdf8bf211f47ef50179fc6174c01d87390e2e0f1a804d00919f940561ad8eb0a027017c15385fb0415404663b840318e5402e2fc8fdf87c63d5c24c430f80d233f47858fdf19fe0c3c767c25d045233f462f8cfb19ea040c679806108fa0a9c303900b04160fdc3808cf91fae3ef46818ecf1a0a1994685500f846633d2805c22904ba401a7efc0691e16402c67f81951fbd40362268f449fbf317c67d847d1fbd402e03490099e1640026ddc3fd07ee36ea803cc5f19f633cc67a8061200b181c15387078e0e3d82801c5e707b13f7e62f8d0119f601842fc8fdea00334041fe8cfa9fff03140144ffb9ffe181c15387069fd315fc0ef4da78d960eaa63cc563038d1c9e23e847b18f11c1e3938707041536667f48da7046636627f4c23b049a36426dfc615044536e66df83f71b713f7e1f187230dce3f6e24c85870a7d3eb630d83f09f5318341f84f9b80ce3c22073c05f01cd3b060d88ec09eb717ec7ad4f2f8ba23fa277fc5ff1f513b3e2ff8fda8eaf07a477f4755876e3fea3a9c0571fbd1cd602d8fac8a0b0194282472f87623e6a396c1e31e5d074e0d781d2837f06b40df41bb835a06ea1e4c3af07911c4e18a8ece83ab06bc0ea41d1835e07420e7c1af039d0f961d883e48417079410543e787620f9a36bc7130dad1c4638987108dcb1c4c37246e78ea61cb2367c7570dcd002e3aa800a8b631cd42d844b38e5e12ca005c6cf00151b5e36b800a9fff181c032847d07c51c260d887089ffb184c1f54fc980c23f227c7c5231f1d3ed60328fb49f230ee47c8422783d2089a7bec1e71ef907ce2ec81f29ec301947b04f398af23ce236ac3b70da90fb603b83ec9e370edc78d4f33876e3cca37dc0770df5046e0da811a84fb07ac13e422383d2088a110c1e90441111e1dd8446838b06c40e241c78362071a0e6c1b10399080e0f382028403079c10041fd83ce07f20ffc1e703fd087e0f4821e87af0edc1eb43dd876e0f721f8c3b907e10b860f682e0897f0ef425f41fb83ce07ea0edc1b303b507660d981d887b30edc1ec43d5876e0f5277cc0751df11bb630b86ec9e6301d47984f3d871e3cf2773c0791dcd3c561db8f1498db01840328c6c9ff711841ec4ff986ca0d841844ff7896a145a7fac15d00510a762b3814085330a641ad829c9fe710447844ff180da3baa7adc2371eb53fbe3098f089f7b179c7de4fed8afe14fa7f5c06b04b23dc2383c7130e0d3fa612686249fcf110c2384f5b83ca) (ReplayFast.packedGroup 6 0x2e141db8b7507f2090c39687ef0fa21be404f86e31526441e02e808299a3153c2ad83b708e60ee404282870bb21fd48838aab155a00f48888ab30bf20fe41218cd0a223153c2ad83b708e60a1c3fa91071556112c3338aaea20f0edc228844f220e2dba887c05d204d441e1db866916f902162dc83b9076e021414487f508a2113c5b78b2716da07fc12a825715162dcc2009106810b06d40d88aab155a2a8c2eb81ff0452094c12a8257155229e45598033080e01742fc86250e721cec38b86e3078e02142608185031604f454e510986ba0da414d8ab50c3e2a9c55b86752212443655b8ab50ba20d741b4829b154e06d41b181b7154a0b0415487e9050e2a8c0f38f1f00522aac1dc8aad00ca0fe47ad47e9836a06dc3f487e5005144262e881b5036e07a401483b7155617b4884910b850e2a8a2f6c1e9036a06dc2f68229049e29e402180290b7207fa2f6c1b7036a3c7c55585f503d207f401483b90b722ab40ff83f904aa189453c873b00660174371808283fb06dc0da8f1f1556010c0268a79153a101c312873b15721b8c2f6800103162aa412981fca2130ee455683f9220f12b43f75105829e073a881c211068209b2880c62d04d6079c01481f90b9d43fe32c8f08a1fb190432285cea1f70ef41dc8518a1f302f40df50f78bce179427250f583d607a415f50f38ace02bc2ae50f182e205d401450ef8a3a148425a8540a1db12d429284e6a1d709dc16246998d321ac2874c38d0b0605dc0ee50e78b7e16cc34850e5887210c43068eeaa1c70e340b281d8a1c3160c0b381daa197160c0b381dc9ce30e340b981d89cab149c8654c179caa305c1fd8e70a1bf084416150dd8b6616f43258674a1b7023408250d98136041a86bc5ed04050b1e2478a4c85870b1c1b082c2a1ab04d4384428d859209c414650d38962151a868c6c7219f196c86350cd8052172422350b78d5242da865c13509cd43261088ff90581431e1c986c2a18b03540e350c381ee0b12761cec32183428c1aa50bf9c0e410c6d050bd867e3f1285dc619044142e609684bb8976046a85bc16d061542d62be85a4a16716040a24faf8d963eba858c0e3210542be03a821ea15b17a40fe50ab86de3f2a854c4a30ac23f32825c55f2095151622a85450b11429e10882c0a14b0b6418d82e69db7035476d50a386a60a0417350a18ac6425284fc55f2129427610d8f74a1371a8435390998c8e190c2e750978126041a84ac4af1f99424e1948f4ea1230dc406981c5025a04cc045809b04ea41c2846c0cf2119423e1398393058942360638028a117154c238443b8876130c1df846ca113179c1ed50878aae11c2842c0d7020d114e21e8452a1070dfc2bb815503a942062f583d8a0ff1854110507d8cb60e4c1608071058941ce1b89072a0f712bc0835079896e046a83bc53120eb12bc7b950738ac640fa838c0d3038a0a6c14a813320d941be2bc80e303a941b62f48200a0d71b24834c36d0751419e25a8518a0cb034c0e25063895e16a2830c0710051417e03380f2a0bb0db47e550478206041c14a806704be411a82dc57f1d75416630b83eaa0ab0db482a5057824606f282ac3890d960ea2829c38507511336266855c9b5f158c6d7505185b20d52825c57b2095413e05e8129037541361a183aaa097148c2d250498c1e0882823c0430145411630b820ea08717b40fe50418c7a02f422a503f81a6072a81ec04f200540ee02681faa073084415f50378bc607f281ac1fd03f616cc0068222a067158c0e5503180ee3c2a0c7c5db1b6d043e0c7810ea05f178c816c04303fd299620d8a64a057015c03f4eb780de3ada814c6070415409e7ae8db689bb01c426e50258b060772811c5fb0baa18927fdc0731fdd135e0248106887f016c0f280330da610fc24442af80e2135a156c5fb00ae1b6c3998475041a0b6415682af06a9119e025846707b117be2f78ffaa043160c0ef501f8d020b820a1c047028540762f780510401406e03a82f50449406602583d6914f103445350118baa36da807c5ef00a20f72806c5f9080200c4805c5d51fd540262fc86248e4717542fa87231b6d401e0168057010540161298edca00314242068fac9ff701441ed4fed805a17d47f5c73101053f6e28184fd0ab91d5620587549f93136c36a475580961d527e3c45507893e8e3008fa29f3b01dc7864f598bb60f1220ac60d08293be62ff802d08f63d52771c4410c6d3b5e306840f1f313b3e0418f5f0415370e30785e30c5d105620a8f909b83183420b862e9b7f186c1114dbb8bfe0174016847b07c61c7e38f80809b730ff431249c3889a270a6dbc037050a3d1a6d1c5490a3534262d98f089a0b08dc15389b29a03098c0218cce99ff178c0ff4cd39fde3c3433a4cd18e461cb2667c5e30401331e1b0829a98bf17bc0ff4a67808607ea3a4c5d50e473c4c39c86248e4301b47e347078bf61d2223ac5fb047a082a237c46f0a9a11d2328c60700ca0aa423d870689bb0aec30a8ef689af0aec6df44cf9dae26f2187c4d7099d00ee01d8c5e81cf00e422684950e561ca438b8f4d061d03960308fc90556039202fc2790b9d00ee02f80e719fa299c3288cc708fa01841fa8feb1a12180c1f187210e2e340467f8d07084a067c67c85d32016161c29d84c109ba0f1c01d8c8a8ca3299c0308cfd08fa))) (q (ReplayFast.packedGroup 6 0x2dcc0c78b3c83fb08ac11480410362245404983ed116a048c57040b981722c620c7c60f044502e62a7855b036e06d478f8473010a0134021802b06ba0da414d8631031e0f245558a79153a175c05c8aa5044617cc3078ab3049e07f205cc23501710f260db81b305120f2422889d707da03cc55343ed8aaa0d8c77e822287930a2454583c9167a088c30d860f16da2dcc02e84010ba2093c7f643c9855208d44d5418f809a010c0db81b51e3e00ac114818f05120f245458ae307da2cf4154860100b60b4437e820a87db08a40db81b51e3e094c12b8b6116e6062c2fa83ed1e5e1d3400043ed86c60d9c1fa840108122db45b78b711dce3eb430d86fb0a0e0c2a1e4c289036211442eb8fd513ae24543a282a90e360f141e4812915c229f412b840715d5063e1148631009a010c0db81b51e3e00ac5558a79153a175c05c8aa504ae2acc2fa81fc817306dc0d982a90c02016c10587010e0a3f5c371864f156203cc54d8483205612045568187155e0fb454f408586ba0da414d855b036a0d8c2a781b7031e02e40f381ef1e3e2d94883802908e60ee43c4878d0512021455b8aab155a2a9488682c105522acc131862d14f20fec404478d8772153c2ad847306d206c41b18ab5174e2dd45c287f705822d1c1548811017a1e323fbc5ff007208a412a825715262e7c1fd805d0f6b020c3a68fe28f132c5c1ae83690536153c2ad81b7036a02e478f847303ce00a488381ef031e0d8c04282c10f6902e60c7835d06d20a6c0da8363036e1fdc6688b590fe6442c16282c103d200a41db80b90ff21e248848ab30ce22af23c4c3b708a22c3205ccb5903621e241db8ab516622dd405c844d22222e4c5cf80f9221e0904549510b96b206d40db87e922161ed45d38b31055200dc5a381e9005217048888223173e08a488747b58fd206dc0d980f3036a06dc55381e900520edc3da510b8fd206dc0d98ab71f570aac0798a9a96b32d648858ab499a31fdc0c7835d06d20a6c2ad81b506c6153c0db8473076e00a40f482c1150e2a9c3f48b591f562ad25acc28505122cc2553caa705560a9c5a44aa78ab615542a78559158e0aa478b4a87836e06cc07947f7831e0d741b4829b0ab606d41b1854f036e06cc5ac8aa716b62c8c543828b08e60edc01481e905822cec3f482b101e62b220c7c35d06d20a6c2ad81b50a9e06dc0d9818f16b22a9c8838b2305162a1c2388473076e00a40f485c30f622cec88a822919a207cc5a886f30c0e0194399820b053e03cc3fb80e3159144560f48b3b0f9e08c43338b56950f2c8c14581b5036e1fcc227845116a62d3c1db802903d216ec59d83d90842107c543826b045e1f3a883caa716b20d741b4829b0ab606d42a781b703ce3c7c5b2802908e62d3c11483b908a2175c01c8b51222a21041e2809f0e3a2a1c3729106a22b0fe41fd8b5704c62a1a87acb3d054e2b2a7d5caa515362a8c15382870fd12d960da81b721e911de1148aa5045608dc5518cff1565063e0c7835d06d20a6c5b2855b036a153c0db8477050e0a2455181e71e3e00a42398aab077216e455681ff04523eac3fc8aaf07ee2104889c09f220318b42194fab85120ee455681b7036a0a1c5518f1f1556153c2ad8473154a0da41b18fab057e2a6c153863d10213eae032860701f229e401983fb1d9f06dc0d980f3053e3b3a5d4cf5f010511de0c7835d06d20a6c5b2855b036a153c0db847708e63eac3f987f9175203e41148a8521eb07fc0f385b900512ea61ae836905362d940c784770a9e156c2398fab0fe61fe40da81b70fde43d40f38ba9005143d60da81b7220200a487a87d0a2031f3c87ac66704d51fd61bd839a8fe706d40db87f30fea00a23fcc7f9089e112c55547f9955e11445b747ef836a06dc07c8f0f220200a43fc87f521ea1fba880c7f70fe61fb487ac48d16213eae1b481b506c606dc0d982bf0fd21ed401487f70f623eac3f947b583661fe43fa87b51f57038c565845115353c3e0da81b71e1e00a404f87d09e1f027c3e7447786ba0da414d8b65036a06dc1db8f1f005211dc56d87cf013e1f3c2e485c30b9a06d40db910095b72b542138a8595b608ac1208a8495b72c8411a8a8295ab2b54121823716412b56597822b168911de1ae8369053606dc0da83b7005216ec5b2855b0a9e0f642388ad508ee090c115866716892b560db81b51e3e2c0a23bc1b7036a0edc01487cf03661ec43fb8f1f06c6199c13580f921ea1fa433480e315b5063e1ae836905362d942ad81b50a9e06dc55a8b4715aa00a40f385bb0b862cc4142822b0f9e063c5ba8cd1170a3c3c1ec847108ee1bfc789901122253c3e2e485c30b9a06d40db809f220133467848411081e09aa0c7c35d06d20a6c5a381e7166208ac55a82850f9e170c2ad854f077e063c23986f30fe61ccc2268b9308ee2e147848f0f1757027c1354477836e06cc303806508ed2b561ae836905362d945a38ab5036e06cc1db83b916ea2e1401c860700ca2ea459882850bb608ac7a38ad50de52ea62dc820295ab1ccc23bc47704163eac56a4b658ab606d42a781b703d200a41db85b908e6334455a9115166207fc129825716ca2e7c3568bab0d6a2ea288ac3b716ea00e414287f5089a2e4c88891138cce2e7a887c3b716ea176c142803907722e143e8825d15260fec88751118772) (q (ReplayFast.packedGroup 6 0x2c3c1fc8b14823f06c448a8093024622d205cc02b0ab6153c53c8045008611cc5558b59154602e455986091572199c3fc8ab1085a3e6404c8265116a0ccc55440b98bae090c39686f91e261c6c39c8c77155e2ac42158fef155a0fe4804400b95420024042802b06ba0da414d825705a60f2402e800b01722b4c543829f05762d1411a860704163b3c37f83fb1e262dcc0f98051165d02e602e85d1049e10042fc8fea801701741d882890056029420780b916e601440278b2f15d6078c12081f30de61bdc37c800b0dd21b8c05f811f00fd02e61fd80b8881f174412784010bf21cc480343c980560f241448b83049e103c36e86ff0e160b4414f841f009e2b945438acd202640ac59f81870316185477b8af905ea2d8a20fc55b0a9e11cc5b68451080e12b44f5440f8ba2156c0da85550a9e15640db87171e2607cc23f8f1f16da114420383c48793184c2568f0885a701ec08342578012021401582570bb2090416983c9081e017481383ff172d103e03d802b081e0fd40808ffb0cca2e32207c2410bb236dc37c86e30dee1ba41449027200e0014060844f0ff22b3c5bf840f1ff50f26333800885a709042ec8db70dee1ba4144802b05a6030400290270cce0fd403d81011ff619945cc83ff17190b4e12085d90056113c16983c907ea107c207902700ba2dfa1e4c44f08923ccc26c8667171d095e004828906ba0da414d855b036a153c0db83c904ae3c7c130847305a60d741b18665074e279c1968b6a8793002412b835d06d20a6c81b42d38cce1fe212bc665167107f60db81b3057603ca05cc45118f500261ae83690536002411482570482093c0fe80b9166640dc5d041fd954640dc55940b98a9e156c04285550ab23abc1b4836301720b04004822904ae0904127824b03fa11cc162802b002600541ae829b07922c5416984510ff210545b642d38aaa15641698b2716c22db42f190051ee23ba46e0851a85a70a240d989631faa0b4c3a343c987922dcc2eb8fd508a20fec3a2871b07890f262ff83b1051218c430783c9164a2d842f185d71faa11442e7873f0fe219f436843c99e623dc481b855507be15642908b2715e22cdc22884f713ed07f6009801506ce1564028804f15462cbc5928adf0c1e17847b881fd0b9e1a247cc8ed707ea107c5958dbb19f9095e004822906d20d8c05c82c10a9e15542ad85591d5e0214009801506ba0a6c1b38b1904ae29e414483c9077e10a4121823f15222a2430785e11e623dc42e78a7f152e1a247cc8ed7083e108c5468519151e13dc23d89fa8793095c53c828906ba0da414d836301720b1458c855b0a9e06cc2398a8b1faa11443a3896305a71c44070829f05a627cc1bd857903a5095e1ae8369053602141b180b9058a2c642ad854f008a010c2398b59012e03e43fc89f30cea3c34588847b161d00261b480b9053e02141ae829b001200ac1e484df14f201140218aab16b22a8c2eb82568be73c4c38544df85120b4438587411e263f540f98429885201440228a8288532a2c0218b268793156c2a78ab7152a0a24022847307922dda004c36906c602e416082c5053e0214015800916b2137c2ec82579e8e094e37b870d05a100261b4836301720b04162808506ba0a6c2ad81b50a9e06dc78f8473009a06dc0da8f1f053e00ac0d9800904a6095c214828905a21c2c38787410dc63f5403f8ae3030a061c0c58af716c217b617a8f9688532aac1fd874c84af06dc0da8f1f01061b7436f87170e1a0b441448aab0bae0f145588ab90ff217b455982570c1e10a47cc4253956e2ddc1448451135a084412989e106362d9a004c1b7036a3c7c00285f30dfa000436e86df0e2e1b3c3868009156e1d3c5bb400980b2017400482d105122aac55685d70c360f1455886fb0ff11bf602c805d036e06d478f81b3030a1bf4004817b02f21e2417a8ae503162d8a3c4c059001240143c4850903162ba2004c631153e002457b47898c622aa45b080098512114400446fd80b201745768b8715fe062c8028b668be701741fa874d0dfa17cc5c3474d87ea17cc55646fd85120b4438587411faa2db42f9c61b1f21137e015855b0aaa153c2ac8b5915462ccc26f82d10e161c3c3a086e31faa2c9c0278adf03fa000403f83f500ba17ca0fec1b5036606140c58187164a2bc417a8178817302e40fe8b028bfb15cc0e945f39f2211fa26fc5f30c36183c5958b2f00ba17442008fea87db1d3404141fd83fa02e41f68229150a090412182230c1e2a421f6c3ed01722c645ac81f30dee1c3430081b7036603cc56143ed83fa021405c8b1916b2153c2aa855b0ab23abc0158aa314f217641208f470de61ccc1f684df154a016c7d144df8c622a8c2ec802b04823d1c78987390de61bbc0f18013002a1bf4559860f04b61e2455583af09be1b4433e862b0b9d137e2fe85ff15762ab426f8ab08f132aa4551804f05ca2a7237ec5f50c4a0fd4203840115562ab4558804f20023eb47738a9d153e13c4175863f80b2061c7df43ed86ba0da414d81b703663eac4d541fd9542153c2ad8085008a11cc1ae8369053602e458c863116b207f41f685d903e61bdc3a1870d1faa18fc3fc860101f22b2a300c2ab05a10fb60228b270793114404a89ac83fb011411481fd164e11444eb82a907da2c820fec229008a090c11581fd08a2) (ReplayFast.packedGroup 6 0x179c0228495013e0f64224800b159a01141e48ff28e4f2b4c1538b4484172c841538ac4823f2c24303836306d20afc052835d0e560a5405f81b1023e170c3f2878b050a02f4595880d1fe63d2208fcb111612181c1b18369057e02941ae872b052a02fc0da81b70dd6047c36783f50052082c56a8727050a2c9c2018b2e8e4f02544d5420b8ab615542a7855904163c3439346eb836a06dc1db80450051047e584860706c60da415f80a506ba1cac14a80bf0ab606d42aa854f0ab206dc23686cf00521bac56a811f08361c9e3938b3e823f2b542ad85550a9e1564786811f0e4f08ac23f46eb812e02544d9460786c60da415f80a50e562c4405f8b09155a2a9454d8aa304560a9c1dc81b5036e082c1e480291e12027c3e9420b8ab6153c022846d012e02544db89b3091a26d2052c72b162202fc5848369036a0d8c0db820b0fa20afc0528aa515362a8c115847d054e26dc4098601812a00a2052c36306d21f4415f855b04160d743958295162202fc58480090a9e1804393846d0fb611343f380a5050a025c4f540a5964231b4562860708fa029415386ea8fcf06d40db80290fe61f9c428472786c60da415f8601036a06dc02280290e4e2a9c32f8ad50fde027c3f687e710851fc623e8ac28fdf1f3c3ee87e7850a11f45624727900e027c56d87d28c0306d40db83f70fb6011401486010cbe2a9c3f28813050a1c9a3edcb2715962cf4142847d054e27623e8c20b06ba0da43958295162202fc58480090ab6153c55084770e8e1f44236873707fa0fdc5b9473795aa1cdc04b809513862c3239bcad5036a06dc39b80288fa32b540da81b7008a00a430087378e6e2c0c1428f0e8e6f1fb4328c285160518061fa83fd21122e6c26c8ba288ef0da41b1860084170d741b4872b052a2c4458480090aaa0d8c2a783b7002a1f445558aa5154611dc1fb80650c0e00f43288ab70cbe19845598fe30e721cdc38b8f130e663d347a2872d04163d84165848f0752169c41e47d18fa20d741b4872b052a00242ad854f076e11b400a8b11017e2c241b18a870582197c56a87ef0fb61f8e1428b268fb711341fb8841013e1f6a3e8c3690e5600242ad854f076e11b45888b0906c60afc3e887e3154e197c56a87e7168a2cf42fc83fd099d1f9e30382a715960fdc5698237099d1f8e4088815089a11f456547d1954a2a6c23e82a710291cae58881b7036a3c7c2ad854f08da079c05f804300521b3c5848aa1036e06d40f3804300523c7c586844d07ee210404f87db160a08dc58a842d16251b3e1dc8b0e892b06d40db87cf0fa200a2073c661173103063f18aac800b0fdc01c849501ce1cac00286cf01811f8e23d8ab68f1b11ec24a40bf817e041a3a7c0831ebe3e8a3a3c65f0011144e02d85131f45047e5a08b3d1642113414289ea817f02fc08f8b148e1f182c362460185822a1a2f9c02d00662aaa1f6ceb91f4502fe00480bf0cc60fb205cc3f51fde17cc2038401017117ce54683f915150fb600480bf0c660fb41fa8b0906d206d41ae81b708be179c78f82950be629e45418a8f050a00dc121901107fa1bdc54686e91ff629ec00584490c9517ce1f680bf07ea10242008b7f1ff6040222fc45f080e10245b7445f951e100c54540bf820e0fb41fa8b0900120da41ae874f052a1c3c2038401017e2ac455585e708be0f5426c8ab8817f1e2458c874d049e180405f8b2d0be62b42300cb270be62b2a05fc74d049e107422f804f017e2b7c55f85f3850a40442f98600817f0da41b1874d058a00b4127861f036202fc1428ac5014a015c15587310f1a048c3a347318e6224223c6c0bd0242202c40786d2817f00b4127878d0d9e3c4c37e8ac5014a015c15580bf0fc61f9c09086d28f1b00b436e870b010a18041688ac120022a9a3c4cb6d1702179c22f83d509b22e22387c70f00111d3e1f680090e1e06dc0da8f1f0012101c3378b7c8e9b0da41b181b7036603cc7828f908e8f1b7403f410b95ae2bb457f87530216061c5a4815905d63bda3a2cb9d1f722dc239fc05700b22b4437d8ac081732dc405c8b6c8e633bec135472389be2bda38fcb6d0e5e2c9a372c6e500010fb61f681068e23171432543ed8e221c7c004866f0cc62c24127855b0aaa153c2ac83ed0e621cfc23f8723170d1cfe127872f16711cc65518aad0e5f017480643ed8012198c584824f036a06dc78f872f15562adc55680331f7201741f6472f836e06d478f824f0e622ddc5c385f90e5d1cc60db81b51e3e093c2fa8b0d0e5f00b47f1873b0dc61c96041805d161d1c7e5848711049e187c58980090cc62c2420981b306d206c41b181b7094e3c241e4861b058203cc553891f1366284413581f521f22752388c009020e1c3e3378a9881cb120c07246fd8486404236fc5071fc91b461188b228cfb179c20f45d18e3e1cba26fc1b5036614240bd4429845209241008b22883b179c20e841f88be0f62207c55506c619ac32f86c2879306d40db872484af16f4325411f8cda00265848009162d02e62098fee810b01640c3807e80130024589400b814a0302004c35d06d20a6c042800900162a0405c8045161a153c2ad804508e60104021828908a2047c56f825715ce025404b89ad13d608ac1fb8ae115ca185487f822284af11442a7855b08e610ac7f789eb15ca0fe43338aea83c7)))) (q (q (ReplayFast.packedGroup 6 0x15640db847f07ca2db21e4c1b1036e2ddc1f28b3285a706c40db8acb07ca2b12129c0bf0112001458b81b1036e2d445ad85f904a6181c015841084a72d440f4807105a6094c7aa42d3836a06dc015803300520edc5a740bf8112001458b81b1036e0b4c02d85fb017e2d445ad8eff15920f241298f55082300cc0188b4f16460f96234829301bd094e07b82528793016c006802b1d9d02fe1698089163217ec02d8005162e06c40db82a91f463d6c05f87010e0a16bc2e9827f1fae1b8c32780830056037c23184690d9e2dba169c089000a2c5c59f872f1642054e2f482930092080a044c005162e0024006805508220f2403882d30cfa02245528b3f169200b477c808316821b8c39d8429083a2d0a044c00500120f2403882d3162e104433e86e900de054c2f9802d005e2ab42828a9d01122ae20a9c5fb001201540068005162e020c36d86e30e661cec23a815305522d447aa825316aa10747f18b4e82a7002402a80050bf6020c36d8733041a3d3436e806f01c2003403d8b17170e2bfc5ce83b11eaa0f942ba8153020e122c20e843f16ed1ba6004805516ae2acc5a28ba1005a1d3a282cab3153e2a9455d84010a090b4e58b866305a51b462e983c48cfb002400686d1080219f41ff8b908da30fd45c18409080e1e245bf467d88020fec5cd841d16e5181e3748b5115922d5c5ad85f509063d5227bc663162d102e205867c899f2d5c2038b4e88ef0ac45644429968a2d247dc8b3c8823002403983c980f603f21aecb41054e2b3a002cb1706ba00121d6c66316a500160028a8086bb103c11483ad049e090459785e906ba00240068200875b103c1148b5704922c8c2f4835d00120034214435d80920d7207fc0f301fd0d9e354831086bb17a414981fe800b0d9c582806b000a08a4584800906ba11da1b3c005161608cc5844005800a067c58940a581ea0022002c005014a01ac0348af315ea08ac57883ad160102960028229036a06cc004803f01460f241ae836715de05ec0bc82f901490d9e11486d120362bc457a824315f90d761498606814b15542ac841b085a145a002c005007e08a405240058f6a10440a3822906ba0d8c1b3800500ce01ac03686d10bba133c27b842d1b2a0c4433583a9069913de0a385550ab214645a1822b0075133e32f85dd00da01ac03384cf011e3652002c7b50822051c11485550ab2028c00280f509ee1b4420d842d0a322d0c01d822b16a913de1e4814704520da40da855506c615640db81e91ee2088c01482c50772148401d8b090486197c58a44cf8aaa051c2ac852106c60da415f8b5315922d4459d8b5b16be133c15884f7143d1b4656a8b570da22cea3dac411045217a40ff82930012023c1b4835d208d104607d800900d619b4208478d9d723d1a3a4c1b5036e07a403c80288e8f176c01e8f5d1e8d1cde29a852b07d51cae11784090bf6402a393c3c91e111c6e0398a868dfb003407946eb98860f120f1c07101e5047e22f87b516dd029605281e3023d094e5a9847b16a1047e0048067020e0da41b1800900e20b040338a8100e619b412986eb095a26cc08f8b088dd700240068b15080e10045b6841d17011ba65ab840116a1029605281028ca3101c5b84601938a26cc0718956899f120423e8b86884301e46df441f87fa3f7a208cb09162a08dc582425384a62cec1278b4484a708d411e8b5683c7198458f40e784a61bf205fc2a91fa63e8a004c009000a02963378b1e8073179c0228421083d002e0f18b0c800b002c00280e70011002e05f800b03d21bac58481b5036e2a84052822904ba095401c83b90c0100e62088b73165e2e0c2268039050a176c7a383f71db20f12208c55b0aaa153c2ac80c1082226f4267871d0bf21b6437e847e88232db459385f90e921bf2060c3fd08062db2052c00b000a0abc08140058ab602fc005854f03d21bac236800506ba0da412a829500120254328400596222c2405f800b014a10440f486eb036a06dc060804300520ee400240c1961202fc00580a50822156c2a781e90dd611b4004836906ba0a5432880c10c36025c78440c18ab6153c23680c113e626bc374844d1546090c55946e996e6090c59340c181821b3c226809713d60fdc2018b828d9f2db423d8b768ca306d40db80290b72171c325441184fe181c20886508c0f010c5b2441183d21bac303841108062acc1428b2e882307a43758607036a15542ac81b7082212541dc861b005201043678285165e2ccc2fa84cf049a2c9476e8f711dd63c2420c851a8d9f06c45518ab3156e2a7412185f5202e2ac420c8129121510463758607036a06dc1ef841115462acc06082430fbe271404b802888230a142268b2f166632e43c640a5817e002c584825d014a09fc81784108ca32abc1428cfc8c0f1f8c55540a586d20d8c005860f017e097411182c503d21bac052800596222a845878b19161a11ec226800488ef2c0c11f8b0a814b106c7cd400b8016029423b44118ca22a82052c00b014a02fc3038b0f08223fea303cb09017e2c44395835d06d20a5405287470ab6153c23686cf15422c3458a84030e6d12562ad85550a9e1564556828508fd047e58282a91631002e052835d06d21cac14a8b11017e2c240048607023e2a9c32f8ad5041600dc14287270dfa1bdc37c86e90e36002c4de90f48017) (q (ReplayFast.packedGroup 6 0x2245c18b51167e2db407a87071599023e0478008811300141b481b506c606dc01f809f01ea023c15f8089023e1fc43ee87df0051047e1ae8b52821700140da81b703d20394035842b001200fc014809f014a1f7c58887f1161d03960018a80817f00f42ed8f468173103c58b4089836a06dc3e987d50051000e58b840f000500ae372871c800701ec0028b1706d206c41b1808900060fd47de84cf162a1004204840708be19440728b6d017e00340158047009202e45718b770e9a0b14565805705561cc4085807f0a261b6c59e86ef0c363eb477386fb09e20bac090815915ed042e0c281870e4502fe1dc8005162e06c40db874901be2cf407b827f052617ec5658b270e6a00c475c872c80072c540448b17036206dc00180bf021600ac019803101ca094c06f82ad0821042e05f800301122c5c08581ab023e0eb458b83b90e92012c3318b6e823f0224001810b0772001408f87490096011c024841c823f022400180bf021606ac0028b17036a06dc08f8f1f055a33f45ca8b53168217540fe411f967a047c02d820b01050ab62f3875484172d3c55383c683572c5c00281ab001a015403c80730792102c0418b3d055a2b2a085c0bf000602240028b17036206dc1df810b05a6003402a80730792118c33180df04fe0a4c04187471646082c1e343c996a60f245a042d3821602fc58b82d3075b198c5a0805b075a00142fd84f71d9e0f265678ba90ea50eb61d68b1685a7042c2e983bf017e000c1dc808900f600141b4836305820b4c59d8b5316b6016c1e4804904d62d54209874d08ee26ca1e4cb1708c600140da81b1036e00a406f81e704fe1d1c59142d3823e2a9c169805701060f1e36d86e30e661cec23a842885a72b1c16981fd80b63d6a08fc07b01c20b4c07b85f51682016c08f410b8112000c1dc8749008e174c05f8005162e10fc0858ae71f72198c576410b800a000c1dc87490112011c2e9843f00f202fc03d847f0dba1b6c38b87330dde0f1c08581fd09ee0412085c3b90e920124093804700f60da40d8836307ca0b142108ee704de0d0417a810b16a62d5420981291101042e30d83c900f20efc7dc8745172a042c20984f11f590f9607083e488ff0ee43a480470ba610fc30d80790106015c1e481fd07cb3ee416943c980ae1cfc56742d38ab615542a785591e2e03dc5ca40bf8006022400283e5017e0034025804700920b4c1e481fd083a174c21f8fb91fc62ccc57685f705ca2ebc5b38fb9175a1b7c3a2443f801a1ce439d87170dc60f1c041800100b206140938add09be2ba220ec1b3164e2b8c2ea8b770bea189439d86e305ca00040428b61030a17b457b43c9891601ec08242d3817e00341f28003000a0b4c041800100b601640c28af309be2d0a169c089017e0124025801307ca000c00286e30e760b4c1e4805b0e550f26371873b0772001458b8b3d085218cc3098fe3169617dc2f28b4d0cfe173a169cb271642174c2fd8624817f0f9400183b90112001458b81b5036e1d241e4844908d2107421f80830dba1b6c38b8733017e3d145938b3d03ce1d4c014807305a510fe0da81b700aa016c01481e71641107604483e50792000c1dc8749000a107458b84690892001436e86e30e2e1cec7a2902316790f2600183b90e920f940448005036206dc06f827f07921cb437c86e3083b020c02d8b0487932c5c0db81b101be0a4c1dc8749000a2c8c590805b0bf6020c36d86e30e661cec3a984751fc60f221f2c00301122c5c0d881b7005600cc018825308d23ef406f840d05262cb21e4c2d3053e1c6a129cb270bd20a4c1014003811201ec58b800304a600ac0198031005e0f2424583e508d22c321f2c1b1036e037c1498b2715be179c7de83dd09b610da1e4cb17036206dc07280df052633f4593841d1659094e12983c9000a2c5c1f2805d01061b7438b843f08921b44072443f800a017404186dd1e262c5c0d881b701be09fc149872d0cc633f21f2c005162e06c40db8b7f08c603dc06f8acd04fe0a4c02b8b2b01061bd439642538792001412986dd0e49094e0598005162e156c0d885550a9e15640db87171e260f945868f450892037c13f82930e5a094c23f43e5891601ec0028b17036206dc2f384691f7a0f7406f843709b209fc149872d16690f260248047009602cc00281b307921b74041800100ba016c02c818515ca2cac59f8af905ca17b45b143c9800a1c7c38b8005162e174c1e384c104a62b945c481270bca000434886e30cfe1cec3a88b8a84a7001402e85f901063d54371873b0a0902fe224846308d22d4c7a28b4e8007022400281b5036206cc05f81e904a6000c1e48b870bea0f947dc85d30e721cec38b86e3078e020c00084c100aa01640c28af902f20bd45b1818b1e862b921f2c005162e06d40db8b6d076e012c01483e500aa402a1e4c0b3000a2c5c0d881b700ba17e47aa80830dba1b8c38b8f130e7610fc2d7850516ee0f24234872d04fe037a282c5f90ba636e428283c48b5f17e40598005009601245bb8b330ba63d646dc8505887a3f1a21fc005162e120c23d8fb90e5e10fc02580490e3d10fe07281b1036e0b4c06f80f708230a4c67e40e588c611a45b7400383d2001458b81b5036e00ac001803300620f241f280e505a601c401483b70e3e0a4c86b8b7a87cb156c0d885550a9e) (ReplayFast.packedGroup 6 0x12fa55bc1670a5a146255ac5e31b292ace1168cf4956301b40824aaf85560a9c68d4aad8c461aca555cc4b05163692554c5730b1d2a9e2a5811a954b15cc551c37b03a52a8630f86748ab3005c2ac4a9f8c7a115254ec5cb0b821aaa54dc56708212a5e04d8104952b0e24834405180a242b47c1846e95270cfc1d54a91866e3822547cf8320760712303c135039905460a88606951b0f64275445f8ace117a30dc11506d505460a8861a8fdf1fbc4df831513812a2e06c8a898266071217fc2f90691045617f8114950f064c0ee4a859d963d4208ac11515071a1417047f386fe1fca540c1f1138129fe0d681af120d036e2b4813301b5089e0af82268ca3160c3284a7d847a37724d5c123135511ce82190ad1f060d8c81d847294f707c467a42b18562377206dc0db038d29e63478d8e93e70dbc66649eb801e007c0a049e7865a0e7a4f0c1f7053127660948c968c4f18ac31349d7824604ec64749c58d3a1ac24e1ceed1ef213a24dbc37d20a11a06340868c936b1aa47cf49b3865a0c6c51649af85be0c224d6c2d905cd12f6108838b1da9056e25e811a82af049c174400782b6001c0ab49ab824e2542134c1e703d209a248ac65b0581242e24f89098c5a19ea38ec38f0e39229e196839a844f0b74113470d86d60ae615c870c90a30cf41d543a585820d6c1d248118bd22042421c297102b0124667481180860802407c5e30531203609481bc901704a417448098b661a323fcd0bb20fe1b123fbc15d05c11fce0aa82f28fe3177c34647ef862e0ca451647ed8c5a09ba3f3c00d027911ce2b284730aae13b220ec3f5083905460a8814d13511f8e2e285bd0d551f7e29284b50fbb0f2c77647dba18e1afc2c086190d5501d603a82c28fab07ac0f482c08fa3160436247b5842a0b0a0b9c17302de00a23c4c78900ea0afa3c4c2c5057e1d5e30a82248eab159478e475390b62174014427d84fa0daa3a8c06f02f11d3e225841c848f091c6ec46418ca619023a6c54909cd1d262c28eca8e1f182438747438aee074219ac3350e8627023a3c16921391d165f78ddd045e36b23a1c32506762342125c24b049e08d46ef473f840e347a39dc3f918111ce65f18bef046e30a239ac0b3037d1cc60ee806f03bd1cbe6868c63056234ba313c6270b9d1cae10383251ba91c9e30c80710445182e30586be848b1c9c122823919e51c9e5d9822d17611c9683f90bb0d7d1c8e03582248e3f0ddc177c31f07350ace159835305dd0cd638f8335063e26fa38fc8d1063a22b22d6c585072a16b238ec6a90d8919063208ee28cbb197479a471b8c920a62386c65309c51c1e033806f03451c060cb81dc8dff0f8470846fb8a6e06a237bc2730726196c05c85f30c323b5237ac65b1e811bbe10e8ed48dd3152484546e582c63fd236fc15d20f11b4629384b51f111b3e2c28eba8cff15ac2ae467d86f6050a050c62d014119561bc837b12ed194687881dc8b5b1d5c03885ac8c4b0d941ad836900bd186e4798155113918460ee8ecd02fd181e4688a49029e25fa300c57910d1133e35384ce8bf7141400680451dd610da2f9c2c10be60b1213ec441088609f22fcc04b0871017e769805f06d517de1bd837712fd17d60248cfe8bdb0de42f645f380e208922f6c3771411176e2db85b30d5517563a186f68b5f01d43ab45a580960f722acc01f02fd144e3458d8e8a0b10e47f8842e89ef01ac10f44e3815a09f226fc585072a1b12267c6a10b9d0a4e2b3829281430844050826c8967154436244a386ee0e6a24ac65b0c5a19d223fc65b0ce50d7632a86590b9d0b4e169835c88ef08d42894475836243ca232c3bb2199118e1c790b688bf12d472a445b81de436a21fc577220902160178084885709243974429876a12ca20ec03d1eb1104e0329028821f01a4087441186e240fa207c04f114d102e11b901287cb0ee47c343c9890617fc1558fd8878f0dbc0e440898bd60222028c05118bd0eb62138cc480f301e47d6436380a23df21aec5851e823ec475d86110d550b4e1c390ca85a315fc29885a4855b3c547de829485273ac40e580a71de5094e09281bc844f08447ba420b8afa324a0fec561094616820a2c6c90289079606a90d4836f15bc2c641ab86c20d5c14b41438aee053c0e8411f871640e2085c2c1058a029c83040e586c20d5c324829a818301c47b440b98726196c35f40a588b611942ae408f844e0772043c0470382021c0a14089809e138a02ac73d1e1100e603780f2800b0d0c133400396260394001806d0832023c393400380062a040858089162e023c01c800500123ef402a8b0f162202e423e80a5158502e60da81b710862114014405581822dfc1fc8b6e800b00e4047810b0112001458b836906c606cc0358067057e047c02a8b3f16fe2b3480982a70e0202e438680c105a2179c7de827f0406125202ac06715860014044810b0072047c1b1806b06d2019c15f806900aa06cc05c83b1000a2c5c1fc83fd16de2d0457d85e71ea63ef40f2901309b62abc37f8c3315cd047e1b1806b06d2019c15f81b316a22d4c56483fd0173023430040398216022405c8b1706d20d8c01c80fb001201ac03382bf0356047c58441ab80ce2b0a08fc06b00162c140468d04821702e458a408f801a00fc004408980062a0408583f501720014212842b011e))) (q (q (ReplayFast.packedGroup 6 0x13361fe83f71cb90fb674583f71cc10cee70583fb1c21097e1db83b90676097c569867116310cee12f833b0ce20fb2205c5810ab90fb61dc83b715a90cee1dc83b71631097e1dc83b704be2ffc60583f71829097e1dc83b704be0ffc2028e4a84bf0ee41db8e5307f639ba051c39103bd00f62dc85cb0d8e00f42af8512807b002c01e884903621e5c25485550b72172c34a868b163900f61dc803c80170ee419d800b007b028c01e8b13161e0fdc300403d84be028c1dd83bd07da00f42ca859b0ab900f61dc881d007a2cd21f6c3bb077a165c2ce855c84bf17e43008d7a81470edc6ab8b0d10be352a005c00b0b72172c1db868d1aa5002e19d85d5007a002c1fd83f91ad62f0407d833b00160fe42ea803d1ad6360461e80a3004e007400a80230b22129c3a940a388a219bc6be400b8676175401e83f50772007400a8d591aba101c2e98bbb1ab6002c69b819f014603ec07c822904be09646928c3b18ce33ec689840b1d7236da005c33b0772175401e8d5d1ace356c1db800b0b720eec2e583ed0d16133435686b71ac90fb61dc8d62807b0ee401e8d590ce2359a01ec73b07ea0fec1f68d73179216e42e08d330c5e19b4114826504c609743338d891a8a342c68f8d8b0bae00f21f6c73b07f60fd42e085b90c5e199411486710cd635bc5de8d271ada0994131825d0bae34e467e8d15007b00f403283ed16651cee1db8d570ce235222eac33b07ea17042dc873b0baa18ba40ec3f71ab5175619d873b0bf20ee41db86650cd62074202876d07ee357c5dd8d251ac2175c13282631a6e31d401e82870baa2cca40ec2290e760ee41db8d471a4635446a783ff08f617fc3188bb904ba34443ebc06505523f3c7d1473b87720edc39d8d4707fa353239dc3f7080635722fcc3b9076e355c1fb8d668bab17547e04479880e1cea19dc33b0bf211e42dc85cb0d1635c223cc4ad08f1180658f8b1110be35ca19dc479067614bc59e433b8f5e11e419d853310ad0cee30087af08f20ee41de87d70a920cec43a851721f61aa40a38827103a1f341bf81d08faf0edc1de8b38867713c41db87af08f2170400e84ad0ee2141487287e10c3e0cea300c6010f5e11e4292852f0fad18063d78479167a18043ebc7d710e918062b6881d0c021f3242ec09d0861207687d8147077a0ee428b8697156e05dc3bd8827064e1c54078881d0f730df475f47af8bf216423b8c3b9076e444a2fcc4790bf21ebc3b883b70f7221744378d57161a217e2cd85951d9521763b887af0a6614bc42bd0570ef51f5e2ba88688f7316e42e584c10d160edc6a947af8ee220343dc45f988f21dc43b6848b101a1ebc2fc87b98b1a1ee42b8852510bd1ebe3b8848b0a5e1ebc42b45f990de21742b285f88f7321142c647718ee2122c2d486c70ee3122c1db83b9085e18b43b8861f08621f8419dc7b906761aca3dcc09d0ef51ebe2b085f88ee3163424583b7077210bc21883bd0ada15cc2b8884521f6145c0a3862d0d521dc455b81930f5e3b143dc477180f61dc40c6833b064e1f5a422c5710ade218a3b6c44d037d11e63b683b91ab62cfc42785910b1a11e44224b3f8eda2cf42dc85cb0d1635e259ec3b7077a157c59cc4e7109704740de476d90961db42dc85cb0d8e144a425d09f0ed921262be8eca8edb2ce4424884b0eda2cfa424c57510891db629585230eda094c4244b1f8b3e2c7c59e4b3f909e15c44224b3d8b2616647654b3b8bf2158459cc58d109d17e61dd83b70e6a11b201fc03f0bf12cde3368298921f049c091890e8e9b12d43a690668ba301642e84b359aea35a41fe8d5a8b47157c2d14b33850e08fc7a34b31896215d4597c43d0a8d2cb628490308dd7112c2eb86eb09352cae1438c44964f17ac580408f85ea023a592c36f03891856304861504d52c8619084a296332c6473e4b15962a39f258ccc2507f6399258ace6507ee3a3a585ccf71a1e08bc5db4b058aa21682111c06b04451f9e00c87e68ca30e1c3284abb829a0dfc55d4b018abe148c75a4aff87261afa57ec60d07d52bee038818e81430d04050441f80c2107a113c341044d1b7e09786de85a3157c16847d586da3332085c7d502152be61b8907095ef2ffc2018c1e95eb005c00680de95e72f9c1178dd695b7178456d45a580960f62234c4690b4909ee13d863695e32fc41fc8bf295df38c41fd8e3895db2b4c56acbff15aa307a575c5570a9a13a2574c22b04822f6256bc1e715ad2b9e299843695cb403c2194ae39dce09b2570cbb51a5608f46864adf880e394a56ec04b09d508e6119823895b7012c1ed4ad395a639741fd8e7895af07ac14b4ad587f2302a569c401080e392a568c5ef08dd147e31c8002849b179428f864a849717841ed4233849608cc11b824d17ad08ce1258bdd04662fda388c5b70e212b3e5678bdb04562f32567c241046a365a566c14715752b2e30c8f67011d2b060f38ac095931f8c2ed864a958f03440144ac5871e0c1a561c5e92059095e2d9825689ab43dc32544cd89aa1332376c4df072a1bb40ee415b82be056a560c1e904cd2afe06f81068f7f39bc743840118291ef63de84930f7d2af62f383d48b4b179c2d249af871e1a844d74abb8ae60742128c5db1dc108ee28581dc847308e46ea8dd904a22f5211cc23917d608ec5f24239847a08e47014ab98b7e) (ReplayFast.packedGroup 6 0x2a413c1df10470d5c0e5407f869e348202bc0731e1500b602b802d00fd20762b084a50b4d20060af81690ee1002e0058eb68ca3002c3284173801605ca372c00b0dc9017e005805e8c4b002c31244cf8016133a3f9c00b21350a4e00582928217002c08547e1801642621aec00b06b91f5e00590f08f9b002c77847c5801643f23d7c00b1de51eae005908c8f4b002c8484275801609d22e7c00b0b9d00a600580288f3b098455a47999e1216f4223479780da3fca3cac4db1e491e4602283d68f0b411428c47818d1e3de4273462780162b04313425d8c1e097439144e5896a148c272477b87121f420ddc0bd0375039e121828501cd1dc600580c9158d1dbe00580cd1ffd1d7665d8bb7030e32423a9c333065a22923a5c0111f2911463a5845118a6112c6284451889e1144729474b9d1231542268e5e8e932b843a48bc1046a345a3a4c24f046e2eca3a1c329059e0e7a37ac0f121c517e607883911ddd172e195839a8b8f160c05145c18afa1af22dcc38f0d8508fe070823e856332041588e26848f3ab46fe82a91c5108fe557872e845b034c14a403d993200f411f82430456377a01ec03d045a091a2cecd8f1a0e19bc69882871b09162e1c486be890b0ff42048bfa87db33f45748af2879312c409384c68787364c6d08235179500f66ea82311c05002e005803d0b39028e07880a2877b02cc08143bb81e21c5200ec40117f900561f084848017002c1dd801d004e00541de81b71642218c8748822877b3e043e243b984e60ede1c985f885a70cb405fc6970d61009e2b884cc8017002c3ce80238ae2163200ec58d0ae2214a00ac023077a0e2436480270b72007400a85cb075641a410183b70b0a1bd47a08fb105a61d0456587150cce0d2c07c826a80470ef436483ab077a008c1e486c90b0e02fc2a0853b0b823cf41a540bf804e35a2011c3890d923b9400e85cb00462a4c1e183b907560b4c32d80f3020a067c05f87af0f2d0f261de83c9004e0ede1db858a87930e243648ee50b8e16e400a802303661d242c287d50e820eac2b280df0c96041c33d8a8704ca0d2a1dec8330ae2009c2c443b98d920e240a286bf0b022a721dbc5710ae61f12191cdd31c5608ac6ff40278792122c2c385b9004e007400a85cb07760c8c1dc86c915263cf409d88450e8205ec34683bd076e0fb429d8ce6877b009c00a83bb0276161c2dc85cb0d1a0edc29d83bd017e2cea1dec3f50f5d0ede1db83bd0aca13b23a0c38f0b0a07747d882f907550ee61e483bb0e810c8e1e483bb0e820eec24586c907721e7424887970b820f0c3ae87910f0a0c8c2dc85cb0d1a0d2c72343b98d9216e41dc85cb076e1a343d78e8507ee39aa3a0c7410f290f0e364801d0b96008c1e1809d020a14b41698a9d017203ca3a0c83309221eba1e4c3c90e860e24364848b10a63b943cc849110821d0482b876e8e870f2436483890926123c77287af0f391d067728015004602748348abe87930f2441646f387120daa356c1f1059e3682327c61f0d651676327883d0b3a1a422e8c5d115de2fda348c32d05d20d441cd446d8d1a34c21ddc3bb076e15a425380d508d9193e00590ab0f5517e632d82c48b3b17e42ce877b0c9e049c437464f823a0ef41db856709da16e42e5868c8c630e5486545d58ad243122e8caf10802101c71645c1895a1dc22cec5d5107a167408e85d10b8206840a38631109e14b443a864f0642209c0b287cd06f61d0a327c59d0baa20f42e88631109e14cc2dc85cb0d16350a318c5c107720edc19686308b8317042dc809d0136213c3f0862f0c460cdc69e45d18b3a067c0cb81850b720ee400e80150b96193c1fa85330d5a21bc348834102562f146b18cc10fc208042e88d071b1a08bc7b88d1c8c9f067c2e085b907720edc427864f0a4e1bcc1a087e10c5e188c6a68d5d0e770fec5e0464f8b72172c348864e8de7209c2e083b90b960edc43a86ab0d3a2f1c6aa83fb1ac9193e1dc83b7178a193c6b146ad904e17042dc85cb0a5a14cc43a86ab0d221a746c6464f87f6354a318cbb71a6a0fec69b460185b20c6c34e87f28bab17542ce45f980161eaa192c325040e378a2eacfc50b8216e400e80150b96067c19f83430d1a1f8411282010ba607c482e88008ba736ac6ce823517a1167605f83c3109d165e04e81a8899b123c2c443ed8eba1e940a78780848b091458543c9891e20ca1e1c3b9076e12b442e425f89523dca12ac387204102fe12f83b9076e167411485d5017e133412e85d304aa379458a8e53099a199433583ed1cbe11ec31886ac84c70a140df42558baa02fc1fb8d68817f0f0c2ce825f04aa098c6e585d50b2e01941e483c30b3a09543008229076e399475080bf0de61ccc7d186671d45165e1e1825f0b3a095412e8df0879338741e1c67104a902fe14380be84ab18042ea859d0452097c1db864f0e7639746428e990bae17e43348e9b1c2e17fc318848305560f2435685970e9637ac1e18f1304b2095471f8b331b891cee2ea83f9076e352a327c0f904bd165e74c863104521ab43278deb0e9609543a085971f811ab62ff87d68c0319b433785f99d3e17541fc83b71cc917561dc8d5a8b3b0ee42ce8d5a8ba7384c1fb8e0a8b3b0fd42e085b90c5e0edc6ba83f91a95165e6e282871d31144e1428c54899b133472983f91d0d)) (q (ReplayFast.packedGroup 6 0x1eda3c3c55f095214bc2d0474f8d8e363a35ed07f21761af2319c6790c6619ea180c5291f190bee18082fb06d51b9e22586e70e9d1d8e0068f0a8eb3076c0ec8549104505fe008800d02fd1cbe80e846e8e171604385471b82523b1a23cc40308f11c2e0b689b48de7157c56246ed8726214a272c55f09c91b4e2ef8f7a8c4b0d8431246118e621842344c3930fb50b8e2c286ec85ab160441986c085a70b7c344400b9f4a002c38a42a185ba057c7ba426381ae1c6a104c5c303d217340f38ab701360d0413585850d56199436241e1870e147a05ac66b074209a201ac72f016a00d2090c26319120a9c6fd40b586da2b5c31c800303d607b437940358e5e079c01a8ad705320dc405987630166048201ac3670e5e00d405a835703d6079c14a80b303d6079c1168121837e0b4a05ac1eb03ce08b409e80b5103220d457081b70f6e432c40b40b583d6079c116837905a606b40f481e7073606f417182e506aa0a841518d9f0cc2366a01ac72f006a02cc0df80d30f2500d639781eb03ce0a5439783710f2606fc1b381bd20ae1da4324882b016a16ec0908035100a173434687f10eb207a40f081e70fb20b5455b809b04d61c2c1a0866b0da6207c1048dfe8ec706fc3c9422d86e208b2397c0050fd61cbc3e782cd06ce1f92397c72f000a1fac3b18ab30fea1ec23b1c0050fd61cbc3f2837907351cbe189872f156e1d8a397c339000a1faa11fc23f0e5e31a41548c608edb1e4c009802513ae1da23b2c76d0ec91df61e1822b04822f5a28fc51f00091dce18a8ec886cf07a40f583668edb1edc0a688028ecf207c1be88048ebf065c1a6475b8326067c28d43678726245209ec013004a0d9c3ad90750a4604f43b985230b7617343458c968eb70d9c2d5c52b20e90d9e1b382d30d8e170c2dd8013003612bc83a9095215235cc29a85ab07e2355c6b383f70eda20fa1b3c32d05a60d9c1ca85c30b9a1b1c7d886ab1f4a0be46a243678eb60ce41b3475b804a006c0bd836706260c84437876686cf1fd40de81230ebd0c8e3638fb085a70b4c3d1832306ce1e1c3c741fd8afa07f2169c2d30eb61e2c33e877c8f171e2c2be82d30eb60ce41ca86c7017e1b023d3c57d21a11e2e3d3878b036e1e8a3c5c7a703d207b43c3878f06ce0e3c354877d06220dec566478785a61c7c3ad42438456090c6fa432395c21df2169c2d30f1e170c2dd85cd06461e8c355869d0d1a36323c1c6c705a10c8e57086310ef90b4e2dd81e903d617340f38a870efa0dec346832d05a60d043c18399059e0b3419185d30f0e1e2c1c582bf058203d4330829885a70b4c54e87a295c30cb43fa4a8785a643a43d142d383d207b4543877d02ca0e341698310950f2a1c18987f483fb1b1c0fe4a878aee21bc0a3837b03a121d65438875187d2b660f38d2119ee0a1c1348d450cd634fa43ac875186e0a1c61c41578b960d440ab4ad585b2055a569c5bb0b9a1a323cfc1b30f3d2b1e3fe82cb10310d9e1c681e903da05dc1b34ac58af6148c2d04ac18b1a15c44174ab383d207ac1c88ac0906b1d9482b878a885f10c4132842e8f3f0e5476947738f3e20d43b9479f824e1e7a434c50b0a7d211e19c8e008fd33ecc26f47619566207c1958766874707c41648dac84c7193415882ab055231fa002c3890b76173413180051f8a1fa4434836f07462b1c34681e7108e03ec56282650fe21d82563c0051f8a21a41d187e904c60d0c2dd85cd0d1a18e42e181e7108e03ec04e862f0cf52b1631c867a90d31fa413181eb03da0dac0f38b03050e2c223f4cfc5000a16ec0f4801303d6006c2e681ed10d20dac004868d01ea0afc3f48b5d16960a9c56c48698b7617341b783a30d1a2b1419187cf068621a464b4ac5802600940cc813a864707a40f38322908f211c14582891b55211e62382871899001613186c91ed60eac1b78005108d1d8601280130276079c3c1876102462b12423c5bb03d217340f3868d0ba61f3c71582871ba500162dd8013004a17340028f630d1a079c7158dd3108e32da562cc8f050e322a423c28710d1174e2e988471bb608bc5f64ac181e20afa131c00304c63b4a11bcdcd046e3672142cdb31c0a0a14627426384c616ec2e6868d0fe307a40f38d1d1a6208ac683426386de16ec2e681e70fe21e0c3e7868d04c51fc62dd85cd15821fc413442639a62098c6834abf8b76173455f4ac187462afe3468d8e800b07a40f380048fe30eac33585cd0fe2361228fc1eb03da0db456b851f06d5211e120822b17c120d6094875a8d271da42dd8013004a17343498141157e20d23cfc1230f3d1dae0098025028216ec2e686930ed6211c55fc127192d2ade04d8ac0956b0ddc1bc880295670c6418a8768893b12742d4459d8b3a35c2557c38f1da521a63b181230f0d218e4318868953b07b42314a8790ea340c1428d2c90eb0a2c1448cf490df07a40f68ac490d307a40f38cf71a1e08ac690486383d2079c5598d0c90bf133c796485d8d4a175a42bc09903ea099a429c65b0d89213e3068fdc9083005c006884090930e4407881d8908b0b2c7a748418afe1b9407681da801703a4005483d83be1cc414948338d4a1a7c2e7478d8afa1b2c1c486c08baf160435e43c58afe3fa400581dc841b0cb4358405b806208bc02d878d041900ae2eb840500560f12416c0a7008e) (ReplayFast.packedGroup 6 0x76441381630ec207aa3b8c0ed01d200a238fc1eb1f4d08c6118825f036e1de2267c5c3071a159c0ec81df02de154c11684cf0edd170e0768e70846306dc118436f86de1c52118c5c904be1ea443682310b861f2a118c25f0b0a08c441d87151f4e01bc38f882502de08b4074876f80c61c2225ec65b09791d862a984ce86df03b43b0423186de0e1c118476d823a17523b5c1471f4d1da6365855f0afa12bc2d34765a0ea3e9c28583228ec7110401a451f876a0ec427c425fa152097c84a855f0a3d0b8e38a8ffb05c51d8607480630ba91c661f58f0b0b6600341ec46ff87b2139212fc25f20e91b9e28c86e58c2e3e4235cc3d707aa0034684425f8dce14c436386e50892097c35c46e784be1b9484f853c8dcb148c29585c90eea415c85087a08d730ebc1d88d671aae1a563b183d684bf097c7d386c706460fcc1d88d668d270f34876451f8b922152255c3cb0a3d097e12f84ab0afa1a542e487c688af1f0431e84568b9f15fc2b185a68b8715dc2e1425f8b9e097a328c09d0345173e29785350b9e17243ba45cf8a5e14a42e785790aee21822e7c5c30b9b21ac2e4c3af076a130a2e1c3b50762053c27c45bb8b06419a02dc2ed00b5055e19681568b3b0e2c864451f8aca06f408e873518e114060398fa8899f08b438c80b088ef04b411644658afe113e0b981dc88971a3c6a1441b8f3a1b021e2c37103950e861c98ed486cf03c416142f985f2220409488e085f3048c093893e85ab065c17c834a800b001416a400b800a002a1aec00510590c2600288408527001442f4269800a2002132c0051065090600283c48463001441e422d800a1dba104c0050ee107ce002865083db00145424173800a05ca0f5c0050dc907a600284ce83cf00143f941e1800a0a4a0e1c0050fc105ee002835c82f300143eb413b800a1f32061c0050f89018e00287ae806f00143d54035800a173a014c0050051006e0318fb68027233445882cb117d00160bd8abf002608a400285c30cd6079c2dd862f07ea19943388cf50186349c6968d2f084e106c69181791a490016002813b003500161b3801310c600d401b827f000905e623d86e6806f00dc0bc880482f7004c0f481e71e9505e600982c9006904f66d58ddb0462388209dcabf0742147a061c01303d2079c67a8d0d045e2ed205ac1c5038e0d5c2a481dc806f004c1678034806309045f14021846a2f4a00dc013006a0b3c16483671009004e0f085bb0b9a079c05a801300362acc010803500621a3401b82cb100e204c248859c806f20a4417802b8ae21e8a010c01b002607841048587016a34cc1ca85851f4e00c469488690a7e1b148748665069209a200dc01303c204ec05a801b005607ac0f3822d15660082018c1e903ce009200dc01303c2006c015d0a10275006e10480b503d2079c00d80258c5a2eaa00dc8390eee0ce42dd85cd003614fc874868d0692381a00dc777109a20e42e1801b108e3c2443286ff069243a44384021958e20e2009c13b214207ac09d81e7045a17242dd801b0042004c325836701aa129c23b401383c204ec0f581e7045a07a4009848b004a07b409e8308804b1ff455487b0802700ac0f0813b004a34b40d88d27006e00c4009850103863b4a01bc0251a5a079c67a813b037230e40f6803703e6113c061403183d6079c11680d50f1e18b47c087bc804b07ac09d81e703c200ac11680b5036217242dd801b004a05ec2b4864b006a07b40e18ed3155e0e4c0bc84650a0200c413280f50ec2112a280c6750d7219ea232c1e903ce1194184c0fb04d505ee0f0813b02f60c24232c66d027b19c409e430983d6079c11685c90b7607a413580fb094e192c01a81ed83ce21d20bdc02b03c204ec8508309002709a405a834903ce07a4135809f03da0e3c569801306221aa429f8d7880270d9c0d885c30026006c012802102f616040798f0902060354232855d0a0212d459a876a861300ac0f080b503d2006c01281ed0062099401a8ad90ec20e3c18383090d5205ea23bc0f30205112e0f48d0f18ca32ec15387648063006c010810506ce03ca015c1e10276170c2dd81e9002617340f38abf0d1a00ac2b381c9026a1b441ab8ab7013607941a0826b0d5618b433283d90d8a1544276402b83c22afc2dd85cd0d1a06140f4801303ce026c135862d0cca19c433583db08ee36ac7128bed1c2a3834018844b005511de0f481e7006a1a4c6fc8dd1185a3aac01884768d27079c1438d0688db1284083413d83ce36246998d0b050e00d205ac00504fe00d41b68ad71a6602d428f413b8f9e04f409d88a6827b11b409e8ac1107104f609e90950abe1a4a236c13b03c211b43c98ab70682207c16c81ad0b7617340f3868d1a62341c1aa8281006911b609d81e1156e0c4c1cd42098b8617341ca85850c623aec35582090d8104ee236813a8ecf425483a82a58abe14f209dc13b000a0d9c55a8766827700143c58367100a0e043dd85851d761da43c981e9002600943b6813b02460a94646478b8f3e0d9c3c5479f8f3e00141b9446d84fe16ec2e6803508d907860f087d90f5a2acc3e9837903c21f643d687db0f6e0e720f0c1e10f591f6e13f803507391eb63d687d90f9f417400247ad95c21eb23dbc7cf0fb20b2c55987d28f4712442c7478f8ffa18f442d429d853a07123c5c37906f6))))) (q (q (q (ReplayFast.packedGroup 6 0x14941c390e904aa03b407481dd02f2025c08380b3019a0124146890d028a18b43c04525a156240228cd0ab127908ee2c880ab0a320e1c2c186c904761b0228cd05d091e3e044b245179ede071218ec5190a2d08ee11d8d7a84eb1f043eb40cb84ea032a159c31d05650ed600883b4800b1b24002411f84e6047a163c32d1d85076e19389c483130de41bd896e8157076c0558591092606242478a1306f2172c46f4189858e06240118f81132d0b1e2c880ab03120b1c7c0848f0fe625c2163c0ab031216442478ae1112d06260c481db8156008c50b87f311c906262c88583091606241ca8fa70e2a1cc40b8822d0ee2025c08341898b2202ac0c4848f03b61fcc49141db891e172c1bc87c302ee094c50e4189891e23140bac379114d02ae2c880ab02ea29542488a4a82eb124c16340ab8b2202ac0ba848f1f0226120baca0d130629541c080e30bf902ae2c888070fb643a41a487a90fc2149405581db031203a40ba47db8b22201c3ed848f0fb9201e46a848f11ad201679e8a38900715c42b98984900343e449147ff915e1ff687c887a8fe70de42e547f19642233a3f5c3790fcb0b2c1ce47e18692112a3eed05712691f6e82b89328f83033c06387c08fb305e40ee47d78f460a62302c2cd073902ae2b385830156033441344458be200d213dc44504f50ebe0fc85f1008a09aa0bbc1770d520eba156c04507b90a5e78a82ad052d016e302805a849f093c11a8df6800b194c00247d38aca0f3c27342b1983a338c0c38ca88243048415847cf8c92242a002c38900091f3609d81a88bbb1774407471d8b021c723e5cbbd1a4e08d468a44b98972029226ec4dd04d91a8e25c86a28a333d9c28c4417882e106457147858f0a1e6a351c6a305a51f26332826c8f0309ac30a8ef68bd31e0427441f783ee09aa14dc843053506d6038806704d906060c08bbe822306d40884295853617a414a40cb8052032c05847c78a4e419a3e2c581219d1f0e1bb8379140d1f060bc8fa68f7b212c3ef47bb8b021bb23bbc5810eed146e28d851702d63fba373c6e70e291ede2f782988dcf059c2c186e71f151ece87487b186921ea46a2473b8f621ecc1fc873a8f6735742038bba8f63351c6a6840117711ebe33882388c6b0a6c14c804d04e902be31a80af088d1ea6196831b0f511eb63348f3c8f5715cc4cb47a9866623323d1c3950c86191c13280050f43198426f479f864e26ea368c6d108bd1e6e2a58da28da342043684435999e407421a401d982e11e400e8e488f1f3e847fd8ed481b305ac3c740cb819603623bdd07f21761dea3c9c4930b111e3e0b080288db30fa421845438a86131a18cc31915a916c636c85b0806300c46cf468383d202e225fc019001a050206cc0d90051045e3418117097d1e2e1c590a68eff0b6418d880a8ef3070c33947758a6242d22d1c5310b450246315809122051dae1b88a8a8daf1b2486744f98ae613e2255c5330955046e08d8028846308c436b45b1846216c23b0c57112951a4e3478d788c2f15c447645cd879614fc575451586661ac227cc571134111961c68465014e3fa222bc6c913e50ace1bb82cd040e0aca1dac22d15110ec630b83b4846308c42c683b1046215c427c883108ae2c844104457a1d2115a27cc4f90461115e11885150b190ec6118858d0ae217343e182310b1a15c41c4856f0ada0ec4430845703b917367c082308a3f18a433d43b59dd60fcc1d9c07318dd097e25390848463097c1da887304620ecc1ca90cb20ae1de21d7c4df096a161463783af0a350ed612f8867076a0ece12f83b2876b15d43b5851e87671f2c11881ad076a0ecc43385790a8d048e091878a8b931b2479e409986e2034c0e640918132089c04880288b7712d41e587dd086204dc09783e9005208242218f3e82eb159c0ba817900c61a4a005c395001514562b985710f8513e62b78514898b0274256810688eb072486a835906ae033406284c486df175406a856901b604b43b040b5816a4384099812d0ee1076e2c184b5026204e4055847502f200a41f485ba8157160c25a85670362076c41380ab02f10d7e1b89064816b059c86590e1016a0d7c1ab80ed1d622a9c116423189f208c41b744638682118a1d7c5210a4a3fea1b7c3af04be21cc7c0836f004e21821d7c5cd1f0217343bf86311f4e05dc0ba81710e2a08b407487710ede0ebc59283490b921dd4199844a875f0ebc1d8804f0d1e398c2848e4e8f170ccc764477f80461f0a3bbc6a90dd9173612f85c910da17343e5825f215620ec1bd85810ace097c20887ff041a0cb41cc869705961bb440d45cd84be172443684b50b023e9c0ba81710e2a08b423a876e86df21643e4836f0b9914562b8886089f31e6c12f80230f51115e3648fb10a16145473e423184be0ed41d882310f5215bc22b877f09f23e9a22bc231035e097c3d4856f076a0ecc2a342318462115c0e490d506b20d5c06680c5098a097c1da83b3036e1f2c0d785770a8d1b7e0af81690459131636f877103d6076222bc2310f161ddc22b812d026604741d783b5098a1e3a3acc7710eb11e3e3e387710e29115e12f83b50762172443687c70ade115c05a84f9828e13e222bc0b3019a0314069871f075e0ecc22b87b28eef15dc2c6825f0eed1e2e118825f03ca06dc3bbc5c910d91d860e583570ee2) (q (ReplayFast.packedGroup 6 0x147e2ab85650b9a13b224fc49f0a3d21b619089c48ed703542ea800b0082041a065c35f08221dac096854d019521ae25380d721b21cba433c0d70c922b4413148659f4e1c5407481eb012605742c283950e62218e2538209020d218604a81068c2f15bc30b485f894e2a5a397c4a701ae1924397826290b7011c02080fc8c3706cc1ca8f411f621c5430d8fa68f9b041407e84a701bd0a0e29387cc85030a041418c488d43129c06a810288df1a9c35080c308dd21661c0906e8723435409a839090af129c06a90d890ab09a416e8208851f18f405e828e90a7129c028484d8d92196c57f839307563f2c1ad907d1ee20b0208dc0930332046a411c6d31ef6179433947639046368430f8a67206a08e2227c38d089d11be2378f27079e1d8a425c011001a060a424c37306d5186e15c861a908f01bc791803890872bdc60a4841809e0f6241fcc211d3208f46f640ff801e003407f46fd801e1bf236cc08b095a14b436c416982d2057c01b483d895a041241dd0b114bd20e607590ea85bb0b740979078906b25244a6848d128520ce16782cb13710f4610483d090633e0c53380fc905f0b644df482d813a14cc0d4482581363af2411ce03206e36821e8c46f08e20f4422180288eb315dc2bc8a7481030fd4040422784e6208c57c416384e6089a065c0d30ee21d640b180ca90470dc43b580d3038a208c3c4c12d0bf90e4636f81a0860f078c183422790921bd41c880f102ba058c3c480371045047e1088227023e0d04412482b838a04747644829811600a2412c0ef01d6215c0144823813603f2410c5271fed1f664f480bd1271160e08284cf820e2bd405380f288b715d427d42c783c609aa15ac3830d92196c26780b8802b15d421e848d00290a361bd81af05b20b1a109c5830fb107e6077845b042619a416141e9856a417415a828d0f4e07a48508883212a157c473813f0d1e27620f4c1e9095e42847d7855f0d1e04fc0fc8c97025243e445c41f990f221ec43e827106fa0b6458d835483d312bc36681e907063b943a08faf111a157c0fc41e98d9a369c19e83831dca418c25788211e6e1e347d785c90ca60bdc2af853d03d218a433d90ad1e96227c82788a8904321ec79c8884856b0a343d382b4866f0c5419488a2856b0ad446a817511850ad614682b5066e41cc43f81ad0d8e206444990951f6241d47d3855f11ae142c46c843d103e236a40cc81911811ffe2be86c7095e0e3c10586c303ce1a8435386530cf6177401a47b18bb618ba19bc28d056a1ec45708175066e223c3638fb11f4e3f0c6a247b195c21b1c83987ff01661ec40df8876903707a410547b1819e11943d847ff8d8e12bc453837906ee22fc84a8f3d0b521f8415242b5851a1e9c15a44a989522422309c61307d51ff611681ca856b0a3436390a10ffe3d0484a871520ea19342af80e10ffa235445a88c306f20b2c15a47fd8d8e3e9c7d8850b1042206c3fe482190f222dc45d88b9035a2cc240fc57521a5206e3f5881a8fff1ffc46188951e7223923ffd0a10ffe207c40d88b2903f1fac4468f39116d206e87c887e90333ce446b428d851a417414688eb117a42ac87c8888851b23ac40f828d0bf2206a146c81f11ba22f487c8889164223441468818903f23744658379114e2372348c11d0d21206e46e881995c2227240bc34904d9204e7848f911561184e02b86131f420b0a19bc8c1066e2282407c3310ea51fce2d9865705251a4e04b8693036e008c53647ab8d921d023a5c74b1edd133e82983ab06b60bdc160428d81e20a320f0c5c3099e03a40f0876f00c60d64066822d02e641e2349c693012e1fcc3d58585036e028c3f58807804e287a402c02713411fce3f98097036e008c4fd43678b0a1bb432d80f106ce0c1463747f3812e1a4c0db88050bf2201c24787f2900f163c2b887f38fe6287a402c0271f022682349c0970d2642ac0db802714b91a4e3498097036e009c4fd90f912951ed62478aa88a2f034c1b88fa7153605fc28b45f98cb617e2349c0970f6a161c54d853b0d251ed604b87ab036e1ed482b89368f6b1b243ea47ab836e13e42c6428d871a077c0ec854905191e260788789109114962478922851b170c267816f045a3b0407e8041038d025e04b87b5051a171c7c08894881715c43d541cd84ee0d6c2b381cd0a4a03bc03142db896a102a146c0970b8e1ed414682db0b960ddc1bd897a851b025c2e3828d0f6a260c14687b505b62aec51447b58f6a160c05180969003027c08047f18c9a1c723f0c4ad0fbb027c08347b58fba1ed404b828d11261ddc59088908f8304e43e085248f6b025c3bb85730fba163c24787f1012e095440346598cb21ed23eecf8105b61f742c8848f0672128c4be47dd851a1f6e401858c8ddf0e2c0d8837104e6034c76882951e52070c0bd86ee8faf04e43e0c1310bfb03ac07780288a4b0e2c16190eb0436018a28cc027120243e44b244298b02099437642db8eee025a118c23105b610a2146c09704ab160436b423b817a10f42478a9e83f321dc827889881570b2453d40978156025c1c3858321d2077412a81710ee21b240a280050b5a0eac1a5809503f218ac13540978156025c011899711ca1b2455d8804812f08ec2c8848f0156025c8558800812f02ac11d8591091e124c24590f90c7a14642c6856d0ae6) (ReplayFast.packedGroup 6 0xcb42a286b30c722a82011c0010046127c435893a893f008c28b8449093d145e49e848f0a2d008e00085430046026c12f802b1289008e2a180010e5e008c4a2458f813617e438a8fa70b0a0e5436780ed01d205740f585af006e07d486c8b3704d5150e249851709262aa42e845178c621d842c444cf859a424a24fc93d11fa1ed449d446d8a86267a1e8c56507a1102e06585168797025c43c437d894e219a134c645093d073e3978852823315cc3ac41158b7a1fca029c1190d0d001e0c286928003000436c83c7000e09a404e853300a615cc25686e7020e038457a80a70276068c0a381ce80a709a404e800100a61b641e3811511ee12b4183c735020d09a602980010db20f1c003811504d2102c18387b513d90c1e0008053022a1b641e38007081615cc3c982699f02258a003cf8100a6045436c8269000e2582134c4a10dce11b4053809d0a660f2c3ef8431109e10e2029cf8100a50326253885f21b20324134830680a7000436c83c7022a1cfc04e8533095a1b9c08384cf067e0d0c0298955117e21344ad85bb07d1014e36c873f0a66027400086e7095a041c267834300a60cfc1be858e8e7f000408a83890d922a4c826884d0e4a1eec4bc89570e7e25b23ddc02b12fa00fc4ac405383f63e0c81d80528db300042cbc68f0b2d1a461988aac8a87150c2c445d180562402289c51315560a2459545139b8e144c70c42e182c205b417045978d92363a2c7c1f1176233cc11a8cf4899f0274441859687d3027425684cf0dcd0ef604e852d095a1b9c08380a7019a03640d184770db20fa41ee8629086d0df603884ee862f0c4c7e2411b91fa20344c8400180020ef201fc1f1062d000657080010b1e04541be4027826a117c08d8709079a031406c400780562592000cf81007e1a442e884f1022a0614013874316421f6c08d868f12b2026c3dd8cc1178a000437080068fb705b44be411b826a149c25a81c90e1206940d18359018a022c08d47bb89261642348c1150b1e17447c08691041a1a5c3dd469183121f944b745d19f02163c08a85d1036e20122e8c1b713350c5e18b89ac8b1f0ef401f85198d2217520e9c1d3004e0dfc51481b70eee295a01fc03f077b04543ed403f807e0ef42b980e115450df61be8962877b0ef408a85190b1e05d44af458f822a17443f5858f0e1606dc4ba45d1901a0cb442289728b1f2c843f5896a8a330454462858c85bb057c16e43bd807e03845528115077912ae4038f39141500fe7c0803e892315940db8a51037a149c25a8581023a270c410403f822a00fc47d85d11006261428c84a70956163c24889808a33260c0138984807f2b8446781150fee00fc08a90f906f900fe08a88cf007e25bc3f5896286fb009c4b2403f919e174432d82c3072643ac1be809d0a6612b40808af501be012c01f90e50c5a1c2c277437d9186045420585730b1e122c1be440b8a32263420588bb0b11230e08a8ae11185235648f8f391279233e2e881151f02129c1be88c2918b2c8427c48c3836e2c8446145bb813a12842dd47df813a0f2c25087df08620fa409d48c3920a1c2c47c483d8136299a403c49115511ab619486ac8fef23fc01389008f4320344c346e7813a20f22e8cf810ba119461c783108ba304541de858d0ae220344cf43bd804624021bec3bd037d0dbe04d810080a70f34275904300a508ee3d08fb082cb05943fb4167896e0fba08ac36f08ea059c36781b710ca1b9c08a8a4313c608ec51e411586de11d40b38fa7036e0eec43286510aae051c16c837d063604541b986c91f62173634b82f2822b3e9c38a80e903d6024c1ca85850e6204ec1dd86cf0b5e059c03b815d0366186c1b58115203e137c3348665020e2b9c025804909d61e040cb85cd0ba22722373c947004e252a328c9db124a286411d8a1e8adf10f454f40bf862602fa0b3d0e101da03a409d81670a4e194425a86e686df0eec461836f1f4e05741ca85850e621b3c38a86310ee208b40998b250ade201c462802714ba27ec3e187e4918b27dc3f58a568adf230c7d3815d0e2a1dc41ca85850e6208b4049856f0b12122c0834807900e2862461c6311186233c46289ff21f2219453848c58c62219446248cf918618c40db894e91872034318876110ca230c4a584cd128d231646286cf0ade133445f8a40918b1b3c53888bf1475230e3b086cf1186133445f892c91871b3c45f892a8a4b149449048bf863627123b0c56f0ec122ee2498491132d22e64258af51e02037a33fc4470cfd22de56486768ab702c408180ef0412425c014427d8ab609f2277c4ef044a183c21b48a189de228411248b584ae19ca03ac06f00e922c62c286ec847b376c5f6823d1c4122be2ed8d9489f315c427c88a98eee25f2451c37b06fe2332058c27701d6110c06480b089f315bc27c48a18c32147244fc7230585225e1ff8e788e73152c843424f8e72093c53e8e22912b3c8428f407780ee0ec20aac1551145040e082810301160822442c6450cf520a6049882891070d740d348798d2623a218ecee70639137626e867890e7129c06b846d10cd21c6081905f020d11b604e846c901316fc404451f8b0a0e542b2851f0c211dae253876a90df005c006808b01da1f32343c68705c1173601e8a6704710ec61d8898f09bd155e38a8585072a138c15c8eb309bd))) (q (q (ReplayFast.packedGroup 6 0x2b9c233804909d609ac380873b03dd04060808163800217dc453411b8002241c300892e82030394000832d0fea1d0c048895c81cb000432a88a6818f01cc4c74015802a000419680c714061fd44d481630b1e289426789d2818f031c19687f5095e15f483a90a90b4614d41068697064606dc4c940c7a0ea1b1c85484af0a6214d44a3868f1282252c2468e96802b040408d8015000203941ca8fa70e2a16141dd86cf028e16bc07c85ed073a08cc2c780c6846700041968347041a1acc34e861f046626fa072c001072a3e9c38a85850d9e1cc40a3815d01d200a4049848f018f279434e80e4802b000419687f50e3625a44d38493000221ac4ce80c7091612b44d189950aea10f41f080150d22121c4ae80910caa25dc155839c89270004436897e818f0e3c16e80c70cb609cc83e88390052024c24740c780020cb44bb84cf12ba026c86c8a970682031c0f1864f04d9046e08d857f065a124a08dc32d02021fd438d84af20ee1a3c4b38873133241d4363899f0a6a046c74b41018002124448e80010202058c367858f124e17b4302891082030004483849f020225440738873129a10f44a4449f8002241c2bb8a7f0916129c256894d1292250c21e83e1041a151c27a8015090e216432680e1211e249a080c0010aee0dec1ce8601125e0004435849f020214cc4938169059a244224fc0011292253421e8943106a0f843488487093e2442249c7830d1e0e5483a86c70e02391a248d0770d1e1d3a08dc48d023506de4cd89a5025206da0b4d0d902d22092247c037020d09ee35a827b04c9083e38e86a90cae083a1e6c58107261bb4160827904c90f2e230901886eb210c1ba8e87080a39721bac40915bd0c1e3478e46841f083c28e428180022a044f4426380020cb419889c083df000452989f10d5a272a0e7c001065a294a0dbc3c1099106261f08e7c82270ddc1cc40e78aee06bc86940e580021c4c4f240918cb60e4c10883410b3a26bc16086a704ee02443124097800228b4300898a8057047426340238002297a009c35703b9001e08981408003000400980070ed616342b88f81012e26144538b2106f213e44b840138002025c82b85150d2e16342b68571126a229c1ba83790d8a196c49140018002004c06e81888027008c00980010312229c196835105ce07bc13140138312025c015887e800306240098519036e004c0c480d50002025c45988db01ca171c3bb889306921ea446688a3035e0b644d6828106a903960c4809710321dac44940138002025c00980e510fe06dc0e78887065a22c435484a310f90396009829f0002025c07288b10d2e0624015832d114e279c1a882e70d5e039c0df40e5812e00040c48013005606dc570832d0b12128c3bb88908057203446c88d7036e00ac46d87bd11a5004e0008097002621fc0ba887a8027039404b8001036e0c1c0d6800100260f2c45940139642004c4f34307901a025c1e688a706f20c1c0bb88c6879b23640bb88da879723042a288cc839f124443f40e5812e00040728f8107990396000888d00022b844594097a1561b242c380e51f623d0432b81cf03121eac1d5834b012e123c78883ca839f1f5400040e581ca1b24867856d0b1903960db80231f0203942c4890481cb1b240c480e500460e2479e8581012e1dec36081cf0d2e14542494589a0ae226a2b9c34b07550c36307830c8a8b09c44db45438ace181a292cf832076071a28bc3872049025e82690b3012e0014253862b11091336057855c8837036485c8028874f413442640e586da129c1b780d70c92098c07286e90cf6106c1d344ab83f61bf44184493911a2244445888f092622340f8888a89270b241038d9083b33c2c818807303b11246570887680cf035425386a100ce041a247c6c90756129c0348fa70f563d047d888950cae3caa1e6c88f0fd6224a1e5c53b1d490c1e0db88c88313008c18381b703110c1e04b80070c2e1622034c0ed1b3201a40824189812e001c476848f079505b6316881482030e2c139809d05ba05b408082bf043600da0b6c0ef01d60274299813b05ba17f41e690e509d610e40b690ed0da61e6a011c189095a0274183802286df1f3c39741d383d600e20c4c18900020dbc0b1839304e6008c82e83b701c21e3c2498573101a2a945268a4f0922074a249c981114e06dc1bb89930eee25e21b7c18906de000482e8ae1095629321b7c00120ba0624266898102ea25b20c4cf81000241740c48163005626140db8b21115226820c4c00120ba3e04266818906de00ac4c2436f80561f0c4534189871e133400080231f02062432480d7094e0df439786e91e4e11bc04d834106de110c36286c103c61f220c4c1890f4206dc3858988831316442498189114d133600087151f4e03b4074815d03d600dc04981070916164224fc0e1152d11b607e82990136024c10040238002008c1b88ef501a607143d28107091604740658aa90b1215c423640238002008c256809d020e031c06780d70dce038424f89450ae2417438f8933154623fa24fc001004612b404e8107019e031c38f905d0166145c32d84cd093e123c57089008a2f000401184ad013a041c06780c70e3e417406b86e703c603cc03985170a4a133640184cd126914962a1848f0a4a133c486454395521f2c47a45178c5a09ac5738ae4893f) (ReplayFast.packedGroup 6 0x1fd437440dd81ba048c1448b210d69037687480dd0dce415c18882a5079219040f081db0d69037606e86310d9e0a9445f86b481bb048c144832d0ff61f6404d86e901ba0a9430086b506820e44320868f1d8e047472081a10a6e1b7c3f040dd82460a24000839d0dd206bc3ec832d01ba1c04851835505ae0b6423186b481bb048c144832d0ff61f6404d837101a6037414e81c501fa041c1928579023a0384245843d1d9212243f886b48ff70a2400a87f50c621ba23ecc7fb0e02048c14487d915c21ba23fdc4f902460a24196827f0e8607c43fd86cf068e42fa3fdc123051200041ce412382461b9c82e87010ff61ad4364904d007e13e2091c7fb0d6a42ac09183108ff742ac36483111526415c37347df8fbe17423fbc5d30fe7138c27c836b09e642c428c47bf86d607c42b847758eea00523c0cf3907c1126e1fa849a8e7f1cfc2db4745893e16dc87c855680df3e9c0378714890b0eec2d640f1804e1f8406a83bc81db12b404f87e10c5a041433c867b01e203b40a9878086330c642de44218f7e10842428c0a89af025426b43319e0e3c22018c33306621512010c24f206e00c43a2822b0041010e0fd8f830086041a3f7c8091f311f966b88d63083e35fa3efd0570e191f7627a848721f2119a226c44d137a310c24d46ff8c1a4372272c6ff09ca013c58043198c9e0c643534031806237723edc49f0d4e1dfc32747b78f6e0d7a3ecc0cb0f9f18c401d47cb89421f72194c3290a891f0e6768c29030e32ca242c3fd183d11e62dc86bc8843102444b441988322ca217dc42105f614820e9c13f03a500763e1801d08f212123e4ccbf1786061c64a47c3803a1f0c20283f718191f0e60083ff1c991ef61f28ffd0b8115362a68db085f70bec85747bb81f21c523dbc04d00150cee19d8be88ee32fa470884011c2d0c26184857f0ac611dc0998771104d1ed655e87b6894703dc62c445b8f6a23dc1ca84a30afe0c8c48b86970eca42540ee891b0abe051c22d89188977058409784ba8eeb14ac83146cd8abe1b343ba47b589461e9c4898f39122d062e69f8bc3031632523d0c333065a16f23cdc62d04d91e4e2f085e70cf51b8604286e10c7d1e3e2fb871f0735081e14482070d4d1dee30b83c10da51d861448f390045109e213804507b51bae20286ea8cab175c1f54001800219523acc00113551d4e00088348e9f00044174743800220ca0f4c00103d11cfe00087d88dd7000437541518002054239dc0010fdd1cd60008a7e8e3f00044d9433580020cd22fbc0010bed107e000841e8e270004524470d80022272385c0010ff51c1e00088bc8e0300044ee46e9800225da373c00111951b660008a6e8937000424d449980021262369c00114ed1ad60008a088d5f000449746ad800228fa354c001146d1a9e0008a2c8d270004539468d8002269a343c00111e119760008a468c9f000453046418002288a313c0011405186e0008a748c2f0004535460f800226a2303c00112a517e60008a628bdb00044ca45d18002241a2e3c00113391716000898a8b7b000446e45bb800220da2dbc00114b116be0008a528b470004479459d800223422c8c0011111163600088e28b1300044f24587800225a22b8c00113f915b600089f88aaf00044f44555800228022a2c0011159146600089d289f300044dc44f5800226c2279c00112b9138e00089be898f00044e044a38002247224fc0011271125e0008942892700044a4449180022742243c0011221119e00089cc886b00044e543e98002125a1f0c00112990f160008a4486d700044e743258002286a188c001124d0a960008a24853b000451042898002283a143c00111dd0a1600089a2848f000453442338002285210cc00113e107be07d81a283a70d3c3a981b7921e32420dac29d078905ee21b84330a5e403a0b4c64713c105962be85a9054a169a086c6c71e79040e352865c820305ec31282c481930d5c66340a980da0fc2044c285050e0a24620403b800200540298a0f1316298c0b48001002a297c1c78a0f1272014c04489e904e20dcc4c58381035a298c06485bd0cae1a9c36290f90aaa29641aa84a710b20b5c38d814706220dac530821908e602a427182810076041a064c001002a24e4029808906e6040452c80010112298c0b28001094e297c1c78a0f13d20b740818fdd0192098c4e082810956043416482e7164633f423d82d70e1a36a2064c4a705ba040c1c7809b0682032486c836505be215432086270369043600089e9141e270414084ab0219040600080151272014c044898b141e11241f4810081130004507898b14c602240b4c83b145902260008a6314be15dc0d6885910d6296421e80890a8e16fc2d986570d4e13cc27a868d048e138474140898002298c04481658e362982044c00108920b74080809d0a6612b4373848f02d23f7400680710e0e270421a84310112174a080c00114c6297c21e80e30aee294c1f0848d090d014e000801514c60eec00086cf145a283c02989b30d3a3e9c38a85ad0b1e03a40e989c1068e024c192820704721b4c6f0405380021b3c5168939035a15144f44015802a09fc2488373020206cc2c283bb0d9e0e547d387150aae186c432886f0b5a057403b80e903a60dac049816500a62a0c80f85b70b8a137c223867f0cd219942ae813b020e)) (q (ReplayFast.packedGroup 6 0x6640c784c7041e146412180150922175425884670146130a0c7c1670326067c10781670116067c1de82430d1e3a746808a6506ba08ac73d8e63031e0f2402f8e8c8487059c045833f03320b74414823700760e2c32d8838846f08b43844167833e0f1c04e834720ba299c0b3868f077a3a7412e822a82cf0d1c82e83c7033e066411b84eb02ce090c1d68fbb07de18242a8814482cf06640cf84eb0116024c04e821f0eae1c8c1c285b310720f640b388288487299c7a54237878e0d1c82e8a6710121c8c04e87ef1e9504f61a3905d14ce022c04e83c70326067c0cc88a1080e04f41fa8809046e3c243a6423790123de43cb851c827b1a3c09e8243046d101e3f7840709d612d41f783ac880f299c347822b9b9237bc1158e1a87eb12d427485490f090f1e1a3819f013a024c1fa84871db60f1c1eb84670d1e12440518e6287eb02743a784e30326067c189880b09223e9c27986010a32160483384b5208a1d6a041c3f5010510161fa849887c70fd41f1403f880e00fa201c48d007d1006202803e87ff100c01f43fd880200fa1fdc3ff007d0fe61fe803e87ef0fec01f43cd87f200fa1e4c3f7007d0f0e204803e8783188401f43bd8c4600fa150cf0705410ed62578556874f196c1e6431f88460c7a1d2c40308990e4680c87b4806700cc3754377813e1e6a184d0c708f104b60968308802b0e5c00a4375819e21821b3c6c9074d045e288811686bb178421341038b02040a013c02707790d0e114876286771b1c2e04337866e3dfc452432f807e0cec799877086531d0c38082cd09e90c7e0f485311e650c1618882cd093d06061ae818085f30254046802885a717f4161404d809a0b4c42d42efa1ce3c2200fc01f003203ca16bc1a103d21ea43ae42d3819e3c6437e42d186ea10e401f41d3807a074a162cf150bde11643aa42bf95c2161a150c4e11fba0afa13bc38b074906ee27a81bb08cd099e21383dd01aa041a127d0f912cd00c61a5813f0d1e00c40e38c9a846712e406142198a8206f6347813f038e32b203ec07d007d069e0e583290b79062621b8421007d0076219801d007d056e576803e81470f0401fc03f0146056c52881890b5e148c83a4189807e028c10c81a70312234a0d3c03f0146056c52885ab0b5d056e051803f0b5e056c27881a71302416c3b341a7814600fc2d78233014600fc79c8a4c82b7069c10c81bd007e028c2d7815b11a6094c527855f014600fc84a85ae82b700fc051815b0c0226020adc03f01462934051803f0b5e056c10c81bd035a2cc43c18a4e84671e9c505415b814600fc1198a4a807f093c01f8219037a1da40ad424f807e163410c824e82eb05f429f8ce8807f05d401f86c904ce2a544f7853120c5099e10c880d037905d601f8da7067e069c18982d902ea07c41734175867e069c1a1803f0d9208640de81750efe271a0bac2d12096255c30089c8807f05d4364904d152610d401f81a6846742a42d74219a142028c85585ae82eb417410c40a38466028c85081bd02ea099c4ea90f921522842133c8a70466028c1bd8a0512da1ffc0678464848f190c329867684671e9c051420da15207a20e7c53f1a75028e0518b21034d028e10680a30dea073c119420d95c217b20e7c379072e073c1cd40a38b1a099c2f6820d04ce17b4051877704663ce4123426781460d9c1198379072e1e841cd40a38b1a028c127d0570379028e2c681a7063e028c2f68f3b0af2091a051c585014608cc42282190437034c20587a30f6e0a62106c67d0c2d07be2a58b0483970cbc19584c6838f1d642c881290d0d06f60de8931092e1b2c3c686970a2a22043668a78837b125c0de81c7034e220419c81cb21d21fd447e41cb8ece125a0e3c49706ee06f41778880837b1b1c0de88fd0c623e9c1918941028e1a5c49e857512820b4427d893e837b1e9c46a41a7834e289c0de8ae112f106f651886a90eca1aa451a8575212a3e9c191855f028e1a5c27d8a32834f1aa40d38a2f2156415449490f913bd069e3548561094a3eba0c4c93104a6293a0afc3d9164e0f5a0adc1b905f206f208fc4b10876207a02fc4ad056a0e2c253848b023e0874108821b0312057c33786690ce220e413b81b1034e0b14418836506b6072434783b500520f5c096815b0be2017a0d3c48b094e0ad40c482770716057c33488390ce219bc08f821b0422087425680f7056e069c86a8f350d1e15442a4855305a6071c29286370daa11120afc65b0916129c15a818904ee047c10d84ad071620e40e582c506b607241da8537005204b40af81ef0389072e35f81a785ee0c140d34189823e084425682b5044e00542d78691098d047e15a838b031209cc76a811f044e0afc3348667002a03e412784c683130ad41c584ad094e122c10681890cd20b5c79a82c30582152407b835b039609da106c2b501360d04881827704ce18ac1c88203009a1bea0c4c38b122a0ad42568613094e122c1ad820d04ee2a3c0e4868f0a6e0a842e9843506d6062428c42a181f606640e24277802a008c2db85570e7e15ba106c27706b60d9415a874705423fe441480290d2e0ed4131820d002a08e4140903707850b5e15a86970cd219c404882c301f21d24106c20d098d069e07c81a1034e04ec29b429d8c9619ca080c6590201076e256880081bb048c144832d01ba) (ReplayFast.packedGroup 6 0x3140f58012816b00440e580410776076423a80b5160e01fc1208d2d049a133c380424d8c7a094c1ce4241849a34c203fc46706d612445988518808301040f484570482101c066845708ca0d1403f8d208483010406990a103970eec19481d880ff0cac12a404183d2115c1dd80410022072c0ec832900fd010663c85630afe209c074903306ae0904020907a847b10ac721421b8ace3d943fe41d988ae0eec065c4c70aae0a24164828119ea40dc8218a67206a08f2008c37115360d7c20880d30196152425f89eb04360e34874844f002201040278635020e19b4256853903b2056a1fbce2f1c6e0fdc5fa4445986239ac1fb8e848887398c73d83f7184510ee7298c1507ee39ba21cc50307d510de5dc83fb1a8d10d62008bc2886719e4063801c8843027c3f64267886206242f0826687e30414159833d00e6031c37f83f088170354210431b9082134c00bc5b30636005c78440b181620f861f083c907f6301a1f0cc1308023942058cc1d0162352219ec33d1cea306c1fb8e5887a33a442008c26879f0ffc01f8c1887673d7c016438798420dd672f803f1d310d4e5fc84011c650cf619e8e4f07f6301219ec40108150c862ac817f01bd0c6e2da83cf088d0c4674f83c31d1d0c167328e8f08023092178cd571ae60f246b342b3a0321e44083418181ea06020bbc177056635341e48d5c85670ffc1fc8d4685471eb438e428f8c9e028c2db427f86520a242ab82c9098d0816102827f02e509d6102817304ea09fe3bb801484eb05cc36780e50409084e3f580dc840b05cc36785c501561d841c7877700be024432d85f904c620e438d864f05ba20a4102855705020b9c1a9828f0ab616da102c27320fa123a0fac5870cfa189a0b9c0ab02e6075408d8ae10e19075682b85bc82e7025408dd057015705cc2e8811b015605cc2e883e10eee3ce418840ab87c205cc2e885790086127c1bd80ab08b61abc1908f3b0b2207d400a81d505b2160418882730726196c37682c10d2e081417841d587c202ac22d8043093e1abc0b985d10af23cec2c8837b064221ac249843d01c6084c04d81d50e6a005416c8ec9023a0d540d182a30a5a1d4c2444213890e010c24f86af07c205cc2e885791e761644055845b03ea0c1413983930cb617cc081801483eb010c24f81730ba20dec1ce41d58156116c1f081730ba2051c0ea80e101c60ee418841d580860f840b985d10af2127c1bd81d482e7010c24f83bb06220de4055845b04261abc0b98487060a0e720b9c06f1f4e05bc01b871501d205cc0fa83750532079c13b42138426181c021886d093d084e38a80e901c23e9c0a3839507760c44021849f0156116c13a90e904261abc15981f5090d02ae05586af04fe0c443bb83bb0236174213fc043093e0b2c1bc8043073a127a08dc043093e181c00a867d0b2102ae021849f01560a342e840ab8086127c1908043093e0eec18882cb0086044c24f4043808602ac18883bb023502ae05587810ba102ae02186af06360e1c2c28fa70d921b040a386970f71010e15a831120ba116c1d98493094e010c19e8fc4808709fc243804301550ece18886c907663ec47d387ab07561a5c0a386af079b0c4c3dc43b3862209c422483e10d921cd42e8885907020d5416c86af1e7a2a4c303814f03d10ec624f8023050f10f48204097893e025c39f81be812f1f142fc80b90cb63d041c98ed5012e0bdc41184bd04c6350a11dc28720ae0f820e3c68f038e04fc64d407780ee0ecc1d841779ab235241e68d6a81630fdc73b409583d20eec373809502ee16f421380b082ef07a41cb83790f420e6430282cb0a8a1c1c06b87cb06f902567d381e9094e02542e1816f07a20824237823a812b10cc04a85a30f4227142ce4095886616f41dd86e703d2129c2c2839503661d540bb84430b3a084c7d3871501a2051c0708107056602542a2443383d2129c2c280b10a2e1b240a2806902e23ec432b83d10d3e030a213c58508ae1b240a2821904d20012058c6c900ce167414385a30d3a109c37383bb0e1a05f40a88cf10cb602c2213d05d0e0e09c4033859d050e168c858870d08ae16440d6c1ad136d02c60f48823210633bc24084a719c1019e82e85a303d23b6c2c886c90e361a1c1d580670e0e07a411481f108e633d416482b50dcd019e19e854480c702c42ea806700c510867f38870880f072c03f435d86ba16da14ec5db0fc60a7213bcfb10cd2137a108c33d042209da1dec6c90b150db62ff847b077906de09f81b686c31e4c2d2433787f62eda12ac3371efe1e7a08dc11b04aa181a14dd06906da0d8414d43f587ea101a205cc110792306a204c81b0ca616e2203cbb917820f345dd44059aa6358c1e68d7e87eb0fd46a683f71ab90fd61fe803f1a8d0f8e025801c877b0ef41f143c78af61d521decf5708090eb600683da87172ca402b8104870b0dc4069882a86bb229c129c37b06f2171c1dd8324841f15b4850820f03d2116c2b68253213e27d2107c56d214215b410790748617028c2644259871e19441858259069d0cfe12c825b0311093e127868d20aa261c85089030d8e1dd482b8898849f259c34690a1120609fc12790a9133109763b085c48487162431386010b0d08ae7d38f411f621c5408b84cc841f14ac00a4199833e41d40c7c09d02cf059c19f8193033e)))) (q (q (ReplayFast.packedGroup 6 0x36c03f860f0c4e06bc1bd832d073a0b2c16782a50a32428c048835505b21c4a03fc0db01e20364046868f005600c4014807f050a15c41bd886d065a0e7472083c505960b3c29b80dd01420daa03fc0db01e20364046868f005215d403f824f09623b1c196811d16d2175459785c680ff036401590ab00fe155476380e7023a10f42ea835c80ff06bc06d80f101b2023434790ab00fe215c04d810f0d260cb431e828d108a0c1c722865d01ba19ac881410f835e15d42588b2f06b901fe06d80f101b2023434790ab006200a41318e07059e124403f84a701aa15a408f40db81b203c4855802b006200a42e2864f0bf2008c0d7811909622cbc2db80db10ae17543508789019503c606c90ab006200a4347853b01e2043c2e2864f0bf2053c0938ce70e9632b2087c157049e19f436940f18b461a1c0f4876d1d8d036601880d9021e1b2482680f0821f00a413a811681b300c406c80f18a7606f206cc02b0062005406c8fc504ea0a0439d89ad0d4d036604e802b006200a434780a307121b24549836709561c943fb40a384ea0d1a046c09d2156023408380d9068e1b7c05140d9805600c4347809d011a041c06a83f1018a0414014862d016a0074234900f092a0b1a051c09d011a00ac018868f020e03541f880a3033a03340628105215600a41a3838f03f601fc2e982f703c617f466582af096502d606386ff1fb9028e08380cd020a068c23b807304cd027604e80b4811b1a3c01580310052129c2568537011a028c05ac09b02cd028e0d181330daa110c1f58afd1f4216cc101826b0ba601fe27981af00fd023625684a7006200a40c99031011a40641eb80fd1096017c37e402b814600c429d8029005605f40a88cbc814700ac018905d014600543ed40a38062034c3d28873020e03f42568057072202363478537088500ae018808d20ba09d432785f906e2034c258802b0389023605a839704ea034c01880a308221e944398549020e03f42dc84ad00ae199c04640a3816a0e5c01880290a76036425384ad06ba07a41c88e650ef6028c33e824e81b302d41cb827501a603641b78247006214ec08a835d01e2403c3c9829907ba0a4c32f85fa81e3091c08a850508a2177432f829281b302d412380310a7604541cb827501a600a41be839107d60d74228864703ce070c1498f8505be197c04c8189021e096205ac031072e09d405a87a10dde00a4000c001073502d606987a510e6041c07e84ad0ce2015c046c3910a6e056a03bc0010eee17da01ac859004500c601a90ab015616041c486c90d82051400285c900ee086401884ad0c5a027c3c9801d0a0e0b4203bc5810dae051432b800500ee172436483890d1e00a482e904d07561fe409e84ab0ba6124409481ba80ef1b24347826921560864253904d07561e4c0cc8813067900d6347802900ee023413a877705463cf438e86a30cae194c3328661006a02d42b4840a816b07a401382b3102617c419e87a51079023601481170e3e04b4046824f0cba0e141468554811b00a409685f700ee023405a8347022e03c4114871f01b2436424584a702ba04740e28371025605042e386ad035e0b647614141814618f42298285051a0f12095c15d02561c2c2c4820f0ae21ac435990a50146114c34c869b07821cb431d85b081b300a403b808d016a0d1c08b80cd018a036406a80f12032034c096809b04521c7c347815d025605042c4820f0d6626b4051872d180a337437c86e3010905763b9830b0d5905060148077011a02d41a38117019a031406c80d501e2406409685f7013608a438f868f09e20504051835c82832de46028e0d19ba428c82886e0825b00a403b808d016a0d1c08b80f10e3e1a3c2e286a7035e0dfc16c82e9023a1754147812d01a640642ab90c11c1904b62ea85b721b2071424583710046155c31e8452822f058c3ed40b58e3e112a044c0890769023638f870d0b7a228c1cd4077830a0ccc03b82750692071a03bc029030a01dc3bb878f063101de3478333030a04b479e871d0cc2199415180290d1e0ccc0c28d43069e01dc37e801f0282325c2ea808d013e1f845e280c5030e00e4660408d9ff60acc2024077820a31ac04f808d19a61f92014c0770052025203bc1851f4e01dc7d880b50f661e8429d868f05fe390203bc0b500521e847d3806f022e01dc116868f02de04b61a48d4280ef04b438a811701ea03dc0748fa7036615ac03b8179009605743f484df05a200740578fda82bb045c38a80e91f4e05e402580f501ee0fcc2858431087610dc2008bbe80ef02d438a80f501ee3e9c01480950a7601dc0c4818105fe1fa2096c11701661dac0df80aa822f3e9c0a380b500521e8404a811700f6063208bc7151f4e00a41dd8107094e12b413b86e50cde19c42a08f6702b60cbc1ea83910bde17ac1eb8acf075e144c27a40298b0a0e540d986cf21963e9c38a806f00ee057407488290052045c3f185db04a2218c33f8013045a1f8429b83d5088500a638a80e91f4e0574414806f00520e54865807704ee1fa41f18106816b1b247d884570b0a06cc3a0812d1f4e02d408b886508ba15cc3f08218825b02d43648457094e1d044328427043200c41d580770a7610ba05ac4570d9216140d9856b0455004e3b58012808315140f887068027010405a857f0ac604b463c8eb1019a) (q (ReplayFast.packedGroup 6 0x25a018c4a7001209e41ad8fcb06ca00dc257802b07760044256803103f2086c01c803b01e200543a2403b84363f2c08184291e120d2404d85270976056c1e9807e807312bc004835b005600dc25380110726196c41c803103f2086c0558039007601d682b81e88077026c141403980120d6c257802b006e12b4253801107760e4c32d8839006207e410d861301e2026c09d81a1117200e2018c65b07260c0c14e86be801300dc32d83930022129c16080090d920eac344825b0e2219ca004c65b0726430c83e8009107212bc015876f0582004401886710d7e1a243428848806300dc1c9865b0582085400884a7007619cc1818030807712bc00883930cb620e4015907d21861dbc2568331076e03e41dd84a7007200ec3a2805f8bee0e6a026c13b0a4e068c170884880770c4c14187a080730eec00884af048619bc25384ad07ea3c5443a40378726196c41c84af00560eec00884a700720edc83e82c1009a03dc30c821d0ede0ef401b87448073196c257802b06b63f2c01c82050ace1f0475840398cb60e4c03a80390ce2182a01cc011095e12b425383bb06b63f2c03a8103072600e4015865b107200ec1b285b30e7607240358089013a184c02f808d20f201fc339808b0d6e187415b80fd00960fd2045c6c50c32022a046c5b31096060c3af83d9096e056c27385490e1d02260e48011094e01f442588b903fe348400a808880fb068483c882880731cec0a8817d069a00e203ac4a70726196c41c8279088e0d6c7e58369095e00ac1dd8011095a023419a80a100fa159c758813902621f5c10d8831068a0b4c03a8d411f420b6c0a88c5d19aa332424187be80fb0d6c7e5807c814303e444f407d866a07a41a68bb700fa1f72046c4af06b600ec32d83930056004425681c900be089416180f9011619cc18187b10d7d022e00884af094e19c43a487dc80bf0064006805e80d70e4c32d8839027604bc09b805f811601fa01dc65b072612bc0158011094e095c388866f06061b0c35f85510a92013431285e50bce13b401d805f0bb501361c9865b107212bc01583b720fa17cc07b876f009900ee25784a70022095c32d8393005600ec1ad83b70be61f5c026c2b5040900ee25684a7207a0e4c32d866f0d8615242a88011095e0c0c04686bf0cda00ec16180f907e900ee31c800304ae196c1c9803b05fa17ca01dc02b04f214fc26a40378e7602ac15f87dd21f20b3c08986ac802300dc02680110cde191c32186830ded0046087905d006e12bc05180110cd201ac060810f009a09cc01d905d006e12bc015908f072641f413a80f701d604ec2f98299050606842d9884b04010046026847f0142004401b84ad1b8502860268273053203dc1db406b809a03e41dc404d802200dc256804d01f601ac05083710f4a3f440e240a1802200dc25784ad094e417413a80c8809b12bc25684a7006e004482e80c9009a2bec07e80d304e9013625784ad094e00dc008905d0076032413a8fa10362034c1b88a9b0822071407e854b0a92013439381e3015a2be414a82fb014103267d09049043e088427b800d0b660f641fa403b802212bc06c848480234174257810f002203e4064803701b6063c13a873b0075036e08784af04ea004401b84af034e03e40648345007734846878c65054e0372008c0370076004c0698011019203f41b880d30dfa007c0da403ba0ba12bc0b98011819212bc06e84af007612bc82e80370192036c008811504ea1a9c10380230b8a038c39d834704721cac3be8c7d0dfa333a08ac4af20ba043c13a80db20ba00dc16683470f5e2a42087c4af00750046257801120ba03243e740db806e12bc06484f9018241741b5802b15361f3c79c84f28183129c0f484af0181032632d83a0806f417425784a7006e07a4060c11b00772a6c0154037806e199c33484a7095a026c060826b1e2a00ec06983710a8603f43478ffb088900ee257802b095e026c01b8667018212b40fb865b0ca600ec2c08527096a099428d40c1806e12bc015865b153600ec13a85810a4e12d418e4037895e00ac54d8036807314fc66b4037895e417406d84a704ea00e401b908f0726038407c80f70192030418180150b8a1a9c84185f8818312b406040c984ea12b40788581218e0306337867105323c541fa4037806e12bc06e4039806e12bc1dd80dc806f41742578275053e00dc2c78f410f7616b43388816806f0a7c257802b20ba036c25680c100761604293882120ce1a9434f816102d6070c01b80c902d211b4181827b0071030613a871f053e0d240788d211a82160415482ab1a1e319400f80c10ea243ba078c17d02a214fc65e40db895e12b47d080db01e2043c13684150586048406e410f81b6043c08a84ad05460faa087c10f01e2036c2568fa1095e129c1a4811702320fac32a83030d3e070c3bc879d03550466015860d10ba19cc135803b0522054c2a141179f42089c13983bb1daa0b0c30980eb01de045c1ab8f910276149c14b880909d5043e06d84ad216641642c540f181b612b459490450bad039e0a685c481b712b47d0866f095e0e8406e80db01ee015c37280c90fa1036e2568fa1047d03663d5802b03c209d2050c53907b6056a048c535041902361f58ffd15fa22d203fc65b072620e42fe87cc80631c4435586be805703c401580310052) (ReplayFast.packedGroup 6 0x2062c1fd000103063798000817f1e3400040bd903a000205dcdaf000102e61058000816f1cdc00040b39f9a0002056d0a9000102ae8258000814741cc00040a19f1e000204ecf37000102662bd8000812f165400040958b260002046c5230001022e2988000811314bc000407f8a52000203ec55f000101de29a800080e71b1c00040718afe0002037c6cb000101ae2d4800080cf169c00040638b42000202fc59f000101362cd8000808b166400040438ac6000201cc561000100d683a8000805710640638104805315f4000400b800212947c7856106023b7c238800b2111009e00081fd03d100862d983da800f15741878006803f1e9c00040158942041c06b85f4800b00f44088238800300540048005003e00043648317004242cc33c815102fa05d466d862d06950086000865b0246007c010800500721f7a000c0210156007c00081d48043000400a90ab0d4e0b6400f85bd008600142e2837f035e1e8401585671d9204741aa80990c020bcc2ab85f90d2e09c42c086ed0511007e004802b002a0004002801f015642ac86a8a9b0b8a1a9c0e480c5019a1c7c2ab81af06fe0d6416c82e706aa0a041388a970c020a24077841b0bf1007e01481b9001200ac00a8001000a21ac00f85c50d4e00842ad806b004e18042fc4021805221ac000801f0aae0054353828904e206b200fc86b001200ac00a80050d920e241b3904d07561c9404e8105020e008400f82090fe605ac02640298372002400280290d920d9c82e83ab013a160a014c0150056000400285c50d4e1c7c1bf82d91d92047430085f90b02149c014814705e61a5c3768035051100a60d2809d0345009e25b852709760fbc3e98680802b0054000802b005209d40228027026a072438480cb06b2031436f834100f901160148015000200143d085bd04ba1ddc2fc865b000a17140a7857703a210fc1a880e105ce437c14040298b921b245498067056a048c0228381028600a2022c00521561b2454987de802b417400a40299e72186a00ac02b153609d2000c009072e000400a804504ea00a2026c0730b021f1a014c00502c50056000839700be0054013839704521cec0028029059e1fd42c34029800a17dc1cc401580c6017c00083970012196c01380150f8a22dc05c4027805609d416e81c9026a08dc1ad907c802b0004013801500be196c1c980090056018c000839721aa072409a85670e3e03341ac835b20fa0a841db82c1021603d483c84b700de0134273801d032e19ac1fb83530052100c1ae406f905a14cc19f84ee809b400c6398674804f002401580630002013405580270da2002c22f404d80be0e4c32d87d10d3e040c01580010a4e12d441c8063072e06e43ee809b00de0e9c080862500e204ec2f4854f009901be004862b0cea179c1684063800200ac0f2856500be196c1c98015096a149c3e8806b0bd1017e00280e4800301bc1cb802b0f42001400083930cb6018c0f480770ace01fc02f87c101120e7c3fa82cf09e640543c54089800a07d202fc00500bd01fe2b38eef0fae026203bc39702e5018e1cb81730002018c0154001872e1e84002800080df0e5c3d0800500ee0e6a034c0090cf619e40828107018e10cc0c484690a663ef2029c60d1025011606987a5020d010e00280e70d4d010633d874915863d2a014c5710c7a1b62009c24b0017011400540058026002406c83bb008201a401486c90b5a3e9c07683ab209a3d047d8865710d20014790817f1e56176c28f8a8c800b1c5407486c91e823e9c0048171000a07cc17c862b09ae09aa020c0430156036438f8013077600a42d68fa700de1c5423a80e9069202543b7804106ee14fc0c0404381b21c7c1dd80130372010c1a485ad06ee073c020c3bb0b5a0ddc00487151f4e34e417180e902e234dc17c83368027004c05580410e5e01d40208013077641743e74041802601fc02080438c62014a020c3bb00fe09fc06c873b068a010c1a180410026046a03fc00901b200a43648f411f62195c7d383ab05aa15cc38a80e91f4e18c40f5819303223c4456e81068087004c05590570a8900ee8368ccf0cf500de2f382ac806314ac293802a804718bc6ca830c802310b424e400b8096041a004c00b095e004401b8009004603642c482d9076a0c5438083791f4e09dc0a385cc80471c042b88f390b0d002e2578037001200c426084a7091600ec01185b70b760a2421e863d04e20ec422a80b3017602dc38490d5027207a400585c5035e15e41c0885906aa151c0a7814b029208c201dc009095e084a01bc03b095e004401b85870d9209dc05f83aa806f00ec25780370022122c31e86c9071242ac0218089017a16147a081df0cc6128a01dd0ab006e12bc01d80110916010c3648009071243e42b88f030e0210f407190830912189c3268302807700dc2578011091642ac021807f056a036401d80898b0e0a1c142407f878a0a1c2c4403ba17a12bc06e80399e7208ea01bd0ab001212bc2538011064a1b241c480370d5a00e42c2827703ba1a5c1d58147079900e602183250d9215b403a904d09560e8c23340378d9212bc02184a7152601d2018c4af00550026257802b0cb600dc004821121be1e2c10280f70399002632d8393095e0eec25384ad001200c4338830301e20e4c32d830306b63f2c01581c9002a))) (q (q (ReplayFast.packedGroup 6 0x24c04d819b001e1a3c01d8cfd194e0b9471e4017815a00c4004807701160acc00b810f006701cc058402f9cee3a041ff8e50805b301c1e18e66804f026403f8062804b004c29e4023815a07a200dc0230242006c1fd8c2880473a4c73b83fd1839006e1fc81208027002400d400f801201dc018808b001e008c0138013004a026c45780f10cca355a012c0770049009e0458077001200b401880770012048c0bb4023804603242a4804d01f9008e0118031002e16cc011800900ee022c01880a9004e00b605682b2804f00240bb4023804e003c04580770012004c016819b032a026c01185df0bc632746de82e51c6900b603b80090062043c0458013001e10da013c077033e00960458009015a0acc0188017021e01cc1f0401780e601a2007c0770062048c1ff83c91aba01dc1e480310246003c00b85df1ac5005e03b809b0c5e365430480f0802b00240218066801f10045dd4007802a022403b8009002e041c08280a7000e1034211867b0cea01bc013800f0842009430a8349042e0aec04780f2801f002400740278d1e40741a7880f1c7608f46da40078122005c003808900ee009c0168033005e3f144078d34805f00240828107069e0d2c03783830cee19ec073906b07523b94157816d01ee021c017810d121d00be3478c9c805b00240828107005a01bc7e2868f0cee19ec073834b055e0a6c0b680f707060fb41d48ee5121e021c653402d80120d3c4078d38804f002403f862d0cea00ac00e401781121a3c5e2400f81c2097c1b14007801e01dc04484bf027e00540048107045a070402380d5020a27ac013806f000e19d43168016800f025c03b8089027e010c58b80af000d009e05180090cee036407982b9057a0442007c091002a0024083800f002a0024013806f0176039c06e867b020a108c14d80a701ee037a013c01500fe01dc004810503161f241a7834905ea18b40128675018e007407080d706c5003e044868f002a01fc03b804b0092033c068800f001204140c580b522020d3a007c07f001201bc33b867b020a031c0078cb4802f0d3c4078d3e802b10b400480730cf5003e00a8d5f002e35dc08e8c2f001e01dc0f48c190f92062c7988bdf00ca0db43328c2a802f00540628449179e306400784230216300a00acd5f002e0474007802d004e062c1308014804f003c00a802704c201dc0d4402d805a112401740278122009a017c6dd0e2e003c6bb84231a9e1074681402d80ba00bc08e800f0106011404040179abe0174017811d001e005c0f4802d0106011669687c9031608d47988d18805b003c0f48d7700fe017408e86db0e66041c0828d2d0f92062c6b68f3106da34646c18235082602bc7da829f05d6211c03881d70c22010c02683210faa0d2200bc00f00ee131421885e100960392007c00f002e2f0c1fd8d6c801f003c6af4021815a03e200dc07d0165006600b800f0032303c60c83f9184d006600c83c307f639fa00cce9107fa39ca00bcd7700be3622007c00f077e005c1c3801900be30bc01f805f1d4d006600b800f079e0f4200bc00f002e10d46b640178ce2002457e80ab013213c47ce8f0d1f421834007806b00ce0f9405b80431b0e1f9c61784011bd2337c65282ed0dc208a4117862f0bc633f2007c01700323e846a7800f1be6006c11a8e1e80373e846f98035022e2cb41f28ceb1b0e0bb400d87031f260084278808d0c7e32bc20785b3097e3c22010c03507ca361c7d08df3165a33ac00d87050dc6025426d8085195d003e6a7800f162e2bf4786800d049603ec22c80a0801f2c5c6a7871901320084076800f001a3c243cc85b307aa13440754017802e0066601803500320234616873d05dd006604a84d91859005e1e18127002e35dc0168719162e006404a84db194a061c5968cde805b005c1e18b170a1200b400c8d6c805b3f243e4402186361b5200bc3c30c3e0114744801700f220fc03c8ded2062416438c805719ca361c2308c8700360ecc62a4017878601147448b1701320b146e38249004201f425a855d08b2005c1ec800f001a1e62010c6b91f4237b41e58c55013213c458b803908b21574286850f1b0e3394176801b0e061c147c986e30c7e00b46558c87009e00847c8404587862c5c0228019022e04a4278808d0a0e14242f78d8719be33f47d08059049237a4176801b0e063e4c31f8159194a04243ca4129962e011400c809509b23a5204acf0b012a0faa08bc031011602dc78580958b660eb2022c1e9011600c434a4019808a025422c81170aba13f478583eb00322ae2093c3c30c3e0dd472b805f1cd1048e004838a82433a041e18c12823f0ce41938a2a82373a3c61283fb1cf90466004806a822f01f404a84ca811f01c4135826f011e3bda071c06b0116022406080e2822b1e4c1ec411380e201ac033807d0a7901ee03d82b107861f0a01ec03d036d043e5328501020904365dc8d11045e33e2085c49b18861072081cde7046a301a008c07300d5000600880008203043400040918122000207ec409000103ee1e3800081f30c7c00040f788d60002078c33b000103be0f7800081db057c00040eb89ca0002074c7bd0001039e2a6800081cb3ddc00040e382ca0002070c17b00010376254800081b71d9400040d98b9e0002069d0a1000103363c3800081970c8c00040c9a12a) (ReplayFast.packedGroup 5 0x1460e8017182600647fd8104803300a40068c29000a307400b8c130a0e195200bc3df004a0f840608f32800b003461480291532307401c801707c21784002802509fe02642ae844104c9005e0148039004d0036014800d1d26006437882b10041001600280250132030411980170a410066007802301622bf40608f0d001e12fc158400d8052330c00c800d0162003c2008fa11e1a2bf41f28de709e2030473682ed1c1e040c37084bf193d00360148cc307f61bc400780ad0019009e21c8066801b31cc79981e9001a03040c38fa9194500662008029001e00b400c81e91f9201ea00cc401005a006c0148cc301d22e9400d80990182141c27e845d0bde3aa40528c571b9e3e8401380188053002408d830500520c44612402995fa0264060806300723cca013cdf70bb20a2c02d40059e1a2bf400680c10495000e0018004804b003c0098004802f2b6c39c4015801e0092008c00101b6044a003c0130b2e02b40048031000e004400f892306f2003c2e581e88023003c03a4007926a000400781e9006a01cc00480130a7a296c79e811f024a1acc26483ff0d1e3a5a002c53d0069000e00480e28003010c01d800700e600a406684ad001e005400186290c5a197c07e834f101e0c2400280390c9201440008027048a0042002c00f00e600a4066803b002a000c31480fd0c5a0d3c09f8043095a01ac03f842d02fa0b5a001c00f00e600a40668015008600ec003801f002e01fc00180b906921ea402086bd000a00460be868f036e004466c400380e612b433c86570c66001c31c80030052005401d801f0d7600ac01c86450c92030c0f683730d0a09f2015c01700e6010c0038029019a007c256800f03d200ac21285e708d203fc1ee402b802e003c256801f00e600a406680070076005433c865700fe00ac00e809f1022088c1a781d2802f01cc25686790cae00a400a80430076001c066801f001e031403180ef03d200dc00b82d102020c7404f881106921ea401e40438076001c0398029019a007c256800f01a63d0406583950cbe3e9403580910e622b2c17f8377101e00140db4041813e18b400380730052033400f84ad082e137400e846903b500de01b8f1b08d203fa01dc0730052033400380bf1fc2027432f90ab095a003c03580bd20ba01fc01580911eda04fc3c985db003a2144020890f007632c464e8ca701ea0e9461a404180e602fc256806b00fe027482e8007005202f47b685db10a23f1417b865f008100ee4878cb118b6329c20f8ca0802322ac0aa888a800f001c0084031808602ca008c4ad0021005e2fd8f1b0a09003e004801100e6022c0048017033e)) (q (ReplayFast.packedGroup 3 0x140018017000e002c7288c8300c211f41f487291e9a0094278850b07ce180c7364007802e100c0034003801e14240014017801235ca005c00901c603d4007853d01ce002c3c882f0802700241df8119085a0bc2002c005002601b47f780090e4219e2009c00905e20014006c009001a026406080bd0f2100360078002800b002401480050c3e006c0068013183a0ffc603861f00363c2439e8c30802700fc1e18e5b00aa3a5a006c0050052004c01f83c31cb6003474b4013983a0ffc6038c31001b16cc2df84d90d1500160068c1d1852001430680ad07c2004c7994005801a30a460e8005002e304c57e800d1852) (ReplayFast.packedGroup 2 0x200d40028003009a0322002c0070012001401940078012014c01a8015000a00240038105003a3fec28380f0800f01cc0014005815a003c0048073003e000c1b08115002203fa001c00900d600040028003000e0efc00480170792004c0174007801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25252 : (runProg 6 (evenMask 217) (s25252,get4 s25252 0) p25252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h26 h44 h46 h60 h62 h64 h72 h80 h88 h90 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u58 := (R u62 (R u60 (R u26 Z2959 26) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u190 := (R (R u62 (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4352,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u90 90),Z5489,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1828,Z6842,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R (R Z7636 u44 44) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z163 u8 8),Z4911,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1096,(R (R Z5970 u16 16) u80 80),Z1096,Z1096⟩,⟨Z1987,(R (R Z7117 u64 64) u88 88),Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R Z7786 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5065 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1403,(R Z6282 u58 58),Z1403,Z1403⟩,⟨Z2219,(R (R Z7405 u16 16) u80 80),Z2219,Z2219⟩,Z3501⟩,⟨⟨Z563,Z5258,Z563,Z563⟩,⟨(R u29 Z1567 29),(R Z6574 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4483 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R Z5561 u103 103),Z984,Z984⟩,⟨Z1857,(R Z6864 u44 44),Z1857,Z1857⟩,⟨(R u60 Z2642 60),(R (R Z7675 u58 58) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z187,Z4938,Z187,Z187⟩,⟨Z1149,(R (R Z6042 u16 16) u80 80),Z1149,Z1149⟩,⟨(R u72 Z2069 72),(R Z7262 u58 58),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u127 Z3038 127),(R (R Z7826 u44 44) u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u26 Z465 26),Z5106,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u60 Z1420 60),Z6350,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2241,Z2241⟩,Z3644⟩,⟨⟨(R Z612 u80 80),(R Z5286 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1639,Z6658,Z1639,Z1639⟩,⟨Z2482,(R Z7501 u88 88),Z2482,Z2482⟩,Z4163⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,(R Z5680 u103 103),Z1001,Z1001⟩,⟨(R u109 Z1905 109),Z6948,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),(R (R Z7715 u44 44) u58 58),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4968,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),Z6106,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R (R (R Z7304 u16 16) u58 58) u80 80),Z2136,Z2136⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z509 u90 90),Z5151,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1447,Z6418,Z1447,Z1447⟩,⟨(R Z2294 u124 124),(R (R Z7440 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3811⟩,⟨⟨Z714,Z5368,Z714,Z714⟩,⟨Z1723,(R (R Z6787 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z7533,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4627 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z5733,Z1030,Z1030⟩,⟨Z1963,(R (R Z7069 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u120 Z2868 120),(R Z7750 u44 44),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z300,Z5014,Z300,Z300⟩,⟨(R Z1304 u90 90),Z6182,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2180,(R Z7374 u58 58),Z2180,Z2180⟩,Z3355⟩,⟨⟨Z542,Z5212,Z542,Z542⟩,⟨(R u93 Z1490 93),Z6494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z4058⟩,⟨⟨Z830,Z5445,Z830,Z830⟩,⟨Z1770,(R Z6815 u58 58),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z7585 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z953,Z5527,Z953,Z953⟩,⟨Z1837,Z6848,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4916,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1111,Z5986,Z1111,Z1111⟩,⟨(R Z2001 u167 167),(R Z7169 u64 64),(R Z2001 u167 167),(R Z2001 u167 167)⟩,⟨(R Z2942 u125 125),(R Z7798 u44 44),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z406,Z5074,Z406,Z406⟩,⟨Z1408,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1408,Z1408⟩,⟨Z2224,(R (R Z7409 u16 16) u80 80),Z2224,Z2224⟩,Z3545⟩,⟨⟨Z568,Z5262,Z568,Z568⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6590 u58 58),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4514,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5654,Z989,Z989⟩,⟨Z1861,(R Z6873 u64 64),Z1861,Z1861⟩,⟨(R u120 Z2666 120),(R (R Z7685 u58 58) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4945,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z6058,Z1155,Z1155⟩,⟨(R u120 Z2073 120),(R Z7271 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z3044 127),(R Z7842 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u26 Z478 26),Z5128,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1424 26),Z6365,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2273,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z2273,Z2273⟩,Z3689⟩,⟨⟨(R Z617 u80 80),Z5298,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6682,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),(R Z7508 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5693,Z1005,Z1005⟩,⟨Z1924,(R Z6971 u88 88),Z1924,Z1924⟩,⟨(R u120 Z2776 120),Z7733,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4973,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1202,(R Z6122 u88 88),Z1202,Z1202⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7309,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z513,Z5160,Z513,Z513⟩,⟨(R (R Z1462 u90 90) u124 124),Z6434,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3818⟩,⟨⟨(R Z720 u80 80),Z5376,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1737,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R (R Z7549 u44 44) u58 58),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4632 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),(R Z5763 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1969,(R (R Z7078 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2874 120),(R Z7762 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u72 Z328 72),Z5023,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R (R (R u26 Z1330 26) u30 30) u58 58) u154 154),(R Z6206 u44 44),(R (R (R (R u26 Z1330 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1330 26) u30 30) u58 58) u154 154)⟩,⟨Z2185,(R (R Z7382 u44 44) u64 64),Z2185,Z2185⟩,Z3375⟩,⟨⟨Z546,Z5217,Z546,Z546⟩,⟨(R u93 Z1496 93),(R Z6521 u58 58),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z4078⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z6822 u44 44) u88 88),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z7607,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5542,Z967,Z967⟩,⟨Z1848,(R Z6853 u58 58),Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R (R Z7653 u44 44) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z175,Z4925,Z175,Z175⟩,⟨Z1139,Z6006,Z1139,Z1139⟩,⟨Z2035,(R (R Z7191 u16 16) u80 80),Z2035,Z2035⟩,⟨(R (R Z2996 u90 90) u124 124),Z7803,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5083,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z6318 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2231,(R (R Z7413 u16 16) u80 80),Z2231,Z2231⟩,Z3551⟩,⟨⟨Z594,Z5270,Z594,Z594⟩,⟨(R u93 Z1593 93),Z6606,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7489 u88 88),(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4523 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R Z5664 u103 103),Z993,Z993⟩,⟨Z1866,(R (R Z6882 u58 58) u64 64),Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z7691,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4954,Z244,Z244⟩,⟨Z1167,(R Z6074 u44 44),Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z7280 u58 58),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z492,Z5138,Z492,Z492⟩,⟨(R u60 (R u26 Z1428 26) 60),Z6382,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨Z2281,(R (R (R (R Z7431 u16 16) u58 58) u80 80) u88 88),Z2281,Z2281⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5322,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z7516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4590 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z5711,Z1009,Z1009⟩,⟨Z1943,(R Z6994 u44 44),Z1943,Z1943⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z7740 u64 64),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u72 Z286 72),Z4997,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6142 u44 44),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2170,Z7314,Z2170,Z2170⟩,Z3318⟩,⟨⟨Z522,Z5173,Z522,Z522⟩,⟨(R u29 Z1473 29),(R Z6458 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3825⟩,⟨⟨(R (R Z747 u16 16) u143 143),Z5398,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨Z1756,(R Z6803 u58 58),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7558 u58 58),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4674,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5796,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z7084,Z1974,Z1974⟩,⟨(R u120 Z2883 120),Z7770,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u72 Z334 72),Z5037,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1382 u155 155),Z6238,(R Z1382 u155 155),(R Z1382 u155 155)⟩,⟨Z2189,(R Z7397 u64 64),Z2189,Z2189⟩,Z3427⟩,⟨⟨Z551,(R Z5227 u103 103),Z551,Z551⟩,⟨(R u93 Z1534 93),(R Z6542 u44 44),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z7465 u16 16) u58 58) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z4092 u103 103)⟩,⟨⟨(R u26 Z894 26),Z5468,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1815,Z6829,Z1815,Z1815⟩,⟨Z2574,(R (R Z7617 u44 44) u64 64),Z2574,Z2574⟩,Z4333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4402,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5553,Z971,Z971⟩,⟨Z1853,Z6858,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R Z7668 u44 44) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z181,Z4930,Z181,Z181⟩,⟨(R Z1144 u88 88),(R Z6026 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z7206,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u60 Z3003 60),(R Z7818 u44 44),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z452 65),Z5095,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1416 26),(R (R Z6334 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2237,(R (R Z7418 u16 16) u80 80),Z2237,Z2237⟩,Z3635⟩,⟨⟨Z605,Z5278,Z605,Z605⟩,⟨(R (R (R Z1628 u30 30) u64 64) u160 160),(R Z6626 u64 64),(R (R (R Z1628 u30 30) u64 64) u160 160),(R (R (R Z1628 u30 30) u64 64) u160 160)⟩,⟨Z2472,Z7495,Z2472,Z2472⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R Z5672 u103 103),Z997,Z997⟩,⟨Z1870,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1870,Z1870⟩,⟨Z2734,Z7699,Z2734,Z2734⟩⟩,⟨⟨Z265,Z4959,Z265,Z265⟩,⟨Z1190,(R Z6090 u58 58),Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3246 127)⟩,⟨⟨Z503,Z5143,Z503,Z503⟩,⟨(R u60 Z1432 60),(R Z6398 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2290,(R (R Z7436 u16 16) u80 80),Z2290,Z2290⟩,Z3794⟩,⟨⟨Z671,Z5335,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7524 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4599,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5720,Z1023,Z1023⟩,⟨Z1951,(R Z7030 u64 64),Z1951,Z1951⟩,⟨(R u120 Z2820 120),(R Z7745 u58 58),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z290,Z5005,Z290,Z290⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z6158 u58 58),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2176,(R Z7350 u58 58),Z2176,Z2176⟩,Z3328⟩,⟨⟨Z536,(R Z5200 u103 103),Z536,Z536⟩,⟨(R u93 Z1485 93),(R Z6474 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3931⟩,⟨⟨(R Z771 u80 80),(R Z5423 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,Z6810,Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z7572 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4906,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z5954,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1982,Z7091,Z1982,Z1982⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7776 u44 44),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u72 Z386 72),Z5061,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1396,Z6258,Z1396,Z1396⟩,⟨(R (R Z2211 u44 44) u171 171),(R (R Z7401 u16 16) u80 80),(R (R Z2211 u44 44) u171 171),(R (R Z2211 u44 44) u171 171)⟩,Z3495⟩,⟨⟨Z559,Z5248,Z559,Z559⟩,⟨(R u29 Z1555 29),(R Z6557 u58 58),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),(R (R (R (R Z7471 u16 16) u44 44) u58 58) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z4103⟩,⟨⟨Z925,Z5476,Z925,Z925⟩,⟨Z1821,Z6834,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R Z7624 u58 58),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4340 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4374,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z934 u90 90),Z5494,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1830,Z6843,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z7637 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4912,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1101,Z5974,Z1101,Z1101⟩,⟨Z1996,(R Z7136 u64 64),Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z7794 u58 58),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5066,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1404,(R (R Z6294 u16 16) u80 80),Z1404,Z1404⟩,⟨Z2220,(R (R Z7406 u16 16) u80 80),Z2220,Z2220⟩,Z3503⟩,⟨⟨Z564,Z5259,Z564,Z564⟩,⟨(R u93 Z1580 93),Z6578,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R (R Z7479 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4484 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5567,Z985,Z985⟩,⟨Z1858,(R (R Z6866 u44 44) u58 58),Z1858,Z1858⟩,⟨(R u60 Z2648 60),(R (R Z7677 u64 64) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z191,Z4940,Z191,Z191⟩,⟨Z1152,Z6046,Z1152,Z1152⟩,⟨(R u120 Z2070 120),(R Z7264 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3041,(R (R Z7829 u44 44) u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u26 Z471 26),(R Z5107 u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1421,(R Z6354 u88 88),Z1421,Z1421⟩,⟨Z2269,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2269,Z2269⟩,Z3645⟩,⟨⟨(R Z613 u80 80),(R Z5287 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1645,(R Z6662 u58 58),Z1645,Z1645⟩,⟨(R Z2483 u80 80),(R Z7503 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4558 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R Z5681 u103 103),Z1002,Z1002⟩,⟨(R u109 Z1906 109),Z6950,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),(R Z7720 u58 58),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z273 u8 8),Z4970,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1197 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z510 u90 90),Z5152,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1456,(R Z6422 u44 44),Z1456,Z1456⟩,⟨(R u45 Z2302 45),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3813⟩,⟨⟨Z717,Z5373,Z717,Z717⟩,⟨Z1725,(R (R Z6788 u16 16) u80 80),Z1725,Z1725⟩,⟨(R u113 Z2514 113),Z7537,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4628 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z5738,Z1031,Z1031⟩,⟨Z1966,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1966,Z1966⟩,⟨(R u120 Z2869 120),(R (R Z7751 u44 44) u58 58),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z320,Z5016,Z320,Z320⟩,⟨(R u26 Z1310 26),Z6194,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2182,(R Z7376 u64 64),Z2182,Z2182⟩,Z3357⟩,⟨⟨Z543,Z5213,Z543,Z543⟩,⟨(R u93 Z1491 93),Z6498,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z4062⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5448,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1788,(R Z6817 u64 64),Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z7586,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z5532,Z959,Z959⟩,⟨Z1845,(R Z6849 u44 44),Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R (R Z7645 u44 44) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4921,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1114,Z5990,Z1114,Z1114⟩,⟨Z2030,(R (R Z7188 u16 16) u80 80),Z2030,Z2030⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7799 u44 44),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z5078,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R (R Z6306 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2225,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2225,Z2225⟩,Z3546⟩,⟨⟨Z579,Z5263,Z579,Z579⟩,⟨(R u93 Z1590 93),Z6594,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u176 176),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u176 176),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u176 176)⟩,Z4134⟩⟩,⟨⟨⟨Z35,Z4518,Z35,Z35⟩,⟨Z990,(R Z5655 u103 103),Z990,Z990⟩,⟨Z1862,Z6874,Z1862,Z1862⟩,⟨(R u120 Z2667 120),(R (R (R Z7686 u58 58) u64 64) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4946,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,Z6062,Z1158,Z1158⟩,⟨(R u72 Z2074 72),(R Z7273 u44 44),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3049 u124 124),(R Z7843 u58 58),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u26 Z479 26),Z5129,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1425 26),Z6366,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2275,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2275,Z2275⟩,Z3690⟩,⟨⟨Z618,Z5313,Z618,Z618⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6686 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),(R (R Z7509 u58 58) u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z5708,Z1006,Z1006⟩,⟨Z1936,(R (R Z6975 u44 44) u88 88),Z1936,Z1936⟩,⟨(R Z2785 u126 126),(R Z7734 u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z281,Z4974,Z281,Z281⟩,⟨Z1203,Z6130,Z1203,Z1203⟩,⟨Z2164,Z7310,Z2164,Z2164⟩,(R u127 Z3300 127)⟩,⟨⟨Z517,(R Z5166 u103 103),Z517,Z517⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6438 u58 58),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2314 109),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3820⟩,⟨⟨(R Z721 u80 80),Z5377,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1749,Z6795,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5774,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1971,(R (R (R Z7079 u16 16) u58 58) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2877 120),(R (R Z7767 u58 58) u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z329 72),Z5024,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1360,Z6210,Z1360,Z1360⟩,⟨Z2186,Z7383,Z2186,Z2186⟩,Z3385⟩,⟨⟨Z547,Z5223,Z547,Z547⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6530 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2381 u126 126),(R (R Z7462 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z4082⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5464,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R Z6823 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7612 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4390 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R Z5543 u103 103),Z968,Z968⟩,⟨Z1849,(R Z6855 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R (R Z7660 u44 44) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4926,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1140,Z6010,Z1140,Z1140⟩,⟨Z2041,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2041,Z2041⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7807 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z5088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1413,Z1413⟩,⟨Z2232,(R (R Z7414 u16 16) u80 80),Z2232,Z2232⟩,Z3613⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6610,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2466,Z7490,Z2466,Z2466⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4524 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z994,Z5665,Z994,Z994⟩,⟨Z1867,Z6887,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z7692,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4955,Z247,Z247⟩,⟨(R Z1169 u151 151),Z6078,(R Z1169 u151 151),(R Z1169 u151 151)⟩,⟨Z2107,(R Z7282 u64 64),Z2107,Z2107⟩,(R (R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z496,Z5139,Z496,Z496⟩,⟨(R u60 (R u26 Z1429 26) 60),Z6386,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨Z2283,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2283,Z2283⟩,Z3765⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5330,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6780 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z7517,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4195⟩⟩,⟨⟨⟨Z87,(R Z4592 u103 103),Z87,Z87⟩,⟨Z1017,Z5712,Z1017,Z1017⟩,⟨(R (R Z1945 u46 46) u166 166),(R Z7009 u44 44),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7741 u44 44),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u72 Z287 72),Z5002,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6146,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2171,Z7316,Z2171,Z2171⟩,Z3319⟩,⟨⟨Z528,Z5178,Z528,Z528⟩,⟨(R u29 Z1477 29),(R Z6462 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3854⟩,⟨⟨(R (R Z748 u16 16) u143 143),Z5403,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨Z1758,(R Z6805 u64 64),Z1758,Z1758⟩,⟨(R u49 Z2525 49),(R (R Z7565 u58 58) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z5797,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z7085,Z1975,Z1975⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7771,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z5042,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1383 u155 155),Z6242,(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨Z2204,(R (R Z7398 u16 16) u80 80),Z2204,Z2204⟩,Z3488⟩,⟨⟨Z555,Z5228,Z555,Z555⟩,⟨(R (R Z1552 u90 90) u126 126),Z6546,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u45 Z2386 45),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z4094⟩,⟨⟨Z906,(R Z5473 u103 103),Z906,Z906⟩,⟨(R Z1817 u103 103),Z6830,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z7618,Z2575,Z2575⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4403,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z5554,Z979,Z979⟩,⟨Z1854,(R Z6860 u58 58),Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R (R (R Z7670 u44 44) u58 58) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4931,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1145 u88 88),Z6030,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7245 u58 58),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z3008 60),(R Z7819 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z455,Z5096,Z455,Z455⟩,⟨(R u60 (R u26 Z1417 26) 60),(R (R (R Z6337 u16 16) u58 58) u80 80),(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,⟨Z2238,(R (R Z7419 u16 16) u80 80),Z2238,Z2238⟩,Z3639⟩,⟨⟨Z606,Z5279,Z606,Z606⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u64 64) u160 160),(R Z6630 u44 44),(R (R (R (R Z1629 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2473,Z7497,Z2473,Z2473⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4535,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,Z5673,Z998,Z998⟩,⟨Z1871,(R (R Z6937 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u62 Z2742 62),(R Z7702 u58 58),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z266,Z4960,Z266,Z266⟩,⟨Z1193,Z6094,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z506 u90 90),Z5148,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u60 Z1433 60),(R Z6402 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2291 u124 124),(R (R (R Z7437 u16 16) u44 44) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3799⟩,⟨⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z5352,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z7525,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,(R Z5725 u103 103),Z1024,Z1024⟩,⟨Z1956,(R Z7050 u58 58),Z1956,Z1956⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7747 u64 64),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z291,Z5006,Z291,Z291⟩,⟨(R u29 (R u26 Z1261 26) 29),(R Z6166 u64 64),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2177,(R Z7352 u64 64),Z2177,Z2177⟩,Z3351⟩,⟨⟨Z537,Z5202,Z537,Z537⟩,⟨(R u93 Z1486 93),(R Z6478 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z4050⟩,⟨⟨(R Z772 u80 80),Z5425,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1762,(R Z6811 u44 44),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R (R Z7575 u58 58) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4280⟩⟩,⟨⟨⟨Z141,Z4907,Z141,Z141⟩,⟨(R u93 Z1088 93),Z5958,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1983,(R Z7092 u58 58),Z1983,Z1983⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7779 u44 44) u58 58),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u72 Z392 72),Z5062,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1400,Z6262,Z1400,Z1400⟩,⟨(R (R Z2212 u44 44) u171 171),(R (R Z7402 u16 16) u80 80),(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,Z3496⟩,⟨⟨Z560,Z5249,Z560,Z560⟩,⟨(R u29 Z1556 29),(R Z6558 u58 58),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z4104⟩,⟨⟨(R Z930 u90 90),(R Z5482 u103 103),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1822,Z6839,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R Z7629 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4349⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z5522,Z936,Z936⟩,⟨Z1831,(R Z6845 u58 58),Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z7638 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,(R Z4913 u103 103),Z165,Z165⟩,⟨Z1107,Z5978,Z1107,Z1107⟩,⟨(R Z1998 u167 167),(R Z7152 u44 44),(R Z1998 u167 167),(R Z1998 u167 167)⟩,⟨(R u113 Z2934 113),(R (R Z7795 u58 58) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5067,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1406,(R (R Z6298 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2222,(R (R Z7407 u16 16) u80 80),Z2222,Z2222⟩,Z3505⟩,⟨⟨Z565,(R Z5260 u103 103),Z565,Z565⟩,⟨(R u93 Z1581 93),Z6582,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z5572,Z986,Z986⟩,⟨Z1859,(R (R Z6868 u44 44) u64 64),Z1859,Z1859⟩,⟨(R Z2651 u56 56),(R (R Z7679 u58 58) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4941,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,Z6050,Z1153,Z1153⟩,⟨(R u72 Z2071 72),Z7267,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u127 Z3042 127),(R (R (R Z7831 u44 44) u58 58) u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z472,Z5109,Z472,Z472⟩,⟨(R u60 Z1422 60),Z6358,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2270,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2270,Z2270⟩,Z3649⟩,⟨⟨(R Z614 u80 80),Z5292,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6670 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z7505 u44 44) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4560 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R Z5682 u103 103),Z1003,Z1003⟩,⟨(R u109 Z1917 109),(R Z6952 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2772 120),(R Z7724 u58 58),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4971 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1198 u88 88),Z6114,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2158 u44 44) u46 46) u170 170),Z7307,(R (R (R Z2158 u44 44) u46 46) u170 170),(R (R (R Z2158 u44 44) u46 46) u170 170)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z511 u90 90),(R Z5157 u103 103),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1460 u90 90),Z6426,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2303 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3816⟩,⟨⟨(R Z718 u80 80),(R Z5374 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1735,(R (R (R Z6790 u16 16) u58 58) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z7546 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4630 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,(R Z5753 u103 103),Z1035,Z1035⟩,⟨Z1967,(R (R Z7071 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2871 120),(R (R Z7753 u44 44) u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z5021 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1321 26),Z6198,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2183,(R Z7378 u44 44),Z2183,Z2183⟩,Z3359⟩,⟨⟨Z544,(R Z5214 u103 103),Z544,Z544⟩,⟨(R u93 Z1493 93),Z6514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z4066⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R Z6818 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z7590 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z5533,Z960,Z960⟩,⟨Z1846,Z6850,Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R (R Z7649 u58 58) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4922,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1119 u30 30) u150 150),Z5994,(R (R Z1119 u30 30) u150 150),(R (R Z1119 u30 30) u150 150)⟩,⟨Z2031,(R (R Z7189 u16 16) u80 80),Z2031,Z2031⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7800 u44 44) u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5080 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R (R Z6310 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2229,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2229,Z2229⟩,Z3547⟩,⟨⟨(R (R (R Z590 u16 16) u44 44) u140 140),Z5268,(R (R (R Z590 u16 16) u44 44) u140 140),(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨(R u93 Z1591 93),(R Z6598 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R Z7486 u16 16) u58 58) u80 80),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4520,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,Z5658,Z991,Z991⟩,⟨Z1864,(R Z6875 u58 58),Z1864,Z1864⟩,⟨(R u120 Z2673 120),Z7688,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4947,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z6066,Z1160,Z1160⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z7275 u44 44) u58 58),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u60 Z3061 60),(R Z7849 u58 58),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z486,(R Z5130 u103 103),Z486,Z486⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z6374 u44 44),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨Z2277,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2277,Z2277⟩,Z3691⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5318,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6690 u58 58),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,(R Z5709 u103 103),Z1007,Z1007⟩,⟨Z1937,(R (R Z6979 u58 58) u88 88),Z1937,Z1937⟩,⟨Z2787,Z7735,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z284 72),Z4991,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1206,Z6134,Z1206,Z1206⟩,⟨Z2165,Z7311,Z2165,Z2165⟩,(R u120 Z3310 120)⟩,⟨⟨Z518,(R Z5167 u103 103),Z518,Z518⟩,⟨(R Z1464 u124 124),Z6442,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3821⟩,⟨⟨Z722,Z5385,Z722,Z722⟩,⟨Z1753,(R Z6799 u44 44),Z1753,Z1753⟩,⟨(R u113 Z2519 113),(R Z7554 u58 58),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4655,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),(R Z5790 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1972,Z7082,Z1972,Z1972⟩,⟨(R u120 Z2878 120),(R Z7768 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z5030 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1380,Z6218,Z1380,Z1380⟩,⟨Z2187,(R Z7387 u64 64),Z2187,Z2187⟩,Z3390⟩,⟨⟨Z548,Z5225,Z548,Z548⟩,⟨(R u93 Z1528 93),Z6534,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R (R Z7463 u16 16) u80 80),Z2382,Z2382⟩,Z4084⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z6826 u58 58) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R Z7613 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5546,Z969,Z969⟩,⟨Z1850,(R Z6856 u44 44),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z7664 u58 58) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4928,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1142 u88 88),Z6014,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z7197 u16 16) u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7809 u58 58),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z5093,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1414 26),(R (R Z6326 u16 16) u80 80),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2235,(R (R Z7415 u16 16) u80 80),Z2235,Z2235⟩,Z3632⟩,⟨⟨Z600,Z5272,Z600,Z600⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6614,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2467,Z7492,Z2467,Z2467⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4526,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z5666,Z995,Z995⟩,⟨Z1868,(R Z6914 u58 58),Z1868,Z1868⟩,⟨(R u113 Z2719 113),(R Z7694 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z256,Z4957,Z256,Z256⟩,⟨(R Z1172 u151 151),Z6082,(R Z1172 u151 151),(R Z1172 u151 151)⟩,⟨(R u109 Z2110 109),(R Z7284 u58 58),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3242 127)⟩,⟨⟨Z498,(R Z5140 u103 103),Z498,Z498⟩,⟨Z1430,(R Z6390 u58 58),Z1430,Z1430⟩,⟨Z2286,(R (R Z7434 u16 16) u80 80),Z2286,Z2286⟩,Z3774⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5331,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7519 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4196⟩⟩,⟨⟨⟨Z88,Z4595,Z88,Z88⟩,⟨Z1018,(R Z5717 u103 103),Z1018,Z1018⟩,⟨(R (R Z1948 u46 46) u166 166),(R Z7017 u44 44),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨(R u120 Z2817 120),Z7742,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z288 72),Z5003,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6150,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2174,Z7344,Z2174,Z2174⟩,Z3320⟩,⟨⟨Z531,Z5196,Z531,Z531⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u61 61) u157 157),(R (R Z6466 u44 44) u88 88),(R (R (R (R u29 Z1483 29) u30 30) u61 61) u157 157),(R (R (R (R u29 Z1483 29) u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2321 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3866⟩,⟨⟨(R Z750 u143 143),Z5421,(R Z750 u143 143),(R Z750 u143 143)⟩,⟨Z1759,(R Z6806 u88 88),Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R Z7567 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R Z5823 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,Z7086,Z1976,Z1976⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7773 u58 58),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u72 Z380 72),Z5057,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1394,(R Z6246 u88 88),Z1394,Z1394⟩,⟨Z2205,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2205,Z2205⟩,Z3489⟩,⟨⟨Z556,Z5229,Z556,Z556⟩,⟨Z1553,Z6550,Z1553,Z1553⟩,⟨(R u45 Z2393 45),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z4095⟩,⟨⟨Z921,Z5474,Z921,Z921⟩,⟨Z1818,Z6831,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z7620 u58 58),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4404,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5559 u103 103),Z980,Z980⟩,⟨Z1855,(R Z6862 u64 64),Z1855,Z1855⟩,⟨Z2626,(R (R (R Z7672 u44 44) u64 64) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z185 72),Z4932,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1147 u88 88),Z6034,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2067,(R Z7254 u58 58),Z2067,Z2067⟩,⟨(R u60 Z3009 60),(R (R Z7820 u44 44) u58 58),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z459,Z5097,Z459,Z459⟩,⟨Z1418,(R (R (R Z6338 u16 16) u58 58) u80 80),Z1418,Z1418⟩,⟨Z2239,(R (R (R Z7420 u16 16) u58 58) u80 80),Z2239,Z2239⟩,Z3641⟩,⟨⟨Z607,Z5280,Z607,Z607⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z6638 u44 44),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2475,(R Z7498 u58 58),Z2475,Z2475⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z5674,Z999,Z999⟩,⟨(R u45 Z1873 45),(R (R Z6940 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u62 Z2754 62),(R Z7709 u58 58),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z267,Z4961,Z267,Z267⟩,⟨Z1194,(R Z6098 u64 64),Z1194,Z1194⟩,⟨(R u109 Z2128 109),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z507,(R Z5149 u103 103),Z507,Z507⟩,⟨Z1444,Z6410,Z1444,Z1444⟩,⟨(R Z2292 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3800⟩,⟨⟨(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),Z5353,(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6785 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7528 u58 58),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4604,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5726 u103 103),Z1025,Z1025⟩,⟨Z1957,Z7057,Z1957,Z1957⟩,⟨(R u127 Z2831 127),(R Z7748 u44 44),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z293,Z5007,Z293,Z293⟩,⟨(R u93 Z1292 93),Z6170,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R Z7359 u58 58),Z2178,Z2178⟩,Z3352⟩,⟨⟨Z539,Z5203,Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R Z6482 u58 58) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7455 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z4052⟩,⟨⟨(R Z773 u80 80),Z5426,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1763,Z6812,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z4282 u103 103)⟩⟩,⟨⟨⟨Z161,Z4909,Z161,Z161⟩,⟨Z1091,Z5962,Z1091,Z1091⟩,⟨Z1984,Z7096,Z1984,Z1984⟩,⟨Z2893,(R (R Z7781 u44 44) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5063,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1401,Z6270,Z1401,Z1401⟩,⟨Z2217,(R (R Z7403 u16 16) u80 80),Z2217,Z2217⟩,Z3498⟩,⟨⟨Z561,(R Z5250 u103 103),Z561,Z561⟩,⟨(R u29 Z1564 29),(R Z6566 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z4122⟩,⟨⟨(R Z931 u90 90),(R Z5483 u103 103),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1824,Z6840,Z1824,Z1824⟩,⟨(R u49 Z2586 49),(R Z7630 u58 58),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4382,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R Z5524 u103 103),Z941,Z941⟩,⟨Z1834,(R Z6847 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R (R Z7640 u58 58) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z166 u8 8),Z4915,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1108,(R Z5982 u88 88),Z1108,Z1108⟩,⟨(R Z1999 u167 167),(R Z7153 u44 44),(R Z1999 u167 167),(R Z1999 u167 167)⟩,⟨(R u113 Z2939 113),(R Z7797 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5068,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1407,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1407,Z1407⟩,⟨Z2223,(R (R (R Z7408 u16 16) u58 58) u80 80),Z2223,Z2223⟩,Z3506⟩,⟨⟨Z567,Z5261,Z567,Z567⟩,⟨(R u93 Z1582 93),Z6586,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R (R Z7481 u16 16) u80 80),Z2435,Z2435⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z5653,Z988,Z988⟩,⟨Z1860,Z6869,Z1860,Z1860⟩,⟨(R u120 Z2661 120),(R (R Z7684 u64 64) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4942,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R Z6054 u88 88),Z1154,Z1154⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z7269 u58 58),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u127 Z3043 127),(R Z7836 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u26 Z475 26),Z5110,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u60 Z1423 60),Z6362,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2272,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2272,Z2272⟩,Z3651⟩,⟨⟨(R Z616 u80 80),Z5293,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1654 u88 88),Z6674,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2485 u80 80),(R Z7506 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5688,Z1004,Z1004⟩,⟨(R Z1920 u103 103),(R Z6956 u58 58),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2773 120),(R (R Z7731 u58 58) u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4972,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1199 u88 88),Z6118,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z7308 u88 88),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z512,Z5159,Z512,Z512⟩,⟨(R (R Z1461 u90 90) u124 124),Z6430,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u61 61) u173 173),(R (R Z7444 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u61 61) u173 173),(R (R (R (R u45 Z2312 45) u46 46) u61 61) u173 173)⟩,Z3817⟩,⟨⟨(R Z719 u80 80),Z5375,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1736,(R (R Z6791 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z7547 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4631 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R Z5762 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1968,(R (R Z7073 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2872 120),(R Z7758 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z325 u8 8),Z5022,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R (R (R u26 Z1329 26) u30 30) u58 58) u154 154),Z6202,(R (R (R (R u26 Z1329 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1329 26) u30 30) u58 58) u154 154)⟩,⟨Z2184,(R (R Z7380 u44 44) u58 58),Z2184,Z2184⟩,Z3373⟩,⟨⟨Z545,Z5215,Z545,Z545⟩,⟨(R u93 Z1494 93),Z6518,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z4074⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5455,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,(R Z6821 u88 88),Z1791,Z1791⟩,⟨(R u113 Z2554 113),(R Z7596 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4387,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z5537,Z962,Z962⟩,⟨Z1847,Z6851,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4923,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1120 u30 30) u150 150),Z5998,(R (R Z1120 u30 30) u150 150),(R (R Z1120 u30 30) u150 150)⟩,⟨Z2032,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2032,Z2032⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7802 u44 44) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z5081,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z6314 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2230,(R (R Z7412 u16 16) u80 80),Z2230,Z2230⟩,Z3550⟩,⟨⟨Z593,(R Z5269 u103 103),Z593,Z593⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6602 u44 44),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4522 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,Z5663,Z992,Z992⟩,⟨Z1865,(R Z6877 u64 64),Z1865,Z1865⟩,⟨(R Z2678 u124 124),Z7689,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4952,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,Z6070,Z1165,Z1165⟩,⟨(R u120 (R u72 Z2076 72) 120),Z7278,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z489,Z5133,Z489,Z489⟩,⟨(R u26 Z1427 26),Z6378,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2279,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2279,Z2279⟩,Z3706⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5319 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z7513,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,Z5710,Z1008,Z1008⟩,⟨Z1940,Z6987,Z1940,Z1940⟩,⟨(R Z2810 u56 56),(R Z7738 u58 58),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4994 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1212,Z6138,Z1212,Z1212⟩,⟨Z2166,(R Z7313 u44 44),Z2166,Z2166⟩,Z3317⟩,⟨⟨Z519,Z5172,Z519,Z519⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6454 u88 88),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3823⟩,⟨⟨(R (R Z746 u16 16) u143 143),(R Z5392 u103 103),(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z7556 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),(R Z5791 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1973,(R Z7083 u88 88),Z1973,Z1973⟩,⟨(R u120 Z2880 120),(R Z7769 u44 44),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u72 Z332 72),(R Z5031 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1381 u155 155),(R (R Z6234 u16 16) u80 80),(R Z1381 u155 155),(R Z1381 u155 155)⟩,⟨Z2188,(R Z7392 u58 58),Z2188,Z2188⟩,Z3422⟩,⟨⟨Z550,Z5226,Z550,Z550⟩,⟨(R u93 Z1529 93),Z6538,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z4088⟩,⟨⟨Z883,Z5466,Z883,Z883⟩,⟨(R Z1814 u103 103),(R (R Z6828 u64 64) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7615 u44 44) u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4398,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z5551 u103 103),Z970,Z970⟩,⟨Z1852,Z6857,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z7667 u44 44) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4929 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1143 u88 88),Z6022,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R (R Z7199 u16 16) u58 58) u80 80),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2999,(R (R Z7816 u58 58) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),(R Z5094 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1415 26),(R (R Z6330 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2236,(R (R Z7417 u16 16) u80 80),Z2236,Z2236⟩,Z3633⟩,⟨⟨Z601,(R Z5277 u103 103),Z601,Z601⟩,⟨Z1606,(R Z6618 u58 58),Z1606,Z1606⟩,⟨Z2469,(R Z7494 u44 44),Z2469,Z2469⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4533,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,Z5667,Z996,Z996⟩,⟨Z1869,(R (R Z6932 u16 16) u80 80),Z1869,Z1869⟩,⟨(R Z2731 u125 125),Z7697,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z257,(R Z4958 u103 103),Z257,Z257⟩,⟨Z1186,Z6086,Z1186,Z1186⟩,⟨(R u109 Z2116 109),(R (R Z7291 u58 58) u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3243 127)⟩,⟨⟨Z500,Z5142,Z500,Z500⟩,⟨(R u60 Z1431 60),Z6394,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2289 u124 124),(R (R Z7435 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5332 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z7522,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5719,Z1019,Z1019⟩,⟨(R (R Z1949 u46 46) u166 166),(R Z7026 u64 64),(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7743,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u72 Z289 72),(R Z5004 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1254,Z6154,Z1254,Z1254⟩,⟨Z2175,(R Z7346 u44 44),Z2175,Z2175⟩,Z3327⟩,⟨⟨Z535,Z5198,Z535,Z535⟩,⟨(R u93 Z1484 93),(R Z6470 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3868⟩,⟨⟨Z767,Z5422,Z767,Z767⟩,⟨Z1760,Z6807,Z1760,Z1760⟩,⟨(R u49 Z2528 49),(R Z7570 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4904,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5838,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1981,Z7089,Z1981,Z1981⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7775 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u72 Z383 72),Z5058,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1395,Z6254,Z1395,Z1395⟩,⟨Z2209,(R (R Z7400 u16 16) u80 80),Z2209,Z2209⟩,Z3491⟩,⟨⟨Z557,Z5230,Z557,Z557⟩,⟨(R u29 Z1554 29),Z6554,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z4102⟩,⟨⟨Z922,Z5475,Z922,Z922⟩,⟨Z1819,Z6833,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z7622 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z4338 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5560 u103 103),Z983,Z983⟩,⟨Z1856,(R Z6863 u44 44),Z1856,Z1856⟩,⟨Z2628,(R Z7673 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z186 72),Z4937,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1148,Z6038,Z1148,Z1148⟩,⟨(R u120 Z2068 120),(R Z7256 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u127 Z3037 127),(R (R Z7822 u44 44) u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z460,Z5105,Z460,Z460⟩,⟨Z1419,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1419,Z1419⟩,⟨Z2240,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3642⟩,⟨⟨Z611,(R Z5285 u103 103),Z611,Z611⟩,⟨(R (R (R (R Z1632 u16 16) u30 30) u64 64) u160 160),Z6654,(R (R (R (R Z1632 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2478,(R Z7500 u64 64),Z2478,Z2478⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4554,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,Z5675,Z1000,Z1000⟩,⟨(R u45 Z1886 45),(R (R Z6941 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2757 u56 56),(R Z7712 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4967,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1195 u88 88),Z6102,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,(R (R Z7302 u16 16) u80 80),Z2133,Z2133⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z508 u90 90),Z5150,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1445,Z6414,Z1445,Z1445⟩,⟨(R Z2293 u124 124),(R (R Z7439 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3810⟩,⟨⟨(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),Z5358,(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1712,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z7532 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4624 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R Z5727 u103 103),Z1029,Z1029⟩,⟨Z1962,(R (R Z7068 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u120 Z2867 120),(R Z7749 u44 44),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z298,(R Z5013 u103 103),Z298,Z298⟩,⟨(R u93 Z1293 93),Z6178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z7372,Z2179,Z2179⟩,Z3353⟩,⟨⟨Z541,Z5208,Z541,Z541⟩,⟨(R u93 Z1489 93),(R Z6486 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z4054⟩,⟨⟨(R Z774 u80 80),Z5444,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,Z6813,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z7582,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4910,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,Z5966,Z1095,Z1095⟩,⟨Z1986,(R Z7106 u64 64),Z1986,Z1986⟩,⟨(R u113 Z2921 113),Z7782,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5064,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1402,Z6278,Z1402,Z1402⟩,⟨Z2218,(R (R (R Z7404 u16 16) u44 44) u80 80),Z2218,Z2218⟩,Z3500⟩,⟨⟨Z562,Z5253,Z562,Z562⟩,⟨(R u29 Z1565 29),Z6570,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z4123⟩,⟨⟨Z932,Z5488,Z932,Z932⟩,⟨Z1825,(R Z6841 u44 44),Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R (R Z7631 u58 58) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25252 ok25252)
