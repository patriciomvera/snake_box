import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s20141 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117661166649416) (lf 90117) (lf 90117)) (node (lf 8389107765) (lf 1130537657895387172) (lf 8389107765) (lf 8389107765)) (lf 7449927751) (lf 3359055)) (node (node (lf 1220629) (lf 85770229104668) (lf 1220629) (lf 1220629)) (node (lf 15570960585) (lf 101158828032008) (lf 15570960585) (lf 15570960585)) (lf 139654017630382) (lf 11274616867)) (node (node (lf 1892535) (lf 1144006672785342504) (lf 1892535) (lf 1892535)) (lf 1098999269854716114) (lf 9372058511608756486326) (lf 6420223621556246741008)) (node (node (lf 64324987297813) (lf 16844881928) (lf 64324987297813) (lf 64324987297813)) (lf 8389369941) (lf 3178761) (lf 109962437656616))) (node (node (node (lf 1188989885118226436) (lf 17046683726) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4228243487) (lf 114359611818052) (lf 4228243487) (lf 4228243487)) (lf 128108608430249) (lf 3408225)) (node (node (lf 1252047979033059346) (lf 7527082316872943042590) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1062970472298815690) (lf 1099005860212703240) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16309182643) (lf 786467)) (node (node (lf 1400875) (lf 864786792409727022) (lf 1400875) (lf 1400875)) (lf 122060287959250) (lf 16712114409) (lf 900799096754339856)) (node (node (lf 1499191) (lf 698139315498287116) (lf 1499191) (lf 1499191)) (lf 8523604047) (lf 3277079) (lf 116559775957036))) (node (node (node (lf 81000833945388945089052676) (lf 6346391615862070296604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953559225) (lf 129752774836294) (lf 12953559225) (lf 12953559225)) (lf 9224444023324234301610) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 1116979577060179998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1712209) (lf 90164651655204) (lf 1712209) (lf 1712209)) (lf 134705544077493) (lf 117656066375747)) (node (node (lf 1433647) (lf 954868682440998976) (lf 1433647) (lf 1433647)) (lf 136903762043093) (lf 14020088513050675216444) (lf 95667980976156)) (node (node (lf 11511308769138242404392) (lf 16844881934) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 827427) (lf 3309861) (lf 11677958190))) (node (node (node (lf 9961448981879765196810) (lf 7895981168451274506268) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 48933166964805) (lf 1130537662458789992) (lf 48933166964805) (lf 48933166964805)) (lf 1067481769849749676) (lf 3441021)) (node (node (lf 88255274414894044227608610) (lf 783718700582027304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14027423888) (lf 8781587028970692018232) (lf 14027423888) (lf 14027423888)) (lf 136905775538391) (lf 9664462864)) (node (node (lf 368657) (lf 116556554829908) (lf 368657) (lf 368657)) (lf 2056413) (lf 3187075) (lf 98966650126366)) (node (node (lf 2056381) (lf 138004279394326) (lf 2056381) (lf 2056381)) (lf 7047258181) (lf 3506497) (lf 117659958689846)))) (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (node (lf 12953559221) (lf 101165472202808) (lf 12953559221) (lf 12953559221)) (lf 16577798375) (lf 3391829)) (node (node (lf 46732801187861) (lf 963856090486456348) (lf 46732801187861) (lf 46732801187861)) (node (lf 99740291179273090748661770) (lf 101159633616904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 909393) (lf 12080021539)) (node (node (lf 2751766537) (lf 864785691690139692) (lf 2751766537) (lf 2751766537)) (lf 1098999269653364884) (lf 66528440164409) (lf 774698305979777040)) (node (node (lf 101716973740181) (lf 118757658394632) (lf 101716973740181) (lf 101716973740181)) (lf 8389369885) (lf 3326217) (lf 117659019165736))) (node (node (node (lf 1006739467) (lf 14228095060) (lf 1006739467) (lf 1006739467)) (node (lf 12953575599) (lf 138004279394372) (lf 12953575599) (lf 12953575599)) (lf 1117020816129425608) (lf 3514795)) (node (node (lf 1286299) (lf 7527091324072197799966) (lf 1286299) (lf 1286299)) (node (lf 1062970472097464460) (lf 7674584201973245181964) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528306159669) (lf 1015875)) (node (node (lf 15772016811) (lf 954858786836348974) (lf 15772016811) (lf 15772016811)) (lf 135254830145746) (lf 16712016057) (lf 7822338300747308433424)) (node (node (lf 16577405111) (lf 85221546967052) (lf 16577405111) (lf 16577405111)) (lf 14967038111) (lf 3440925) (lf 11543740460))) (node (node (node (lf 112711552868493) (lf 711654509474201628) (lf 112711552868493) (lf 112711552868493)) (node (lf 614467) (lf 134150821412934) (lf 614467) (lf 614467)) (lf 7315742765) (lf 3162487)) (node (node (lf 12953313437) (lf 963857189998084126) (lf 12953313437) (lf 12953313437)) (node (lf 53331750412361) (lf 1044925280483328036) (lf 53331750412361) (lf 53331750412361)) (lf 9150688575524852891828) (lf 86871082516496)) (node (node (lf 16040583343) (lf 1144024264971386952) (lf 16040583343) (lf 16040583343)) (lf 136354006221012) (lf 14093884496544902529118) (lf 109961632350236)) (node (node (lf 136902151184567) (lf 127553751547918) (lf 136902151184567) (lf 136902151184567)) (lf 942147) (lf 3391797) (lf 112162266251316))) (node (node (node (lf 1140973581) (lf 810733703155580956) (lf 1140973581) (lf 1140973581)) (node (lf 57729796874311) (lf 1099008061853302892) (lf 57729796874311) (lf 57729796874311)) (lf 7449960527) (lf 3359103)) (node (node (lf 125905692598437) (lf 7527172394363048755240) (lf 125905692598437) (lf 125905692598437)) (node (lf 102158438002440724053245970) (lf 972891874627551300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905775440087) (lf 6346382602065745772560)) (node (node (lf 11215908652483279650832) (lf 85221547401228) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 2056415) (lf 3260675) (lf 112160789856286)) (node (node (lf 1466539) (lf 1130504672546062372) (lf 1466539) (lf 1466539)) (lf 7315693605) (lf 3195205) (lf 139650191573046)))) (node (node (node (node (lf 2483101701) (lf 136353133035596) (lf 2483101701) (lf 2483101701)) (node (lf 12685058205) (lf 1130531062167699512) (lf 12685058205) (lf 12685058205)) (lf 2023655) (lf 3277145)) (node (node (lf 14228357269) (lf 756691604051656734) (lf 14228357269) (lf 14228357269)) (node (lf 59928551710789) (lf 1044936275599491080) (lf 59928551710789) (lf 59928551710789)) (lf 860241) (lf 12885450816)) (node (node (lf 7046897705) (lf 963864884029276204) (lf 7046897705) (lf 7046897705)) (lf 65426915254343) (lf 13872496543863466033208) (lf 7822203192758487072784)) (node (node (lf 134702591025317) (lf 129752774836232) (lf 134702591025317) (lf 134702591025317)) (lf 1826911) (lf 3162383) (lf 139649252048936))) (node (node (node (lf 42334217674763) (lf 14362312790) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819292319) (lf 138004682096708) (lf 12819292319) (lf 12819292319)) (lf 1117020816129196200) (lf 3228003)) (node (node (lf 10478164998020038606868) (lf 864777995108745246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 61028331806735) (lf 1108015258624950286) (lf 61028331806735) (lf 61028331806735)) (lf 66528306044981) (lf 95665833664558)) (node (node (lf 7315234829) (lf 954862083492184116) (lf 7315234829) (lf 7315234829)) (lf 53332287348809) (lf 1024123) (lf 79173159338000)) (node (node (lf 31339772813353) (lf 1062934733606715404) (lf 31339772813353) (lf 31339772813353)) (lf 12986944728738600517712) (lf 3359007) (lf 105564793733166))) (node (node (node (lf 112161729937549) (lf 6346436651858344083484) (lf 112161729937549) (lf 112161729937549)) (node (lf 97926681115941660810297348) (lf 1062968269717995608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389500973) (lf 3342711)) (node (node (lf 12886196380) (lf 6641602578033813061672) (lf 12886196380) (lf 12886196380)) (node (lf 6510223437) (lf 8781587017975575740452) (lf 6510223437) (lf 6510223437)) (lf 69827109511223) (lf 98965710602256)) (node (node (lf 385065) (lf 116556554731598) (lf 385065) (lf 385065)) (lf 761939) (lf 17114783983) (lf 117658213859356)) (node (node (lf 1116998273120780456) (lf 138004682096654) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1925349) (lf 3522871) (lf 136351522422836))) (node (node (node (lf 5435957263) (lf 864776898684125212) (lf 5435957263) (lf 5435957263)) (node (lf 57729796874309) (lf 1099009161364930670) (lf 57729796874309) (lf 57729796874309)) (lf 7449731119) (lf 3473791)) (node (node (lf 12282355881) (lf 900812292772921384) (lf 12282355881) (lf 12282355881)) (node (lf 1744981) (lf 1108015258624950342) (lf 1744981) (lf 1744981)) (lf 140204310323415) (lf 702640715028725776)) (node (node (lf 16308936883) (lf 10401988616) (lf 16308936883) (lf 16308936883)) (lf 1728667) (lf 3326211) (lf 10603986974)) (node (node (lf 2056363) (lf 137999715713060) (lf 2056363) (lf 2056363)) (lf 15906709733) (lf 3162439) (lf 116561118134336)))) (node (node (node (node (lf 4630618117) (lf 14362001486) (lf 4630618117) (lf 4630618117)) (node (lf 4362592287) (lf 1130537659237564472) (lf 4362592287) (lf 4362592287)) (lf 7047028777) (lf 3490139)) (node (node (lf 30238650327059) (lf 774706005648179230) (lf 30238650327059) (lf 30238650327059)) (node (lf 130306155323595) (lf 127550328717320) (lf 130306155323595) (lf 130306155323595)) (lf 7986896979) (lf 639043)) (node (node (lf 15637749925) (lf 1116987273910353964) (lf 15637749925) (lf 15637749925)) (lf 65426780905495) (lf 136905775554793) (lf 810727106085814288)) (node (node (lf 9002857885867424759972) (lf 134150821412872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338079) (lf 3277077) (lf 105564659515436))) (node (node (node (lf 24740957888517) (lf 17046683744) (lf 24740957888517) (lf 24740957888517)) (node (lf 17114325151) (lf 118757658394694) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 3260777)) (node (node (lf 121506572181645) (lf 7896125284738862252062) (lf 121506572181645) (lf 121506572181645)) (node (lf 61028197523471) (lf 1044936275599491094) (lf 61028197523471) (lf 61028197523471)) (lf 136905641320629) (lf 117653516173379)) (node (node (lf 1062952877763674276) (lf 954863184882860086) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 66526426865737) (lf 2089211) (lf 1143993478646038544)) (node (node (lf 35737953542185) (lf 10402054158) (lf 35737953542185) (lf 35737953542185)) (lf 1585320401323098192) (lf 3490079) (lf 116559910174766))) (node (node (node (lf 43433863553039) (lf 756690505747988508) (lf 43433863553039) (lf 43433863553039)) (node (lf 12027736546106405347394) (lf 1062977065811017832) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 130307900154029) (lf 3219847)) (node (node (lf 352291) (lf 774711503206318120) (lf 352291) (lf 352291)) (node (lf 53331750363153) (lf 101159767932984) (lf 53331750363153) (lf 53331750363153)) (lf 69826975031351) (lf 112159850332176)) (node (node (lf 3020234769) (lf 1144031961552699470) (lf 3020234769) (lf 3020234769)) (lf 104576584825608356753915930) (lf 2081016) (lf 139648446742556)) (node (node (lf 94905178124558540946620442) (lf 1071941933398343700) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990891) (lf 3391803) (lf 109963377180726))) (node (node (node (lf 14026940557) (lf 918820094212669468) (lf 14026940557) (lf 14026940557)) (node (lf 57729259970569) (lf 936825693675814920) (lf 57729259970569) (lf 57729259970569)) (lf 139654017663206) (lf 9664225296)) (node (node (lf 1892521) (lf 92365419823144) (lf 1892521) (lf 1892521)) (node (lf 64327135043605) (lf 9076870070726705397868) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957968363702) (lf 711647911196475408)) (node (node (lf 64324987412501) (lf 137999715434504) (lf 64324987412501) (lf 64324987412501)) (lf 6510321741) (lf 3482023) (lf 94569274638376)) (node (node (lf 4362575901) (lf 1044925283906158628) (lf 4362575901) (lf 4362575901)) (lf 15906676901) (lf 3342663) (lf 12885917760))))) (node (node (node (node (node (lf 155653) (lf 13422559304) (lf 155653) (lf 155653)) (node (lf 4094009373) (lf 1107975678689460260) (lf 4094009373) (lf 4094009373)) (lf 7986798663) (lf 3457359)) (node (node (lf 29139004465171) (lf 954848889352650780) (lf 29139004465171) (lf 29139004465171)) (node (lf 15571026121) (lf 828752495148040200) (lf 15571026121) (lf 15571026121)) (lf 7449976913) (lf 11274838056)) (node (node (lf 126456052433064) (lf 783720899605282860) (lf 126456052433064) (lf 126456052433064)) (lf 990910679573217428) (lf 2039929) (lf 756683907470262288)) (node (node (lf 93089501971846011145191444) (lf 10402447368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241820701) (lf 3211529) (lf 112161460944936))) (node (node (node (lf 9740205152083120300036) (lf 117661971955796) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8523341871) (lf 118757658394692) (lf 8523341871) (lf 8523341871)) (lf 136904835899593) (lf 3440993)) (node (node (lf 1269787) (lf 7896017198347805163550) (lf 1269787) (lf 1269787)) (node (lf 990906280989769868) (lf 1108013059601661960) (lf 990906280989769868) (lf 990906280989769868)) (lf 9224480056519836713138) (lf 786499)) (node (node (lf 3154485291) (lf 918829989817319470) (lf 3154485291) (lf 3154485291)) (lf 1108007568621101266) (lf 136905641238745) (lf 900799098633388048)) (node (node (lf 65424767508503) (lf 738675560435449868) (lf 65424767508503) (lf 65424767508503)) (lf 6375989279) (lf 3326231) (lf 117659287601196))) (node (node (node (lf 81000834017446539126980612) (lf 6420178592157042720796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581241) (lf 138004547862598) (lf 1581241) (lf 1581241)) (lf 1941613) (lf 3178869)) (node (node (lf 86441664369572064459407374) (lf 1144001175227056158) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 53331750412365) (lf 936838887815807012) (lf 53331750412365) (lf 53331750412365)) (lf 1117027414004498644) (lf 136347764326467)) (node (node (lf 7449468943) (lf 963880277192065096) (lf 7449468943) (lf 7449468943)) (lf 136903762043081) (lf 14020088513050138345532) (lf 98966515908636)) (node (node (lf 106115288719541) (lf 10402447374) (lf 106115288719541) (lf 106115288719541)) (lf 843843) (lf 3326245) (lf 139649654702126))) (node (node (node (lf 9961593105863934074890) (lf 774704906136551452) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 57729259987013) (lf 1108013062084804712) (lf 57729259987013) (lf 57729259987013)) (lf 130307833036972) (lf 3473789)) (node (node (lf 88255274378863047984037892) (lf 7379508369780556333096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027391120) (lf 8560262128882793775160) (lf 14027391120) (lf 14027391120)) (lf 136905775538359) (lf 136349106503696)) (node (node (lf 532521) (lf 1144030862041153620) (lf 532521) (lf 532521)) (lf 1810587) (lf 3195139) (lf 100066161770526)) (node (node (lf 1564851) (lf 129752774836246) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 3522881) (lf 12214599734)))) (node (node (node (node (lf 9518817198302440800260) (lf 13690847308) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12953559213) (lf 936849887965347896) (lf 12953559213) (lf 12953559213)) (lf 1908967) (lf 3539285)) (node (node (lf 10182981059645083369476) (lf 1116978477817331740) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15772262603) (lf 101159767834632) (lf 15772262603) (lf 15772262603)) (lf 7315726417) (lf 12080144436)) (node (node (lf 7046766629) (lf 7822284272944942678060) (lf 7046766629) (lf 7046766629)) (lf 1098999269854716052) (lf 66528306077753) (lf 774698309066784784)) (node (node (lf 99517816152213) (lf 138003205521416) (lf 99517816152213) (lf 99517816152213)) (lf 14832804045) (lf 3178765) (lf 11275075624))) (node (node (node (lf 1155085) (lf 139652204838996) (lf 1155085) (lf 1155085)) (node (lf 12953575583) (lf 129752774836292) (lf 12953575583) (lf 12953575583)) (lf 1117020816129425576) (lf 3539297)) (node (node (lf 1302683) (lf 7896026205547059920926) (lf 1302683) (lf 1302683)) (node (lf 1062970472298815628) (lf 9076861010750892507148) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 68727329415221) (lf 17046683683)) (node (node (lf 1417261) (lf 963865986091106350) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 16711884985) (lf 9150503874056812068880)) (node (node (lf 1107989974287311026) (lf 972862741059141644) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 17114587295) (lf 3473693) (lf 139649520484396))) (node (node (node (lf 112711552966797) (lf 9150296715071022415900) (lf 112711552966797) (lf 112711552966797)) (node (lf 680003) (lf 1044949473161969744) (lf 680003) (lf 680003)) (lf 68726792478797) (lf 3211639)) (node (node (lf 12953313425) (lf 1116979577328959518) (lf 12953313425) (lf 12953313425)) (node (lf 5436465225) (lf 7969930278730879074340) (lf 5436465225) (lf 5436465225)) (lf 1117027413064843444) (lf 92368640737296)) (node (node (lf 130854635823274) (lf 1117004865827618892) (lf 130854635823274) (lf 130854635823274)) (lf 136354006221000) (lf 14093884496544902398014) (lf 112160655638556)) (node (node (lf 106115288703145) (lf 138004279394318) (lf 106115288703145) (lf 106115288703145)) (lf 548899) (lf 3424565) (lf 12080234548))) (node (node (node (lf 44531361898509) (lf 7084369465202851627036) (lf 44531361898509) (lf 44531361898509)) (node (lf 44535120453641) (lf 1130537662727225452) (lf 44535120453641) (lf 44535120453641)) (lf 7449927759) (lf 3383707)) (node (node (lf 125906229502117) (lf 900812289685913640) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 1044949469739221060) (lf 14430150867) (lf 14430150867)) (lf 136905775308983) (lf 6641530507245635469328)) (node (node (lf 1466419) (lf 90170356359204) (lf 1466419) (lf 1466419)) (lf 1826971) (lf 3285391) (lf 10603839518)) (node (node (lf 1466523) (lf 90170355908644) (lf 1466523) (lf 1466523)) (lf 7852564549) (lf 3227973) (lf 109964048269376)))) (node (node (node (node (lf 4630585349) (lf 13691224140) (lf 4630585349) (lf 4630585349)) (node (lf 12684992669) (lf 1062950677531951160) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 3359067)) (node (node (lf 116560313417877) (lf 756691605259616286) (lf 116560313417877) (lf 116560313417877)) (node (lf 59928820162573) (lf 114354578554888) (lf 59928820162573) (lf 59928820162573)) (lf 1657385143260479568) (lf 13690830883)) (node (node (lf 7046766601) (lf 94566322126892) (lf 7046766601) (lf 7046766601)) (lf 48934106488855) (lf 13872496543862660726840) (lf 783705508321542160)) (node (node (lf 103915996881045) (lf 138004547862536) (lf 103915996881045) (lf 103915996881045)) (lf 6510338135) (lf 3211535) (lf 95669054717996))) (node (node (node (lf 24740957921293) (lf 139652339056726) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325175) (lf 138005084799044) (lf 17114325175) (lf 17114325175)) (lf 1117020815994978472) (lf 3309923)) (node (node (lf 10478164998020038606860) (lf 900806792127774750) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 43435743043599) (lf 7674584206371291693076) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 954868679756505152)) (node (node (lf 95119232770189) (lf 1116991671688233012) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769431) (lf 1040507) (lf 954842294161932304)) (node (node (lf 66524279136309) (lf 1071941932861472780) (lf 66524279136309) (lf 66524279136309)) (lf 1585320401457348696) (lf 3408159) (lf 109962840309806))) (node (node (node (lf 112161730035853) (lf 6420223628153316507676) (lf 112161730035853) (lf 112161730035853)) (node (lf 97926681115943859833552900) (lf 1130533263338471512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315497005) (lf 3424633)) (node (node (lf 12886196368) (lf 6715389554328785485864) (lf 12886196368) (lf 12886196368)) (node (lf 53331750395921) (lf 9002947946860493013028) (lf 53331750395921) (lf 53331750395921)) (lf 66528440279127) (lf 100065222246416)) (node (node (lf 4362461201) (lf 1144030862041055310) (lf 4362461201) (lf 4362461201)) (lf 761931) (lf 17114783967) (lf 10469769244)) (node (node (lf 516157) (lf 134150821412878) (lf 516157) (lf 516157)) (lf 1990885) (lf 3178809) (lf 12080611380))) (node (node (node (lf 1140957193) (lf 900805693824106524) (lf 1140957193) (lf 1140957193)) (node (lf 44535120437257) (lf 1108016360619688046) (lf 44535120437257) (lf 44535120437257)) (lf 69826438094895) (lf 3506559)) (node (node (lf 1433769) (lf 9371846801737359360040) (lf 1433769) (lf 1433769)) (node (lf 64327403610181) (lf 9076861048134287851600) (lf 64327403610181) (lf 64327403610181)) (lf 140204310323383) (lf 9371648630159615164432)) (node (node (lf 16308953267) (lf 85222083428360) (lf 16308953267) (lf 16308953267)) (lf 1663131) (lf 3350935) (lf 136350046027806)) (node (node (lf 2056347) (lf 936838892849070116) (lf 2056347) (lf 2056347)) (lf 16443580645) (lf 3227975) (lf 117660629778496)))) (node (node (node (node (lf 4630683653) (lf 786510) (lf 4630683653) (lf 4630683653)) (node (lf 8523358271) (lf 1107986673805738040) (lf 8523358271) (lf 8523358271)) (lf 108807751456828358694338600) (lf 3539291)) (node (node (lf 47830836371475) (lf 783713201815928862) (lf 47830836371475) (lf 47830836371475)) (node (lf 130305886871693) (lf 972891874627551240) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691) (lf 14227767363)) (node (node (lf 15637881001) (lf 1144008871808827436) (lf 15637881001) (lf 15637881001)) (lf 103367511432038939215151174) (lf 16712130793) (lf 864770298527350800)) (node (node (lf 9002857885867424759956) (lf 138005084798984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376054863) (lf 3326229) (lf 109962706092076))) (node (node (node (lf 42333143932933) (lf 16644014200) (lf 42333143932933) (lf 42333143932933)) (node (lf 1581121) (lf 138003205521478) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 918821193724297246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100949364644900102929465414) (lf 1108015258624950294) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134706483601589) (lf 8322138179)) (node (node (lf 1062944631225090188) (lf 1144014369366966326) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526963769417) (lf 2056435) (lf 86871887822876)) (node (node (lf 66524816023605) (lf 90170355646478) (lf 66524816023605) (lf 66524816023605)) (lf 843877) (lf 3522847) (lf 117659421818926))) (node (node (node (lf 25840603750411) (lf 756690507627036700) (lf 25840603750411) (lf 25840603750411)) (node (lf 12027736550504451858498) (lf 1130533264412213352) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 130307497500845) (lf 3375485)) (node (node (lf 417827) (lf 7379481348182792060968) (lf 417827) (lf 417827)) (node (lf 6510223377) (lf 1044936275599589432) (lf 6510223377) (lf 6510223377)) (lf 113038991888536552793096246) (lf 9664315408)) (node (node (lf 368681) (lf 136347764326478) (lf 368681) (lf 368681)) (lf 1827037) (lf 2080960) (lf 92369580261406)) (node (node (lf 1548467) (lf 90170355646486) (lf 1548467) (lf 1548467)) (lf 133056612319460) (lf 3350935) (lf 112162400469046))) (node (node (node (lf 13959831692) (lf 9371864809538799108124) (lf 13959831692) (lf 13959831692)) (node (lf 57730333745161) (lf 114354578112520) (lf 57730333745161) (lf 57730333745161)) (lf 1144045712696983726) (lf 918813493921603600)) (node (node (lf 1499311) (lf 92367298871336) (lf 1499311) (lf 1499311)) (node (lf 102762974726248130400632900) (lf 9076897092324469669996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372063017957968232630) (lf 7822131135164449013776)) (node (node (lf 31339638464533) (lf 101165472088072) (lf 31339638464533) (lf 31339638464533)) (lf 8389402717) (lf 3514795) (lf 95668786282536)) (node (node (lf 8389140541) (lf 1130531060825522212) (lf 8389140541) (lf 8389140541)) (lf 16443547813) (lf 3244363) (lf 139650862661696))))) (node (node (node (node (node (lf 548869) (lf 136352864600136) (lf 548869) (lf 548869)) (node (lf 8389107757) (lf 101165472186424) (lf 8389107757) (lf 8389107757)) (lf 13208400242012188368966) (lf 3342675)) (node (node (lf 46732801122323) (lf 954848891231698972) (lf 46732801122323) (lf 46732801122323)) (node (lf 1663051) (lf 936838887815544840) (lf 1663051) (lf 1663051)) (lf 909421) (lf 11677319203)) (node (node (lf 1384489) (lf 7527082324569524437036) (lf 1384489) (lf 1384489)) (lf 9003002018649834406036) (lf 66528440393785) (lf 756683908678221840)) (node (node (lf 93091568025198314593337380) (lf 16844898312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369933) (lf 3260681) (lf 11274928168))) (node (node (node (lf 1188989886728839172) (lf 14227865684) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 8523341855) (lf 138003205521476) (lf 8523341855) (lf 8523341855)) (lf 136904835899561) (lf 3473761)) (node (node (lf 237595) (lf 9150395795362336374814) (lf 237595) (lf 237595)) (node (lf 1062963875027697804) (lf 1108015258624950280) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007157) (lf 16643981379)) (node (node (lf 11745468587) (lf 963865983540903982) (lf 11745468587) (lf 11745468587)) (lf 135254427492562) (lf 136905641238713) (lf 9371846788543219826704)) (node (node (lf 65424633258007) (lf 828747552983023628) (lf 65424633258007) (lf 65424633258007)) (lf 8523603999) (lf 3375389) (lf 11543511084))) (node (node (node (lf 95118293082253) (lf 6641539521041959993372) (lf 95118293082253) (lf 95118293082253)) (node (lf 565315) (lf 130852286480454) (lf 565315) (lf 565315)) (lf 8389501035) (lf 3228021)) (node (node (lf 122058542669978) (lf 963857188119035934) (lf 122058542669978) (lf 122058542669978)) (node (lf 5436465229) (lf 1044925280483311652) (lf 5436465229) (lf 5436465229)) (lf 1117027414004498612) (lf 139646433460291)) (node (node (lf 11142328850567594852366) (lf 1117002666804363336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 136903762026697) (lf 114852565098911132447113276) (lf 100066027552796)) (node (node (lf 136901614297269) (lf 114359611817998) (lf 136901614297269) (lf 136901614297269)) (lf 843811) (lf 3457327) (lf 100067638165556))) (node (node (node (lf 1187857) (lf 6715425576528734748700) (lf 1187857) (lf 1187857)) (node (lf 40136939708425) (lf 1130538761970434152) (lf 40136939708425) (lf 40136939708425)) (lf 130307430383788) (lf 3506557)) (node (node (lf 88255274414891845003001860) (lf 7896026211044618059816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912656949392) (lf 9076861034940148318264) (lf 114912656949392) (lf 114912656949392)) (lf 140204444672215) (lf 9664692240)) (node (node (lf 335889) (lf 1144030862041382996) (lf 335889) (lf 335889)) (lf 1827027) (lf 3219847) (lf 105563719991326)) (node (node (lf 1564827) (lf 130852286480406) (lf 1564827) (lf 1564827)) (lf 7852630117) (lf 3547567) (lf 136351656640566)))) (node (node (node (node (lf 872488965) (lf 117661435084876) (lf 872488965) (lf 872488965)) (node (lf 12953559197) (lf 1130522266074546232) (lf 12953559197) (lf 12953559197)) (lf 16577847527) (lf 3359063)) (node (node (lf 117110136348821) (lf 6346436652957855711262) (lf 117110136348821) (lf 117110136348821)) (node (lf 15705145547) (lf 936849882931986440) (lf 15705145547) (lf 15705145547)) (lf 893033) (lf 12214255651)) (node (node (lf 57727112224777) (lf 864785692898099244) (lf 57727112224777) (lf 57727112224777)) (lf 1761367) (lf 66528305946681) (lf 7379481334988652527632)) (node (node (lf 103916265447573) (lf 127553751547912) (lf 103916265447573) (lf 103916265447573)) (lf 14832803997) (lf 3195149) (lf 136350717116456))) (node (node (node (lf 24740957888523) (lf 14362083414) (lf 24740957888523) (lf 24740957888523)) (node (lf 17114341567) (lf 138004547862596) (lf 17114341567) (lf 17114341567)) (lf 1049465172316979368) (lf 3162467)) (node (node (lf 1286173) (lf 819742000042917918) (lf 1286173) (lf 1286173)) (node (lf 61028331806791) (lf 936838887815544846) (lf 61028331806791) (lf 61028331806791)) (lf 68727597867093) (lf 17046683715)) (node (node (lf 3020201997) (lf 864790090944610356) (lf 3020201997) (lf 3020201997)) (lf 53332287348821) (lf 136904835801273) (lf 918813497142902800)) (node (node (lf 1515577) (lf 1044920335097200652) (lf 1515577) (lf 1515577)) (lf 53332555800657) (lf 3490077) (lf 98967723868206))) (node (node (node (lf 94568470151309) (lf 711654511353249820) (lf 94568470151309) (lf 94568470151309)) (node (lf 46734412161093) (lf 1062963871671484496) (lf 46734412161093) (lf 46734412161093)) (lf 8389501029) (lf 3252619)) (node (node (lf 12953297041) (lf 1144001175227432990) (lf 12953297041) (lf 12953297041)) (node (lf 6510223439) (lf 8560226089090658467876) (lf 6510223439) (lf 6510223439)) (lf 2023543) (lf 94567664025616)) (node (node (lf 3154485265) (lf 954875279510765644) (lf 3154485265) (lf 3154485265)) (lf 136354006204616) (lf 14093884496544365527102) (lf 10469621788)) (node (node (lf 136902151184565) (lf 129752774836238) (lf 136902151184565) (lf 136902151184565)) (lf 106994141370981130044981282) (lf 3522869) (lf 117659824472116))) (node (node (node (lf 1140973577) (lf 819740899323330588) (lf 1140973577) (lf 1140973577)) (node (lf 48933166964745) (lf 1108015261108060268) (lf 48933166964745) (lf 48933166964745)) (lf 8523735119) (lf 3408255)) (node (node (lf 125355869667493) (lf 7822320299542938452008) (lf 125355869667493) (lf 125355869667493)) (node (lf 16309199059) (lf 1108015258624950340) (lf 16309199059) (lf 16309199059)) (lf 140204310421719) (lf 702640711941718032)) (node (node (lf 3691421747) (lf 129752774959212) (lf 3691421747) (lf 3691421747)) (lf 1728715) (lf 3293443) (lf 116558836432926)) (node (node (lf 2056371) (lf 137999715696676) (lf 2056371) (lf 2056371)) (lf 7852564517) (lf 3293509) (lf 112163071557696)))) (node (node (node (node (lf 1409392645) (lf 139651667968076) (lf 1409392645) (lf 1409392645)) (node (lf 4362592311) (lf 1071957876786708536) (lf 4362592311) (lf 4362592311)) (lf 8121032777) (lf 3391835)) (node (node (lf 14228553877) (lf 756691607138664478) (lf 14228553877) (lf 14228553877)) (node (lf 59928551661581) (lf 127550328700936) (lf 59928551661581) (lf 59928551661581)) (lf 1990771) (lf 13690830915)) (node (node (lf 57728185999369) (lf 954857687324721196) (lf 57728185999369) (lf 57728185999369)) (lf 65426915254295) (lf 13872496542763149099064) (lf 810727102998806544)) (node (node (lf 134702322458773) (lf 130852286480392) (lf 134702322458773) (lf 134702322458773)) (lf 6510338127) (lf 3244303) (lf 98967589650476))) (node (node (node (lf 42333143965709) (lf 16643981408) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226783) (lf 135250333057092) (lf 12819226783) (lf 12819226783)) (lf 1925227) (lf 3342691)) (node (node (lf 10537312397) (lf 900806793335734302) (lf 10537312397) (lf 10537312397)) (node (lf 61028197556239) (lf 9076861015148939018260) (lf 61028197556239) (lf 61028197556239)) (lf 68727329169461) (lf 1144026463994478659)) (node (node (lf 130303739076749) (lf 98964368785460) (lf 130303739076749) (lf 130303739076749)) (lf 53332287332425) (lf 1007731) (lf 9371900831738748370960)) (node (node (lf 35737953558569) (lf 1098963530625744908) (lf 35737953558569) (lf 35737953558569)) (lf 1585320401457348688) (lf 3440927) (lf 112161863598126))) (node (node (node (lf 25840603766799) (lf 6641584557038233780252) (lf 25840603766799) (lf 25840603766799)) (node (lf 56630687948871) (lf 1071975468972752984) (lf 56630687948871) (lf 56630687948871)) (lf 68726792429645) (lf 3449251)) (node (node (lf 12886179984) (lf 7379472340983537303592) (lf 12886179984) (lf 12886179984)) (node (lf 5436448785) (lf 9076734923155465437220) (lf 5436448785) (lf 5436448785)) (lf 66528440279095) (lf 105562780467216)) (node (node (lf 532527) (lf 117654187327566) (lf 532527) (lf 532527)) (lf 778323) (lf 9408965512754617893054) (lf 136349911810076)) (node (node (lf 499739) (lf 1044920335634071572) (lf 499739) (lf 499739)) (lf 1925351) (lf 3277113) (lf 139650057355316))) (node (node (node (lf 5435957261) (lf 900805695703154716) (lf 5435957261) (lf 5435957261)) (node (lf 57730333745221) (lf 1108019659154571380) (lf 57730333745221) (lf 57730333745221)) (lf 140203773485231) (lf 3539327)) (node (node (lf 15503581353) (lf 918826689403387944) (lf 15503581353) (lf 15503581353)) (node (lf 48933972254741) (lf 9076861052532334362712) (lf 48933972254741) (lf 48933972254741)) (lf 140204310192311) (lf 6641539514444890226704)) (node (node (lf 133053122248883) (lf 10402054152) (lf 133053122248883) (lf 133053122248883)) (lf 9224371956932425629850) (lf 3416479) (lf 10604216350)) (node (node (lf 9224227824150015983770) (lf 1130517866685792292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638241445) (lf 3260743) (lf 12885688384)))) (node (node (node (node (lf 4630814725) (lf 16643981390) (lf 4630814725) (lf 4630814725)) (node (lf 4228309023) (lf 10402447428) (lf 4228309023) (lf 4228309023)) (lf 136904835915977) (lf 3318163)) (node (node (lf 47832447049751) (lf 7895990176750040891422) (lf 47832447049751) (lf 47832447049751)) (node (lf 130306960662733) (lf 1044949469739221000) (lf 130306960662733) (lf 130306960662733)) (lf 16443662515) (lf 14362001443)) (node (node (lf 128105521160357) (lf 7527082325669036064814) (lf 128105521160357) (lf 128105521160357)) (lf 103367511432038939215151126) (lf 136905775456473) (lf 864770301614358544)) (node (node (lf 9002839869819446395028) (lf 135250333057032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8523604055) (lf 3162391) (lf 112161729380396))) (node (node (node (lf 42334217805837) (lf 139654620758136) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441187619047702584) (lf 127553751547974) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726059) (lf 3285391)) (node (node (lf 1302559) (lf 9371864810638310735902) (lf 1302559) (lf 1302559)) (node (lf 100948774286038799349235726) (lf 7674674287159932289060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905641205941) (lf 116556554731587)) (node (node (lf 1062952877763674252) (lf 954868679756595264) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 12691900403601495457864) (lf 2056427) (lf 92369446043676)) (node (node (lf 66524279119913) (lf 101165472088078) (lf 66524279119913) (lf 66524279119913)) (lf 942181) (lf 3178789) (lf 11677728814))) (node (node (node (lf 43432789794827) (lf 9371702679952213475356) (lf 43432789794827) (lf 43432789794827)) (node (lf 1646665) (lf 1071984265065775208) (lf 1646665) (lf 1646665)) (lf 130307833233612) (lf 3391869)) (node (node (lf 1351717) (lf 7527055300772736909352) (lf 1351717) (lf 1351717)) (node (lf 114912724066449) (lf 1044936275599605816) (lf 114912724066449) (lf 114912724066449)) (lf 113039213249465437307715638) (lf 116557896908816)) (node (node (lf 4362444817) (lf 139646433460302) (lf 4362444817) (lf 4362444817)) (lf 1810643) (lf 2031808) (lf 94568603549726)) (node (node (lf 1548459) (lf 114359611818006) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 3375425) (lf 12214452278))) (node (node (node (lf 1543675923) (lf 954848888547295260) (lf 1543675923) (lf 1543675923)) (node (lf 128107668971721) (lf 118753161494536) (lf 128107668971721) (lf 128107668971721)) (lf 131407344877742) (lf 10469531676)) (node (node (lf 15503646895) (lf 963862687556223016) (lf 15503646895) (lf 15503646895)) (lf 102762974726248130400632852) (lf 9150697582724241866934) (lf 711647914283483152)) (node (node (lf 64325255864357) (lf 138001057775624) (lf 64325255864357) (lf 64325255864357)) (lf 6510321693) (lf 3547567) (lf 100066832859176)) (node (node (lf 4094074925) (lf 1062939682415673380) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 3391821) (lf 13422411848))))) (node (node (node (node (node (lf 548875) (lf 13422788680) (lf 548875) (lf 548875)) (node (lf 8389107741) (lf 138001057873976) (lf 8389107741) (lf 8389107741)) (lf 16040927463) (lf 3375445)) (node (node (lf 29139004465157) (lf 9371900838335818137628) (lf 29139004465157) (lf 29139004465157)) (node (lf 5302231115) (lf 1044925280483049480) (lf 5302231115) (lf 5302231115)) (lf 909417) (lf 11677491246)) (node (node (lf 3825541157) (lf 819749698503360556) (lf 3825541157) (lf 3825541157)) (lf 1098997070630109332) (lf 66528440295481) (lf 7084324422609508073488)) (node (node (lf 93091568025198314593337364) (lf 114359611817992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241755165) (lf 3293449) (lf 116559507521576))) (node (node (node (lf 1188989886728896521) (lf 136353669906516) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12953575607) (lf 127553751547972) (lf 12953575607) (lf 12953575607)) (lf 128108474212521) (lf 3490145)) (node (node (lf 253979) (lf 9371756724247253647390) (lf 253979) (lf 253979)) (node (lf 8707854109071898132620) (lf 936825693675831308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727597867123) (lf 1015843)) (node (node (lf 15772000427) (lf 954858784957300782) (lf 15772000427) (lf 15772000427)) (lf 135254830153943) (lf 16712016089) (lf 918813494055895056)) (node (node (lf 93696104730989123407855638) (lf 85221546950668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17114587351) (lf 3391773) (lf 136350985551916))) (node (node (node (lf 112710479126669) (lf 6715326497336932417564) (lf 112710479126669) (lf 112710479126669)) (node (lf 581699) (lf 138004682096710) (lf 581699) (lf 581699)) (lf 7315742797) (lf 3309941)) (node (node (lf 10671595665) (lf 9150548917749667250206) (lf 10671595665) (lf 10671595665)) (node (lf 44535523155985) (lf 936838887815823396) (lf 44535523155985) (lf 44535523155985)) (lf 1117027414004367540) (lf 85771570872336)) (node (node (lf 16040452267) (lf 109959485063240) (lf 16040452267) (lf 16040452267)) (lf 119311374647496) (lf 2089087) (lf 105563585773596)) (node (node (lf 106115288719529) (lf 118757658394638) (lf 106115288719529) (lf 106115288719529)) (lf 876611) (lf 3211569) (lf 105565196386356))) (node (node (node (lf 9346855575561) (lf 810733701276532764) (lf 9346855575561) (lf 9346855575561)) (node (lf 48933703852103) (lf 1071986464089030764) (lf 48933703852103) (lf 48933703852103)) (lf 1957999) (lf 3539325)) (node (node (lf 99517413531813) (lf 819747499480105000) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839167571) (lf 114354578571332) (lf 5839167571) (lf 5839167571)) (lf 140204444672183) (lf 139647641436176)) (node (node (lf 532497) (lf 136347764326496) (lf 532497) (lf 532497)) (lf 1827019) (lf 3227907) (lf 109961766567966)) (node (node (lf 2056383) (lf 828752501791981604) (lf 2056383) (lf 2056383)) (lf 7315693637) (lf 3178821) (lf 12214829110)))) (node (node (node (node (lf 1409359877) (lf 13690994764) (lf 1409359877) (lf 1409359877)) (node (lf 12685058221) (lf 1044936279022436408) (lf 12685058221) (lf 12685058221)) (lf 1958119) (lf 3424599)) (node (node (lf 12080873621) (lf 7379454321087469649950) (lf 12080873621) (lf 12080873621)) (node (lf 1679437) (lf 972878680487821320) (lf 1679437) (lf 1679437)) (lf 893009) (lf 12214362166)) (node (node (lf 3825541129) (lf 7896107278036934131756) (lf 3825541129) (lf 3825541129)) (lf 48934106587159) (lf 13872496543863466164312) (lf 783705505234534416)) (node (node (lf 101716973625493) (lf 138004279394312) (lf 101716973625493) (lf 101716973625493)) (lf 14832738461) (lf 3244301) (lf 11275305000))) (node (node (node (lf 42333143932939) (lf 136353804124246) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819292335) (lf 130852286480452) (lf 12819292335) (lf 12819292335)) (lf 9150634525732254580904) (lf 3195235)) (node (node (lf 10478164980977407000588) (lf 819742001921966110) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535523106831) (lf 972891874627551246) (lf 44535523106831) (lf 44535523106831)) (lf 68727597867061) (lf 819747494782369827)) (node (node (lf 7315234853) (lf 918833288352202804) (lf 7315234853) (lf 7315234853)) (lf 66526426882133) (lf 9187586568371679461560) (lf 79171280289808)) (node (node (lf 35737953558581) (lf 1130531059214909452) (lf 35737953558581) (lf 35737953558581)) (lf 12986944728738600517712) (lf 3522845) (lf 100067235512366))) (node (node (node (lf 112160656195725) (lf 9371657643955939688476) (lf 112160656195725) (lf 112160656195725)) (node (lf 97926681079912863791333380) (lf 1071971070926241872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501005) (lf 3309943)) (node (node (lf 10604478608) (lf 6420241649148895789096) (lf 10604478608) (lf 10604478608)) (node (lf 53331750412305) (lf 8707800041680603316260) (lf 53331750412305) (lf 53331750412305)) (lf 69827109511255) (lf 95667175669776)) (node (node (lf 385069) (lf 116554675683406) (lf 385069) (lf 385069)) (lf 778333) (lf 115457101795695841518534718) (lf 116558702215196)) (node (node (lf 1116994424628740264) (lf 130852286480398) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1892581) (lf 3424567) (lf 12080382004))) (node (node (node (lf 44531361898505) (lf 819740902410338332) (lf 44531361898505) (lf 44531361898505)) (node (lf 57729259986953) (lf 1130538762238869612) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 3441023)) (node (node (lf 125356406538405) (lf 900812290893873192) (lf 125356406538405) (lf 125356406538405)) (node (lf 16309215443) (lf 1044949469739221062) (lf 16309215443) (lf 16309215443)) (lf 140204310421687) (lf 7822122127965194256400)) (node (node (lf 12282405043) (lf 85221546491912) (lf 12282405043) (lf 12282405043)) (lf 2056403) (lf 3318163) (lf 117658348077086)) (node (node (lf 1400987) (lf 90170355925028) (lf 1400987) (lf 1400987)) (lf 6778560549) (lf 3342661) (lf 12885540928)))) (node (node (node (node (lf 2483134469) (lf 14227767374) (lf 2483134469) (lf 2483134469)) (node (lf 4362592303) (lf 1130534360702631992) (lf 4362592303) (lf 4362592303)) (lf 8121032745) (lf 3473755)) (node (node (lf 116560313417877) (lf 7895981169550786134046) (lf 116560313417877) (lf 116560313417877)) (node (lf 100344827939109294114947084) (lf 114354578571272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986913395) (lf 639011)) (node (node (lf 12416524453) (lf 9371900847131911159852) (lf 12416524453) (lf 12416524453)) (lf 65426781003799) (lf 16712130805) (lf 7822230214356251344912)) (node (node (lf 6936804533563976614036) (lf 138004682096648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523620447) (lf 3195157) (lf 100067101294636))) (node (node (node (lf 42334217707533) (lf 1015904) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325167) (lf 114359611818054) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 3424615)) (node (node (lf 14832345229) (lf 918821190637289502) (lf 14832345229) (lf 14832345229)) (node (lf 52232104501263) (lf 936838887815544854) (lf 52232104501263) (lf 52232104501263)) (lf 112434528969722038816768052) (lf 117653516173347)) (node (node (lf 846771849111306380) (lf 864791190456238134) (lf 846771849111306380) (lf 846771849111306380)) (lf 66526963769429) (lf 1007723) (lf 1116971880747565072)) (node (node (lf 66524816023607) (lf 1107970729880502284) (lf 66524816023607) (lf 66524816023607)) (lf 1585320401457315920) (lf 3473695) (lf 11677581358))) (node (node (node (lf 43432789811215) (lf 756690504540028956) (lf 43432789811215) (lf 43432789811215)) (node (lf 12027664488512367419458) (lf 1130537661385048152) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 68726792233005) (lf 3187075)) (node (node (lf 303139) (lf 774711500119310376) (lf 303139) (lf 303139)) (node (lf 6510223433) (lf 9076861023945032040484) (lf 6510223433) (lf 6510223433)) (lf 66528440148023) (lf 109960827043856)) (node (node (lf 385041) (lf 117656066375758) (lf 385041) (lf 385041)) (lf 778315) (lf 17114800321) (lf 10469998620)) (node (node (lf 516147) (lf 1062934734143586324) (lf 516147) (lf 516147)) (lf 1990887) (lf 3359035) (lf 105565330604086))) (node (node (node (lf 5435957257) (lf 9150503880653881835548) (lf 5435957257) (lf 5435957257)) (node (lf 48933166948361) (lf 76966753566728) (lf 48933166948361) (lf 48933166948361)) (lf 140203773452463) (lf 9663963152)) (node (node (lf 1499305) (lf 963862685006020648) (lf 1499305) (lf 1499305)) (node (lf 64327403610133) (lf 9076861061328427384936) (lf 64327403610133) (lf 64327403610133)) (lf 9372063017957968363734) (lf 7379409277394614468624)) (node (node (lf 1482805) (lf 90170355646472) (lf 1482805) (lf 1482805)) (lf 6510321749) (lf 3449251) (lf 139648580960286)) (node (node (lf 4362575925) (lf 1130522264732368932) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 3293511) (lf 136352327729216)))) (node (node (node (node (lf 1188972292932182020) (lf 1015886) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 8523341879) (lf 16844898372) (lf 8523341879) (lf 8523341879)) (lf 136904835915945) (lf 3375457)) (node (node (lf 1252047977422446610) (lf 783713204902936606) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 130306155323533) (lf 1044953867785797640) (lf 130306155323533) (lf 130306155323533)) (lf 16577880243) (lf 14362001475)) (node (node (lf 127555698237604) (lf 9150395804158429397038) (lf 127555698237604) (lf 127555698237604)) (lf 1108007568621101266) (lf 136905775456441) (lf 900799095546380304)) (node (node (lf 9002857885867424645268) (lf 85221546508300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6376054815) (lf 3211543) (lf 11543363628))) (node (node (node (lf 80999653353768227677749252) (lf 17046683772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581247) (lf 138004279394374) (lf 1581247) (lf 1581247)) (lf 16040943819) (lf 3457393)) (node (node (lf 10551960982613777399830) (lf 963857187447881758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100949364644900102929465358) (lf 8560118002699601379364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905641074869) (lf 1144030862041055299)) (node (node (lf 1062952877763625100) (lf 105561438404672) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 119311441764553) (lf 14020088513050675347548) (lf 94568469331996)) (node (node (lf 11511308765289750364200) (lf 10402430990) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 827459) (lf 3195173) (lf 136351119769646))) (node (node (node (lf 43433863667727) (lf 6715389547731715719196) (lf 43433863667727) (lf 43433863667727)) (node (lf 44535120453701) (lf 1130534363923857512) (lf 44535120453701) (lf 44535120453701)) (lf 130307833233580) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 783718699374067752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027423944) (lf 8707800052675719594040) (lf 14027423944) (lf 14027423944)) (lf 140204444672243) (lf 117657408552976)) (node (node (lf 532525) (lf 1117009263874277460) (lf 532525) (lf 532525)) (lf 1810635) (lf 3162371) (lf 95668115193886)) (node (node (lf 1548443) (lf 127553751547926) (lf 1548443) (lf 1548443)) (lf 7852597349) (lf 3408193) (lf 116560447045686))) (node (node (node (lf 5570207763) (lf 963856087936253980) (lf 5570207763) (lf 5570207763)) (node (lf 14497218761) (lf 1044916484389896200) (lf 14497218761) (lf 14497218761)) (lf 139654017663150) (lf 10603749406)) (node (node (lf 1892527) (lf 92367299018792) (lf 1892527) (lf 1892527)) (lf 134704738771093) (lf 9372063017957162926262) (lf 9371657637358869921808)) (node (node (lf 64325255864341) (lf 10402430984) (lf 64325255864341) (lf 64325255864341)) (lf 6241820749) (lf 3383707) (lf 105564391079976)) (node (node (lf 4094074909) (lf 1071946881670430756) (lf 4094074909) (lf 4094074909)) (lf 7986864231) (lf 3457357) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p20141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7442c3825b15aa0c3412bc3d70aa2121c56841d1800209bc08985f10cae16045d841c7958e0004089824704de1f640d481c701e22b543f587b30b0e054c5bf41cf872e18e20c6c335104d00261ff843709b6192c32886590bb618bc2d183cd00120282000ca8500022b1a0c4c3eb05f212da020c6570b2100060208000813f19ac2eb81d880830994561403f884a0f6a000cacd150a00fc2948ab704ae2b2c556803f0236102c563806d062627d44f9809f00820004559830b039e07440818189031a08a40a081f5028e2b4415c8bb30ac50c2e0d081a90b422b5212bc03f0a5a2e5c5568ab70236102c563806d013f091c4fa89f3004216242ed85f90b0e158c56a8ad10352073c0e88103041208a40a381f5031205c455984fd061a0106007807d013e008201fcabd150a2b1c01f8ab7155a01040368ac715962a141858ba080832a14556806d150a2e5c5638a85007e2b2c55b8313155a2af4010809f175e2adc08280f701e62e4c3f28b990dc602643fb80cb0ee500fe55e8247156e00fc281851d0a462b5456984030632068c2c384970bed00fe5568ab704ae01b45cb82470042160c2c486590bb617a42c685f90ac62b442cb8091015a02d45548029007e0104095828f15860a54567846187e211822cbcb771735095e5568b9704ae01b4010456388020ae412c4257956601f4556840b157a091c2c185890cb2176c2f485970bf2161c56a8ac3176e0bc4128808b02fe0eec1ee83e715a60964567849b05722e9c1ed409f8b02195c2ce85890bb617e42c186590ac6091c12d809f04ae0f1402e800a976f2acc5db8ad307d60be41284bb787e62e8a185c1a30b410c1e183835d06152ed627583249767018c0cf85f28c9f102421545f78bee193c26d4b7785fe2dda5d8cb9700492ebe13f8430975b02d40274bab881610aa5d4c47909be0f6a5bbcad307d62b0a2d0c4030b41137620182470b0e0c642fb84dd0c9f187432745ed87e20414215456f8ade17b231ecb7700411686123831304b617c42fa86570c7a16042d08021000602825d3c43915a1118621c8460974b10e423e4327864e11725d1c49b09852e8628d8ad4973f04a40fa4b7796ee17a25cec01305e52e6e178825115852e660aa87be972f004c5614b95880e11f25c9c503048e1424286802715aa2b4c2c4840907e6126c2ed85f917262adc189825b08022b442a8842b01e211fa5c9c24709fa2e2c1868ad10802096a5c8c24708060c4412d4b8f822a09e400984ca87b30d9c150436588be0c9e1ec84c285e709141f582f304a10c961928365064d165617583228b0f100c18c825a899713fc31d8025098f18742c34465898605c4232419f8c9a16520cec19f03b60672232c4cb07a6131a231c46507a2118a27fc3fd083513ee24d8b8a87af13ec1eb84fe971b08a45aa45cf8caa173a5c5c40d0aa213e25c4c0a9009d2e1e17684a2970b06240474b8388062e0612c8b7f96e2009a12cc24704b12df60ef81ef026d2dee20783da8e2f2dec38c84ad0e2d2dee25784b30e652de601185bf8b7e2dde32c858296eb091c12c8b7380462dc62f886570b011c0e16682db0e051976203842a8aeb19742ba8b6f8c420eca329c1f90479144633085110aef15dc329424f848a093a5b6c6570be1038e06b80e296d71b7c369809d0d912da61f0827508352d9e1c582a296cb029c110805f01812d8e10284570a85183e31386290bc10c7618e860f0b692d8605283b305ee02c22b2c00b0aca158a324c43f051918e61da854d0bab19a430f45d3846e15522b5c3f5023210b22b0c3e301c50ef62e985d50ac215ac324863909b60ef420d4b5f82e607d2308c38b054d0cf62b586110679155629c855496bb18f42ea4b5b85d60dd2323c125026d15be2b7864693a327444e78374968718742f645c38cb216fa2b9c5730b85166e2b9859a8b632d0c2d84b5796ae16c25acc46702950af615e86718af216da2bfc57f0b6114fe298853e8c0719c430146018c022d5e335861e96ab04940a54b5387160c0a5a8c37b0ead2d3e5a283b4969b0bac1844b4b8bd6163e326858e8b9b19ac30045998c7a16622bec57d0b992d2632c85e88c1b187c335860c968f169c31045798af2180a2bfc57f0c3e0ed25a2cb110c412d0e335865a8c1f15dc3074b418eee1fec0648758967f17b430e85c0967b082c5944b3b895e08042a04b398872117a219c5cb0caa1982218c431079e10ca59bc3d707b211e259ac3cf07a211e2599c57b0cc92cc60158b2f88862ca231fc5790c7d2c7e1018b1e965b19a432d4b2b96222c9e0ff8b269653049409e44818a621202593c531071212bc2a045a78cbe169a592c0e7041e04da2e4c65f0b912c8e19782e705f92c8604084a506092c7e1c484510a852c760b78b1b824a083c0fa4b19814a0e240584b179622177a58ac16d034d12061c4854088ff11fc1ea84809617015c58545e38afa178a316c5610c5a0f32338c6410ce1171632085c496270bac1824b118cbe1972585c53316152c3e2ee8b0d8cd616c2585c3a3014e11b4112854d01822c2633985b98c5216e2334c66b0cd12c1e015813c960b083c09c48c18cd219ac2ee45ad872a0e64460457b8af616b2581c2cd16030e541da4aff814a0df40fc80b08773029c1cc8219017d0ede1dc834f076d2bf616682d11295) (ReplayFast.packedGroup 6 0x17c36440b9803a27cc59f82f2812f025c05480b906e9052632c807316f1051e008807316f22b1206fc3f3080e1484215409385f21852047c17701c900860bd80de803f2a94558842f00da023c57b801f15ca2acc08d864115f6024c55a814715ae0fd4251865d04ba14b40108af50b062d241798aec828f04241f6818104e9024e0478af7003e2b94552811d15ae0424576808f15ee007c572811b15662a94558806d01261704263802304ba09dc218852d15e9024e217808f15ee007c572864115f60fb455980e30cb22aac0478af7003e2b9408d842f14de29b40a7815f0ef61dfc0a48147016a09045c281f4803f2a94558806d021e1a0456b80111552160c5a485c313e62bec00f8aed02ee05ec1f78ab50cb20cbc0498aaa8d03023c57b83f5085e046432e8aa5021e149c57a8af1064a2aec18987888c830fcc08d85250cb9142e08c80ee865f2a9400982f105fe23bc128401f954a043c008806d003e160c2e1864101c9023e5428aa51562044c036808f156a003c0118583065e2aec03e86cb0d021a0c2b2849100522bcc03c8aaa811f2a944a18a85154a2ac4089806d0046160c5a4808f0a162bec1ef8aed04a20bc404a450b95f60f7c552811302ee2b1c2c185c31586039456b818f15ca142c2658af09587250c5524a8595862a92047c32f154a044c558806d15922b5c00883e3011e05dc13ac0e5150a1702047c32f15922b5c5528011012a023c17882ff016a2bb457a827515552b261fd819501dd0cbe5788aed065e2bd41fe8aa504de044c558806d00260f8401185830b02131c5a48b6d0c76094412d84ff05e20c342818348865f0ff4552826f02262ac40368ac90b0616042638b4916da18ec12d8aed00260f845b4832f04a12b260828ac7804e2a92562c3e30cb12b0e1378af084f7003413d4ac1851e093a55ec18f011d2ade1f0859784a2093c1bf82e7052e174c2cb442f885e2ac2559caa50022003c56b8ab5023b04741fa818f01dd10be552842f1287004c576442f954a01b457c842f155216045b68af11286158a4f9c17d13e52ab61f9852108512aa600f8aa4950b131c00f49f587de093a4f9c3ed01c91106145844093e305bc0d548ef84ee2bd2474c52d04fa10c2328c52d085510be57c8aa511de2aac47489f113e62b5c0828aa507ea03bc076842f021e2b92217c25d020a1944205842f038a040a4f9c109154923a65788aa511d22ac24f8c11315ed23a6006806711d11c3e387825891df2a94477810915ad250e552826515d923be4a188ef15c9250e0878aa491df2be455288ef15e62bc455882b900da01e436d48ef820a2a9403b811315ee0fd4077818f15e22ac455a826b001e23a62b1870f96e20082335c55f0b16010a32fc28f05bd196600b812d01c5195e00d817b01c919560b7822f035519461078b288c9b101c216464b87ea03b2320c3ef15d909d6096810b04ea0cf22fac2c30db50cf61f780e3167e0942155c33d0be90a96152835f055516662a885988c73103c5d24637876615a431046358ac6050c5d94633855e1b6a318c16f032d18be05a819c825304a41ed462982861c3a1f3c3e70052006409880431696093a313c40707e210aa1b2c52106c9187611981f48c3716442d2461986661b7a049c0b50125185e1ef850b083518561f582508acf159c03145f18be20002309c3bb049d159e0cf85668c130e2c181c30306da0a8a302c313128517fe01485648bfb0eac06245fb93de27c41ba45f791de0b4447445f18bee17c22fcc333100117de134825f158917c656482711581166659b83d68017166400545e986fa2d82265c26f0995161e12385868ac3035c2b045e58a622d8a058c0a50161030605380c08a8b14c42a240e181ae038206fc0d701bd039606b80e48167029405940af814a02ba129c24504a5030e05380c2817f029c05f425b848e096a2a7c5330a9d152e299854a8a9314cc2a445db8a622c7a2ecc5311675150629885408a8714c42a1454d8a6615320e8c51703a117462f285d08b7717942dd45af8bca16ba2b8c6290ae1175e31486268ad7176c2b545898bb616222b6c61d0ad9174e32085fe880b195420245cb8caa172a2b4c65f0ad1076632f81d88b47197c2fe45918cd61642144c64d0511163632c858c8abf195c2af44058c6e10121e6c6350799168631983cc8b3b18c41e643598c360d622cbc61706b1164630983588ae318641ac45698c2a0d62174c60505d10a262fd828883b317640ec400b8ad2002a2b3c5670015157e2af800a8adb15b4005456b8ae2002a1b2c3f706c914ae1368b9089ef14ec5c344db87462d92251c40b0ad5120629d84a2817702a405d44418a7a1102062c0ab018904fe1038480827704ec0ee813e881b08bc58e43d7881a0f5a1dec3a70ba507061fe81a30a0e0c641de81c0835306a421bc4110205109632f860887ff004c0124251848a09421ebc55109ed09ee033802283a30fdc5d141c7801e0092000ca85038e2b1c000827b03a22e441eb41c795962b1c542800104de071c089841305021e021ebcad5082200042468487159e2b44185c4390aa211e20e3c0010826047c29581c7156d095e21c845c838f071c12e8a850002104c08f8ac7048e0ff40e8858704b62b5418681a904ad071e54280010826047c0e381a1158e000412383fd04de)) (q (ReplayFast.packedGroup 6 0xb0414088ea822b0454013433d820a046452c83fd17010a9e08c828080d7273403582c106e60d8c01582a703de077c054813d00f60cf4520449584e628aa19ec2af067911ee1d280c088c30e24103854287d72c3c11e43e7852a0ac41578a4487830e242a1433d8dda1c2401e8726852b0dcc1b5836306e227144e882ad1385094e2d786670a8500865ec86ca8007000c4b840198a3e10aa005c00b0115000e0018982802f2eec4c6400397b218cc00c800302862654207814108c22624123896f00522f6400b8119131a25fc5e189a0802f103c4ba896f06e607bc0ef836303d604dc4bb812d002e00844b9825312f6047c13e897f0a46283c4cc819913220aa40be82951209094e08280a9023602444c682f117860cf44bf4021802e04b406b810500fa157c2de8ac50042263408d897a8033000c230898912de07bc0ef80ab003204dc4bb812d04a623a4446805f11ad094e4b78977025a077c0f7813717b2261c03d82af0e1100660018143132a05045768019131a0684207897512de2f644bf8bc307ce264421c83f908f62dec2a3849509de13744ce401983de077c32585250279000e4b7897f00322f644b78461131225d431c81ef03ca052c44b8a0501fe094c16e800284a725fc16f825d04fa0f9c4c689910872094c2de8ac51779094e5b6858714e9000e4bf8bd912de11844c489750c7203cc07d88970006091c014837306c60a3c154825307d62e842c5855f0782035c127890f12ed0fae095861284a7179c2f5855f0b1e035c021897702562c7a001c029000601f44b98bb305fe0bc44bf899907d6094c2f385eb0082163c030809901361df43f0815b067e197c5d0490f89462f0c4c6489797b218ce4c3807b0c6518e63db82b9132a103c4b781ef03be2e9409e899102621e4a129c97f04a2094c12e865e88c325d4189832b06d60dc4190896f03de077c05584610282050c4ca8639027a2644098889700be2442292c439081e07940f583f10a4a189c5bd84e3035511864ba832b06d60dc41908abd08c20c4c4b781ef03be04f44c881310f4511860f781e5029603cc4b78bdd08c2184e0968b1f12ed11864bf826112ea0c4c195836b06e20c84487861308c20a0a5eec1ef03ca052c21c8975062625bc0ef812b026e0fe4309845c97b70c2c2404613851e25fc00c82611742162c2c78b6d0bd6184c12d4abd92ea0c4c195836b06e20c8455e89950572249255ec40f12de2f6455e826112fd2af64bf89a1974a0f9c4c8400f8152003c5e48abd13412f660328a0497af09a41388a1c97ab121c4d94bcf979e269a5e9c37306d60d8c1b889a9025a17ea5cac43917292f4612f8a26979f04b44f54bc582fa234228ec51d08552e4650e82af137d283e1f88bc493b327fc50a811d13b1149608d8524936f12244ca452587e207ac1b884390c4e0f6c292851f090126d60878a0e9357269c4d489ab173a2e444da8519136d29c60068013134d29260aa814f0e0d281605480ab019d274e5248a710ac6274a4f3cbcd134a28144f383ef02912f36084810f13cd280e4db8a35178e280a5e5c1c5033514a6294842a947328e4136826514452f26008800d13452f1e084818096e72dcc2954bc5880e2e9a5e1c98304c625fa5e0c48714892efe147845c8c6b00a403482b90c692ef64bb83f908b92b160858ac4977712444c34bb9881e10445394a1b942a0c2c50d4a758616267212bc25714e20c2c53a425787ee074412b8a72976f10e45bd4bb3815202425d8c527176110d621a862c97630fc413e8428974f149c2144ba3834206fc281842a974300a4034804291d30414083810b12f623a44c6452387e6148c2144b9b84ca289a51cca3904ee28721f3c29507cd2e661cc8b608623086411e42ab86220aac5c84b97807a02ca197c2c306f200f4059832f16fd2e4e1d484eb064510fe29e843f06e92e1e1cb8533014a0df42b44b85864a0ca4175834c96ff0de457a4b7786fa00ca5b8c37d00662d1c1d94b69859e0e545b2c37d00662d1c1da4b6396ae0eda5b0c0c115df2d5c1d94033840600cc0594aeb85c60a9254ecaeb153a099457746498c920dd25a5c465032d2cfe1bd85d881870e9411284d901852cee2378b37844a0e942a64b1f87f203b255dc08115752c761c28542893f127c0ba45118a2204fa061c09d0a9e2c2406144338866061257dc377066e0eba57cc08105f92bde3348ad48bcb0e142f24af5850e0a5a569c39d15a52b561d08ad495e7080425a854095e3049411b814a94df0e8c1128ad48c1711bc2a6457d8afa182a1f6c3a507d9173e182836d054d16d61008a6f0a81069e10e839f013a135c06181a70b9e16d2576c40f02052b96334854c95af16bc3054ad588da1532569c4cf0a952b461d1805f01852b3e09b8acd87f203ba565c2070712110c2a14ac781ce0662561c2eb06412aee252819a956b0a1c15f4ab38cca175c1d74ab18ce20afa555c333076d2aa6112854b154b2c2406046038c060aea542c4730a9929be2198186928719b4477cb110bb11a0e2a68603057d1a060f481388cb30e0425685408c8312b409f4615965a15022d5c5710ce514b6114814a885f13642a543ed843e13442a5432f8ba616aa17cc6610aee1452179c6630ba60a5a13ac12708b9090626681aa83030fbc32c40b9820e02e20bdc6db0d9e) (q (ReplayFast.packedGroup 6 0x10e420383db085211e40f5837109be2ab424040e5851e0392096c5830b02170c5b682590776100407189fe822b102c51c8bb1022a09941398a36822b28741358a2081470fbc32b40218da20224363400d80420034137819e801b00840068019144e09cc525806f80f201aa010c021001a289c0098031003202a451e80a313f204d4029806f051e0a7c0118a4b0b062d2412783bb13920abc5ba40a3944e0fbc0098031003202a40378023023a160c0958b491582014a037c06500ee01ac525404180da2712010c00d0082004c0088491003202a40108053026a27aa020c031003202a4248804100ca013c035804d00de04ac09a85ef022a0002020c4910062006405180230b062d24020806f851e01bc01040418062008c2c185c31692006401580a900a604ac09a8561008227aa051c031003202a451b829f00a604ac09a89ef004616fc2b0404187c2091401880a307fa008c5ba858116da096c02085350a6e25ac06b862c822b15cc2b040e58256014a020c39b07c2124412782870b2d008614f8a20801f04d4029400d8042003c51e89c3006226a400c819f04f6160c2c6800d00520fe45ec81151781003e0108bd90062010413783fd001e00340118b750b0616042638b490b1a2db431d812d01ca121c4e740e59372119c072412d80320fe45ec8029057203944f281158872103c23e80f301da04ac5df804281cb0ff412d830d0b0e03945dc8019145e0c2c51a40e597720ff400c83f9006207ac1b883e1049e094427f828f05e2140c08a8a1b022e03bc0c880e509022edc53940e58b32039208acbb90062006430b8256801f0ff41378031014625a44cf800f0b0616045a48b6d04b2096c15982b7055e29c455b89a6801f003c08a89a480df0f84127404193be27244d68bd9028618d452e840f00810186079847c808300640068031004616045b685870616298a010cbd9006202ac5be8bc90352008c2c185810b862db403782470042050407d80f3008227e44d689c913be035c0a4812d005215941dd888d0136096a020c24717b200c45e480230b0201045b683fd04b6051c4dd89a313b600a4030809b013a1abc2af414797b20f8c01883fd0146051c2488969133e0cf44d3406f947a2f4c2b089ee8043008407c8bd900622f240d480230b022db40e3806f021a051c5ea41c797b200c45e481a90046160c2e189f9135a060451341a9828628f40cfc2791439050e1378b9a821b26ec2b189fe804300845be8bd9006202a4086870110a6233c1018bd3179e099446d82dd11c2237419788de821b2df40a78778804300c4010406f974a0062007c02304f6003a031cb4f0a85008603d802080630064082810d00de067c1fc818901de06440f7836b03ca0dc40898a3d13be27240d4806301ca052c52e832914c6050c01841a9947a0fe40f583710572297421c840f17b62dea0cfc113021227e2037c10d020a000c4c68085021625da031c439021a04140f583710312044c0848a3d1392277c4fc824700da0fe404289ad001a00a45bd80ef031e06444ea848100fa06a40a080630b26067c2b285f3078a01bc5134189822626d2086c10507e2071c204810d08722ea4313410d820a06240428003021a0b7c0878a1485bf04140c480850006043420d837f05ea0ae416f441b821e28221bfc25d09450bd608789bc85bf10040828189010a000c08682df001a2f6438742df821e2692086c1c70812041408641c78816041408681c6855707bc0f2814b0205071e08283f1031203bc0f781e503d60dc40d585ed0206052c21c83db097212020c4c105081606244bb8107021a25ea0c4c105179a102c086c3f10a5103960f781e5029606a2047c56f0311019e0338a4a810b0fe409a80ec80d70a7c5c4406797a228f2018c319124900664c88a2b003227f41f7801d01ae091416f825d00d629344b680a31482281403280670b0616042638b490b862db431d8251049e0dfc047832b04fa29641fe810d09fe2dd412d811d01ca0e6c14382e7096616442cb860700620bf40428564811f28ac00c89fd07de007416f825d00ce160c5a4825105e216045b685c3148229441418b9d0a5629a453683f30a32102424d842b099204140474067940a0194515801913fa007416f825d0212008a00cc06714b200640e381191591071e0338a5902320b7c12e806714b201ac526827d14a2290400c89d714560bd40e383f501de064450982ab0c9e29b2155c5090555071e28185190556007a00cc06b149a0b7c0338a5913222904515827d14a20fd412e81df03d629a45ce85e70bde2db42c4852b14da102420d89d7038e041407780190335106e16f806b149a09f41b8836306022eca033c9911482044c1fe8a2b00260f8416f825d092a2734033827b16ea160426382b916da18ec533825b08360c3428189e30b32161c00f4495939a28ac16f825d00d625b4051806d067b004c0118b750b06160415b82b316922db42cb825a85bf01ac526837306c60b8c16f8079055101be132825880d701bc03589b105820dcc0f781df01520d8c150813900a504761f7801d16f2038a037c991092a27344c88a41055e01bc19e84dd07ea142c20583f5058227344c8806f14820abc515811d1426043c5c188eb14da147413f411d802604740c889d714d218f404944dd932229640898a41055e) (ReplayFast.packedGroup 6 0x33c29280a9024a083c0a585590a720ae41e980eb027204dc006862e8a5306244c6811112f5149616a855710721dc4585881a85ab0b54216c00f0ab10b5627e80c9015620dc2ab842d05a9148e10f8af685d3098c54b42d58fc620e410f875310362bdc174429785aa0a5a277c02b09dd0fbe103838907dd13f60ab87bc854313f42a982a08a3f0194067451d92fa04444c742e98712081c10785a50cb62c6401182e90a860204015819b088607a409e45198cba10ac204855483e70e340f9450b873e0894081809d0805137611084dc8a13062c0fa44f386ce0312277c57b0045137e0b387f4806303ac01844dd88de0ab45848b36857308dc15c44c9873a019a14ac38d052912561c282930a85124621b8324885b05bc1f1840d0a7610b2220c38b0b9d06d63f181b50f1510d60fd8540885f13d42aa442d881a14f40e342b988ee11d415c442388ee104411c441b87422a12203c2670ce9100e58480be8483090408a435d86ba0db4154440196b22cda1f7c5431666008a1f3c53d024e07d21f1c20f01d612f40cc42ad874a0ab21ebc0e504cd0ade02582b6878b088406043bd8712081c1b980b08777108c25e852e870f0154110825a86ff17443334373966604fa1b2c0b70096192219ec4c303350cbe21c8138864f083c0f4818b026d0c760158022861720b404e877085ff07a40ee8198811f05c4240401b811e006a17ac0ed03310ba625284bf0a8204fc1c0888285bf13941de42b9963605c41ed4245871609141804253840a0e2412981d0856f0e3c05d427d89e609f2159c219042a22b2157c17103e90ab602a80c0853f0a7c17042ab80ae0e8c06042a1867e2b0a11cc3ab0472155214ac08d0175063e107838f009602ec0c7813a851311dc1ed427d89de0f6a13dc2c715e909ce093844084d70d1418342678bc608f212dc39f0181096610c80c084af084c025813c84a3084c0258b28849f02741cf80be848b0db415041f3841e023402580ba83cb113c58e41db868a023418341d1871200ca0e7c5db07122ccc01941c781fa0f6a0dfc0e7023d06a629981ce823712fc08d40678446182a00ec01d00cd06861618b7e833f0e945544191841e2b1a0c0c33b0bf1052612582e8828f0924144411d8406047208ac3a50229040e10f81028047081c011409387022bca00dc01b0125050e53785d5160504b61bc82d1076904761c38b96823705bc0468bca822b08942a5410d840e0e242d38b1101622aec09f4103873a10ba072c3a5161a19a405f81a30a9500661c3801881af0e5c1d940a3841e02a4022840d06c202ea04bc39306fa0eca037c31d017d002e0148015001501ae29981cf08ce2e32030c3b300a717542a5404183d2076c07381388063083c340819880470e240594019806a02ca007c2390bf900361fb8bb6800700344c1800d0006261c4b8800f055e26244c3826706d60dc413f897506421812001c00d000601bc00c400f801a000c00780791409003e0068bbb001d00765eb8a3704c62882007c00f001a2632007c00d004625fc13e89871306000c12e801907e200c40a380410a4e003c00e89b709360f5c19f81d0803b25ec4bb801d07de07cc1b981df06d607ac1b88199133227cc2e08b4304a2024c178809712e5003e00c83f10082091c006899d0806003a020c40b02361942007c00d12fe0064001814712ee00741f7840b04ba0fc4018897b0a4e010402985ef0ae6003c051812b12e60bfc1b24053803a0fbc4fa8251051e0bc4193404192f626744bb80d703d60dc44cc8481092e27cc2de843507b5008e00c83f108162e9a007c01d07de038a006c019001e0454006400f86d601041b1837306e200640068103143a014c4d4800f17b200c401185830b862f1c2fd858516ba0fc4030840b0232142c155842b02ee06840e28503037e2822029c031003202a414f806b00a6019409a80e513dd040e0208019001a040c0a389ef0062287451b807701cb00440118583169202a408e80e513e9040e0208a37003200345ec81ef03ca270c03d8061148a0f9c0a586288083010453880410022004c4f58019028e0032007c011002602a453889eb053e003a020c031003202a4081814300820a7c035805300ca04ac09a80230b022db4086811d137e158c51740418286040c00680310032051c02080230b022db4086812d052a0f9c2b18a4e825b00c40118583169202a45ba812d080204ac029828f13ea28ba0a3c1190109050e0818019001a0fc4018843908ba117c147829f025604d40a38019053e050c020c0770081051e00089eb00ee008c2c18b49049e0eec5ba82af1375050e01880230b06170c071811d077628845c88b7482070064006810300c30fc4203843907b607ac1b880610c4e050c24084b90a162df422f414387e2101c21c8ba880c3101c21c80608207050c0188bd9004616145ae858116da160c1238019001a0fc41b981ef06d607941b183710296102c0a383bb078a10044d989d113ca0524014810d0aca0464285807d020605dc5d189d8828f008c2c08b6d06e60dac1b1837116ea096c0a389d113ca0abc1898a4f04fa29520a3c2ad057227144dc827d0626271a0a1c019001a050c0188bd907e2102c011858116da128c08685830b862d2421684290236279c4f989d30a4614644d58a0303022dcc511414387e2)))) (q (q (ReplayFast.packedGroup 6 0xca40d5831903462392009c53d0a72004c08b808504cb14e4121855a810b099400983ff07c20212132c01304c201b452f411788f228c2042c53d0a7211e44cb8b8f142d004e2438261022e004c4d18085135e18d44e5426388160f6a130c4a307ea14f429d826107ea004c5d54261883a0f6a08bc04304c2041629c85270ab1010e4cf802784ca26141318980800f190c322862d0b1e001c02140138232004c012ca3f00da268200dc4970035004e0098119131e14f429c848708f2265a009c119004e267c08c80271452004c012858116da01b452f8563139501b629e853908f1009e082802707c2004c1ff84ca804f009c51983fb0a7612345168487176e28c2013c26f07fa045c082826d140e185c31d84c7004e01b44e0426d820a09bc13683df09fe0ffe29c85030ab109b631d84c704f20ffa132c26f04f2287a130c261131628ec1328a2484c309844c0826d143d098613082771309268e2428a5a9343121c523499f947e28a4132898e933b0b442278062803705fc00d499988de06a24cac2db00aa26324c8c20508a2018a15cc539057126361cc837b0e0126261cc80629307082c2f5497f8b4e2c442eb85e9027d06de0db85f281c704bc08480e2804b0414012435f86da0d7c1804053872e014a4bdc75b0f0a1b2c585879091b302c410188d885f70e241d78b45027d0a4621a85050479075619b84ad070a14c4173839315f6187c310842516220bec2a0853f03aa0a442c8497786fa1b1a4bac22515a506ee0fb81ba8a2f017c55844fb87260ccc1d9441b83fe02c20edc4bf03b50fce28b84fa83df088c20d411b8422046a0efc1ef0006110c0ef813c80d70894035406386f6018a018c3f3006124c61cb8931076525ce40483311065063619d818c92e3080c05946ff872e0e6437f465396661792240c10d004607a458343c582e212ec24040778432194a038c055078901a6036806900e229e203ac07700ea29da429c853076925be0608071076925b641e833b101123a647486d68e1f1c3c4a1807714f925ae5448263151525a6089810f129b2b6c1328adc92871c3c557430586da0d7c1824935840602c2029c053076924c6572861e921f086c0d4487586f60df443a490583d2052a14ac2110529225e44b86d689ef05c427b451d8a3a043c0898a1091d30cd436e472986f20ddc39448e191c2043c0888a9e91c32a3c0898ae291bf0fcc1fa819891bb0dec1bb8940919f1fc419687f2917720a4196883080c30e5c030446588ca0672456cb4b0339225e19d86e291270dec1be837910f113de25d84f68e5b0dec1bc872c8c331864371488586f60df41bb88849107169c05948598b4e0472429cb57017d21261cc8aef017d1f863f08333066e208a30ec53902de18723f0c82f065a209a393c37b06f222ea387c06d00e22a6a384c3370f0d1c061da8b5701811bb61bd837906ee2532357c04501a51a0e3d383330f4515961cc821916c106060c0882f0662201224dc19b09360cf62b2833c8c9f175c1db431b87260c6a1e0c2070b4e2c4401183c1005617ba2e0c4af0b811726596854286170c2c3f145bf8b7e193c49a45bf895e1722071c0250b7e038a340c0a5014e212215bc213056d184e3098b52873b087c1ce42ad84460ab2163c671058d16561d485948cbf08bc30345c9895a24c20fec1fb0a85048e09181fd03b115161008544830f16cc2e481868cbb0a2c32bc38b055118be272862e8ca30e2c184464f896625822f7c4430275127624e84c48943081c2f74175894205d2325c89310b21816114820b0c09101e10d8406897318e42a644018cd210021cec39d0971154e58c813f0102154a324c20103c918f62fc8b33012518e6103866d0cea18ce2e88266858f0a1c16382be8c5f0d042ca41798cb616940ff8b1902f204fa0ddc1bb047910be119842e879b12a425883cc8c53022425981868c4f11c415f423184620e7a2a9c4a50aa5174610385d08c270bb40ba460b8106021c2b546078cd209040f484008c0b04942f5866d080117ee1fa813a8907120c2a145f983fe0e0c04480b08be7085411e45eb840e0e242d38b110bd517be2958b3303c9093e10e824e8bdb12bc1b945eb80462cc42a143ed8712250c1f645e7843e2b522d4c5a70161060e2d485cb030517462d38b11163205fc09f45cf87e613122e0c3890b69042e0858109152116f610d8ad4851311d41444479881e11e21d2c3a5044a02fa072c22501c911ee112847a8b2f0e2c154836d06110ce641a88250672200a0dac1b50fe9164e1fa83f30339163619f82eb16a5162e1fb845e880f101c2a64589874e15522c3c211011a03b22a7cb37044a0e9455244b989b2153a0e3c4bd0972071a2c2c53d173d160e175833f0ae70e2c18045258cd21494299821d014e2c3433481a5013e04840a5400d82c20032155c21d0555069610f83a5022a069405f42af8a760aba2b7c38b16b5158625f838d0ac103b62b280ed032d090633482408acb065c1fd819a8ac302342a9455f83320fe417a455386822c4a29bc4e70355003600687a4873f0ea4062437386e60742037c39f00dd14d61d086828a57081c00c452588ce2cda26fc207163100360b3800d0fe9023e17784e10972023a006c23f0019100e11283a508062cda006c4df0486003216ac5390ab1003627e806505aa) (ReplayFast.packedGroup 6 0x2aac2ea897483830dec3c7419d8c2e0eca084c1090c3d066e11b81f4832b084c477401983fe00620c4c2db133104d62f1898081ff2d1427d40df86f610d2042c3370109030e5888b3e80f30dec1d94075873208144ce4073840a114416b806280d311cc02f80c280870e9c317401d858a2ad200bc2d7059a1c7a001c06900ea29ec0398aa6800308a4104823b024a000400b81eb03be065c0cd814b01ce03ec06f83f30a52000c00e804900f2010c07f88f5058a23e207fc78305861e12021ca4b141628dc4c389dd04de070200eca05002d000e001848d14c5005e07f8229024a2c6c20680170056007409a8b05008203ac0a584670572010c024804b01c206240ca819d10ba0594379419d832a06741bd897711022c2c426419d8c9e01ac423419586fa06541cb81a9076a074c322419586fa06743108195130624ea0cec3b507321bfc4cb88c2832b187c3108b0d1306233439c82ab12b906261148467018a0e440c4837d076a18842d389830166074c0d4883e83132d443a2864f0eb1038616d82cd0db5010e00e8043009f0b34168880a8087049407f840d002e08a409a8b05009e03ac0a582b908ce007402180cd112603840c4883f0eee20541038399133906260d4806b043e1d8a070c7590e76050c3a64043824a03fc00b8229163604d40208b05009e03ac0a582b9003a25ec021876b1042207c1bd806a8087010c0b286e68087059437280430d91013e06580c9009d007600b822901fe2c6c0928135160a0104075814b003a2eac326852701c201e413f401d802e007407080790501038600686e0803b04d407f82291636010407080cb00390386114812501fe2c6c00b813500822c14075814b05720074066807903120384480864b11fd06264a38949116a181443940e192d209a40888a9d1532097c54a401d84c2038400e82e308322a7209ac0170452049410482af000204d40ce83f7033105a61f0845c82730b34031410b93061882070c00d003a0b2c397401d801a1c8200bc209024a08a415781391719000609280ff041208a4000832703be07d2000c229024a0004582820901fe062c0fa8017009202ac05a80ce802f08a40928001160a082407f818b03ea039c0ca836b06c60dc4075814b016a013c03c80910602005c19483410aa2156200bc01706962eac1404017868a149c00e87810312005a000c00100f20a7a000c1ed08b60fc41ee8135016a04ac0bb8141037e08ec027828100ca041c0b485c70b8603842f885f70001041e083810b0222043c543410b820e2afc0898a82820f041c08541ed8452110c001812504120abc0cccbb7029503fe0f682090026066429c8559097a14f429d80ff07b509b604e81b309ae087458a426587d602fa131c3930109079e27884ed07b507861cc807082fb0e5c1bb8575012504e60928b29132a04da097c5a71622154a08bc5a71622137c590854082132c3426d41058a2e136a071c383011209e205cc98d03a6018a042c3770765002e26f800b004501b621d828c800f001c25b402786f60e5c32940118022104c1328013023e1474013806d06d2079c29c80c5111d009e013801080db01b40f881e70295010e1bd8142807f06bc2f940118022041429d8265010a010c009853d03e2078416a803f04da0fc409c836f06c20c04009810904c6038c05c89f7140227b413b811681c70dbc1b083011432038c08b40b982fa04bc5298a2d14d609dc05c417d91aa23440be8a3304ee295a131c109002625f44bc88db178a266a084c013021225f408389788213004c084810f13d1038e5068a0704ee25f2042c53d0a7607840f688df04c5010e29085ce807f107c01f401184ca004c4fd8a11020e07840f6811f00220664530817d0086238a008c01313f6263c08f8a11020e28fc0218011010a2992008c01313f6004429e853b08220f6c1fb80e314b5236e0098979025e264a447c88f11e6236c30788ea932f0b3c5804589845a16220eec1e903ba065a134ca8b152209a454648cf919e1fd24cac3f9176d183e0f78b0909b506de0fc81b681af0df406b860f1301262e11a8b54930b08d40a5498183f20fea476c22711d925ae1cb8066929b0b6c478c223133123be0228136890f0e5c24348ed838627c2472c243023d220e2ea8afa90a717641998ab28a6b088c23980590a691c163108b110631194e2ba85428c9f087c0d445c98b922cda322c8830c4104c610181310165190e0fd81e48c77155c069463583f60e4c4ce45638426158a316c26f1525185e307823c8b6b2164310458f85860ed22c0c8ef0c410ec65ab83b08ac701145944537870612cc59142798bf22b5c17e426784f2253454841d78b6a199c0eb8266898b13141844503808e0a52265c209099513fe0b782330a6d09e64b5826f04f22b62265c16f0386066a263c2231261128e3108b110125121e16983b488f317541d7443d8c9e199221cc3a706e910761cc821d10a50ba613c82e88817194c08e440981b2036c0ec43ff844226521fec05708f50fee10d823c87eb129404083bc87d300ac1f740e387d2038a1f0c439087a052a1efc4090a3610a218cc20508a20dec2a14261801a1c12012c52704fd004e012801304c228fa012c48d0026290c01283f904db14f429d8262822f23c447684b511c5021650884cd06d2079c0f6836f13c2)) (q (ReplayFast.packedGroup 6 0xfce1bd839705b60ed21e5c94d11390f261f98818878f20b41cb86df078e0d8c3d143c78dbe0f0e4648b0b12ad0efe46484dd12550d6646384d1115509f61d1847100be136c338801c81d7082c30e81c304fa03ac17f431b8cb22d140424305839a000215ec40d056312144874293859a11b44874279859a2642125c05b048f169c588824684930884166805f1319048e0bc8122848f0014103838909be02cc0f2807d002a19aa0d2c2250a66029c5868669034a027a098c3890b4a196c09884608473187c09641b78b6a04b20bfc1cb0001028600284af164e0ef4332807d010e15ec05080230bfe167a003c66d022a13344764005800e091c1588007065613ac00282390a1a1a8c123817f04f20df434c839504920ed431585e3036e1a42124c5350d4508e63518007047215d2123c6a5047313ac00282bd048e08e426683050d46092435e832d063509263608247860a1a8c14982790a620efa11cc00504f21a8c1be80a50496092411c82470a62081c1ac85910c3e196c1da848f0a850efe351837d014a092c12484b70c6d0d6614986a2848f119c13c86a306fa091c35d43058d520c1413c82070a621a8c1be80a50496092434f83930c6e1644294832b0b4a187c32d808100460ed401582c1092a182434a4305800a0af613c86a306fa139411c8467048e1a62149c3930a790016002867e82ff001433f86a90a6209e4351837d014a1a641ca84110c42163c3548279040e1a8c1be80a50492092c2988699072a15c433285430886001c25e83590b5e008c015852901020cac09f84a5060a104431083b5058218441b284e8800f1a8c13c837d049609243548531014a18dc35183950d31001613c86a306fa00141498536800b1a8c1cc827906fa02941258249000e05fc298820706b215c420885af0cca188409f85430bd2001425e86b282ff001c0bf86a304f20df435e8337065a1b0c15e86c0800f001c149c5310d51001e13c80a50492092c351837d073215c43328293000e129409f86a885271a8c1cc80810a521aa2003c32b060d001613c80a50492092c351837d073215c4332813f082218841da83590b5e02cc14980b10bc616ec1e583c9000a0f0c1df83c70432159c11e8435000d05fe351839902fe09e41be80a5049609243628531040e14a41ac8571082214dc04085af0cca188419580b3027e150c1da802b092a12942f4844305821ad422086be89d705fc35644bd82fe1a8c2b485748563161c351417f8d4609e40bf837d014a12f434c417f856205fc2df85af04f21a8c1be824b049214cc05283970c6e074c111821f0d0e1a3c0e484ef0d3612dc2fc84eb0a3913be13c86a306fa16fc2d780b3005602c40408397049609245c38621076a0b0429980a50c6e0cac2b886650d5204fc2a18495094a110c2208694856309e4351837d0496092429980a5072e18dc19585bf0b5e2e1c31085750d4a13ec34f82eb0562074c058808116a61a642c78694856309e4351837d0496092429980a5072e18dc3528b870c4213ec34f8575076a0cac2d9866d0a9a1654158869882ff1a4427786a2800f05fc09880068b8712fc26545bf84f21a8c1be80a504960924299839706b113a6065867a89c313a427083da8b57070c000452984f2029412582490a5102ee1098045017509e635182790cf9091e1668246896f12dc34d42bd8d760b3412382bd08ce0b7c35842a385ba0d7c151427984f21aa22cac67f072e152c26685948b0f0ccc34f45758d360cdc35245698aae1ab225bc32d0d3d075e0fd837b03ae037a123cb030c02091a13cc4b706f614c41258249014e0e642c8861f0cb609e41cc853106f6029c124824b0b22187c2b4867906ca1a622b4c0cd0d21159e1cc837b043225ba25bc67f0192031c25b86908aa708540ce453d872a1ae2123c24704920e5415d45378496092405383990c6d13be27786988a6b0b3434c44ef859a13ba07fc37b01fe176218dc24b048e0c6c3068262857b088415e42b1856211ea294c4df0712186a0dbc1b70d1d147632a868a8a2f0c5408a44ef8742091c12484ee897b14cc1258249074212f215ec05f0579143627a859481c712cc071431d8b4e0c72122c303094a09141af844307d22d9a27fc02b0c1113e625285430886091215ec24704920e8c15e80c089df16f4236860289c707ec188443583f614c4053824b049216442ee865b0622143421a44bd8b562b5225cc44f08c112de0b386788523135c10e809d00dd08460fd82190521065e2d984da82670a5404682110b0e04cc0cb448d817a02b45a04487859e207a21dc3f306a614d21f0c3e1083f2d1c00c4419870a121a208c249049615a2206c20700c50c0e1c583bd027e020433284ef06050fde2df893312be12d44b343f384460b3c1f5c47303510f861bc848687bb090c000439185b62d92164c37b06760e541648ab30bb10e0e166898886d7175c581436987320d8a0c4c22306f606221b2c37b132d0d8e16d899086c30dec559809285d318544ba42cb84ae110c03142c58052159a0b9c4e302e606aa157c21b072e12e2150c395072623da14fc0f10f210a6e2d98b0d1622187c13cc1fd091e0ed213bc0890a6d09c613882e884e7071427f406d853601b2137c45904e509a6103855284c30a8427c425f81520d920f6c1e3120900c61f8803083d7) (q (ReplayFast.packedGroup 6 0x239419480e9093e0f6a1b8c0010ada155c28d872d04e21672197c42d0ada00042ab872d0a9a1b9c47886ce85ab0b543c64329839606fa093c127065d0c9e1d382518aa20ca20e9c37900d5000600081d28007116412b400186e215b400181250416090c0008327019e09440258137071b03cc5664371800603ec2b6820b00062f641d3853904520494121800106de0c9c19ac0cf171a097c0b443278ada000c11483a701890c8623687b685df14e421c400382ca000a0e9c1d30ab10b5639e878f0c821e1a137c26f03ce162214bc7090f190a361f885fa84570d6c1ec4011974a0042036c3a7085d000e2b6800305b608ac03640b785b21ff2036c1c10c1500462ba847c800700442b681d3016e0bac306800305c60cfc0364011816e074c05a801082770f1c3b540b5867e0bac036c3210ab101063a080230f81004605b856d047e074c10582e50006281419a838d016a00441758559074e0dd45c2806d051a13b41e883e70082131205bc56d052e02dc1f181d30c1a28141058559074e0cd430080e705fe06fc018813b05de130a14bc2e1016f15b414b80b6858f0e9c11f820b11ca06fc07485c701f228141b842978c1a000a05bc0f700060b1c0e98a0507c615b405b8334850b055c3af80570f6d02de05a80b701920b541a6832b047e082c2ac82810842109c14280e711590a1637685690c4615dc3108b110b46104c1f283a7005617dc1948375099a0a14193850f0a260a5c59f84b3036624e214bc4e1052e1f4a193c8270b5a0c9c1b0883a858f09fc163460d80960cd2163c2db058e250a193c91f064e2292270c92f123a0ffc4504321874e0c821b8c5f7065103be1e880ee853b0dc42fb4299824a082c5678b3c83e308a4062413b826e04ec0f8829905390f8e121856c87630d7418f4169845204941058b3d07f205a217fc0e705fe2c92163c157058d074e2b681d3066b033c115c22b073d0c9e1cc83b103c10b1e3dc83350f65074e2b6855703a60c140e6847f058e012c15b826f064e0f8c270860d05c6000a306c34306490b1e0e9856d060a155c06482c68c171dec242875a87f304f41fc81368c03025415b41d383a60adc02580950682000c17185830a420a0a2f8c2c508b1074e2b686010be2155c07d83e5171a119c0e9860b044a125c0d4460b8732182641f87d5079620520e9c6090e4e074a304c8bd119a229c46183950795180e1cb877686df0dbc0ba81f483a70e5c0d4864f03a622a44ce88ae8c0315b42f88557058f055c16345ff86f60de449145f785de05d41edc3e707b50b1e3e1875f0f6e0b1c3da45f58a4e2ed228dc5270a360c922f8c0c90ad9151610081ff10e110ce21985448bab081c2ea45ef80be16022f4c2d111e11756336897f0ce5068e28781a30a2904260848b028b8f15442e345cf898215ca1aac3550109171e13781e68b7f190419b843c8b77160c1fa858c8b6b0bac1a08b928b43188431585e30a19167e39a88f10e21167638688f10e490a7614e83748043008436e459587320e5437c419b8a7204940cd4587801e156a00ec395003916061cc87008aff13941924575824e04f22b6c55b001e034a2b5c7bf066e1ee22b4c3b70766265c1698399116d0f5e10d861f07ae18aa2b3c6fb01261bd22a6c5f50db1116e2a686dc88b3116c22c83da8a9b0cdc371454b86f60ddc399433d867a126c284c2ef06510bf625682fc8027004c2844271953a09c43168ae68a7f1fa40d787d48a7b024c415453b846a0312271c39510410a6614c8002887f10fc137449786f20dec40943e5859e14ea01fc1f7007d084641e83371055037e40e8337102d00261088669022a2c341dc80df03fa138c24b83e501ca002229dc2d3101514de0d787e68a6b0b3c169894a886f2bb421b85888a570b4439545298586220c0f74275826e04ec1f88274896b12bc25a8826836306cc0d8878c8a3b1f8441643fd829e1e8a163c05707460ff423682c68a1b07ec2e88310826b188431585d1026910662958b47083113e60ff80b289df110c1ae44eb8bae265a24ac399092913a61f9841089a316044cb44bd86f60ed45a285e48903169c24044b7964e16c426d4495872a22fa242c3990afe0782162c53b16bd001600282c48017001400543cd800a0f32220c0050c1510ee002856a801300140044435800a1672208c0050b410fce002856c82632c340984297889e0a5a1e4c4a50a7d016602c82bf8dbe059c3f9405980b220b20bfc3951031016602c883102fe1b7c1f9881916d20d9408587a280b320c40bf83c90aae1eec1f9882f0dbe1284406820705b60dec40c839516060164238840d0636187c3108443104617342d382bf00460a140158656879320c436f87bb079220ca1f9c0c90ea10f261bd83c8879708044ce43c7859e10ea1e1c37d111105fe0bf80d2877f13e42a043598bd61882156c16f021905fe41682ad0dbe0d64418876f106605fc0b2878882ff0e641bd8557105e0b6c1b183b50f46188458885d902fe1f321acc6df10621dbc1ff87ba85970bfc0ee84a5016a17bc29f42ad8dbe0ab44628b0b12a90ab61e380cf0dbe0ab4092822907860b2c200861f07e50b2e092839707e60b6c30f86210cd22c4416581d30402152c4518001039a070c1ac42cb83ca0b2c45c42ad877e0dec1e583f30c3e2c3415683fd1249) (ReplayFast.packedGroup 6 0x7e161876a801301fc069807f00120de41688399076a189431f80010022118c151801f00da12f4072c1610dc901b61cc83b50c3e2c3400086cd0f2e0aac3cf401f8aae13d4036801f08ce0b84249824301e22b7c28381110f1901fe072804f054e0de41cc83b50c422c4403f815f03a61ea2153c011001203942ae82df08ea011406840e5809e0e640728379076a188458882a681cb004402780cd07ba0de41cc83b50c42169c10580e50eae1f4c27c8169805605a2072c5eb07961d0a004c0e507320de400487fb025a188458881d3107d00260278008866b057c3f7400981ca0d3c30f866906f20c34537800881cb0e641bc833d00020b441da80e50c421b9c3d585a308a600dc19f40e5867a0004008839906f20ed430f82e10cd2118c53782a3066a090c56f80e50fb90cf61cc833d025a188458880cd0eb212e441f433d809e0d3c30f80110c422c441148401024a0e64153c0cd067a0a9a1a7c39906f2013c1da4009844a0e641da861f0c56178c3108b1100a606a440f80090fdd0cfe13d8820867b0de41da84bd0c4221643ab43358486197a022c213008a2ca422e832f8426049402283f8858b04940ca40a3845e02a41098125008a158c16283f90331004e051801303290be617c85d880770e5c23c8548802300ec00887b4820b0b6c21e831880230044000803b0db205343ce401180761ed401d8011065e032c1a7835310160b3423881050e4d0cbe01d801101f2032c3b440f98442013c07c425f819a1d2a07cc58100be202a01dc04f01f20cbc01d80370f82022e1bc808a80770cbc07c803b0022097c389432f81f200ec0008792855303243ba40f9802200ec07c814d01f200043d48379090a0aa4064875c85e71e9c19b87a08553128439f40f981f21b9412fc40b097a0e6436480c90d8d03e600086cc80770044066803b01f20044065889f1086081c12f403b80220334008803b0aae03e406583790552180c1da42a986f2188458888f1055100ee00880cd01f20044065830d05e61cec3ba803b0ed50bce465884b089e16b4206428d80761dd207cc01105e602f4008828d0aae03e2194c5e50f3d0a361bc8399076a187c58684db00220334146820906f20e641da86211622207c2f283290f3d0a361bc828c8653090c018874c851b0e6414683b485e71f04066837907320ed43108b1109721d02163c7750bca1d72146c61f161a136c05e86211622207c14685d90f950aa642784b911990a9e39f84b90f510a8e22784530f510a763d9833b0f7d09d63d58b69104103e61bc829d054603e430f839504e90a8e3348b0d053a03e426d81ef0eed0a763af82998f6e050c3e1418d831a201419b87fe851b20743b984db0f7d0a0e29a852a84f30e2c151427586f2163a05cc2db0171041e121810683270f942a640138326004a131c32d04c509c61ca8278826707a4099401b8a0a006a137c1f70a8909960008058825f081c09740b9873202e2130c21904c909461bd81fb03390046027801083a7113c0fe40ef8c3e19a407787b68023074c0088251073217fc1da862116221ed432187c080230044128875e84bf26741ca889a84a305540e9c7b10022074a0f8c395073222c20e9c7ed0fde1d941bc80e9844217ba045c4bd0bca115c1ab82f280ff1fb43fc84bd0f310046045801100fe03a2093c20f006103a60748379072a163c3108b1102aa04663a084b90f8103e6478882081df16f43e140e982aa1eda045c01102aa1ed203fc0c70ad900ee29880a5050e0e541bc85bf0b1e187c31085910b4e2c4401184df0bb204fc01d807f0116129c2cd814880231fb41bc87ef0f62003c3fd822307d500062b6801107ba000407c856d0022033c02580f3053100062b68001002203e42a680e901de1b2436c81d30dcd03be1d3853905d60cd2074c56d00220f7400880fb01de15642b6820b0022000422d81190b2a1b6c16680e901520e9c114812506de09445c64119800203bc2b6801108b6082c36d8395059a0324074c54b076618842d38021024e17ac07440ef8ada004411481250002155c2a586e70db603e40778b0281f30ea42b681f1002103be30f862108022c440774031962200c2077c5670df900c65658480802f0de42f440118ada005c008855904160e9c21b842f09ea103c018847d11da03ba00bc0170682004407c4017802204642b68243000200442ab854b0d9623a400b82e30b3a097c293827084bf23842fa849082330d0c07ccbb5092102d623784c6802303dc00880b50ada03e42ac851b06860a0a07cc24304160b1c07c8427023200c4137411f86ce0aa205ac0f7023e02d428d8558816b15b411f82e30002005c1cf82710169047e2b683e30022155c16380f9023d049e37586f106c21bba08fc4290c1a0a32074c41b0e3102d6386871f0dee09243914031824e11f2008c0f700620b84140851b000215341978595002209fc19f87290b3e1b6437186cf0db614a4373401185c203e4153856d074e155c29c832f019e00042ca83e30416047c13a8413084e2eb405a801108ca0cf2008c56d041608fc14e80010a9a0e9c39683b50c4615dc0088589099a13b4130845b0dc61c5c287401184be0042018c0010a9a0b84197859506e215642b683e306e2281400083a7170a03e427680e907be00c436c86e507961b42074c23f0416))))) (q (q (q (ReplayFast.packedGroup 6 0xddc14987b682d30464195875f07321ec43e081fb133a1ed4077857f08c904663af83990f6208643e0842f06f607ec03c825102ce267431081ad0d9e1ed401e8b11008e039c1658b2481df140c06940eb82861eda04cc04101de1d7c1cc80eb019a02643da812d0c422c4408c40998e821efc04c829d0ad611a42dd87c081331d041be80410ebe0e643df80ef04120ecc31080990f5e05bc0e1810d0f8102661be80410ebe0e641d986211622169c342821d10922e6404c839f0f8103ae0b4828d0ebe1efc36787b507260f94096837903d6187c31087c3161a2c4412787af0f82061408c844f079203aa0b4c0cf0f7e0bec000826503e60adc234839302d202041d98621084a1f0417387b885f71d7c1cc81858d9e1e4c1b187c082d30dec1bb892881df010407780090f621eec3e086350f6903be07787b102d21d7c3df87c10f720e640fd831a82d307cc06840ef885e1ec2020c0ef02d2010406587b0808305a43d684ef02d20bec02082090f821b3c3e1837b072e0b6c0648741039e0ed43c9861f0c42099433482ad03090bee27781690aae010636787bf05b6010400487b50f7611a41bc8393075e188458880c9023101063df86cf05b603243e087410b7e073c3dc87930002099423483931556103417d8621088612942d3804109d2137a1aec35d06e913be0b480ef0f6113a6040802b0b2d1386310826286db053c39f435d86da194218ec37b05b610341da84430c420c741ae44d98046118401584ee899f073c3d04105820a1cfa16ac62116220b52266c10d0e7d05a6007816889031c6c49f836312110186199806082d303bc240816901961332194c32910151336063874682d3120407781690192055c36344c786321b32262c32d0e9d130e37883190dd1120624084bd8196156a259c7e50c821f7a253cb110b4e081c01184df0a8600ac04084430b2d128608187d6893f0c643cc449181961fea240c48106fa055c3738223090711cc07081a889030df4410847d81c223c223cc32d105511ae195824488d30ccc3dd418582061eba077c185018e05543a08155001e0df40778b030f6d11963dc832d0f75118e08e87a288bb091441844598b7620fa22bc5d716061d32229c15f0e7d10f616e824482ff0e4c0bf4439871609a221bc37b06fa21a2030c4cf00c1014e26c8052885f057c3c9418584760612214c15f0f55109e1108ad088430d145b3828b054a162c13c441380ba091a091c66d0cd2048a03dc2dd00f509de13b857d082506660f481710331104e0ff8628881f11ac23483cc81b716c412740d981b2036c04f42e9895e0804174440b8e7602743a243f5840e081439f42fd8402081c3a142e785ce0bf21f5c46f0b910fa625682e715f10f9e0aa814f0f310f8e3df84cf0f750f7e39e81b90e850d5e1ab87fa822f081c08b42ff8c1e1d320eec0e7164a0bfc1fa81dc873f190400542b9849e11bc15c439d835e1d121c2c15f07390d5e30787ee84fb05543af427b8e8e1fc404487c6807b00f43bd81630f6106160c2823f873e1ec20c2c15502d3055c36a403d82aa05443bf403786ae203c41b80370f4a102c3a980cd02c21b8201bc837101e0d5c01b803d0dc200343e786490cb605a441c80c9047e1dc426e87bd024a10020b4c80f007a1b8441b844f001a1f3c32486630ba60e140b4802b04f6206a0b4c03706ae203c01e86e1106e00343e786490aae20d40b2878b0cc2172c054820b09fa20dc25782010336191c0b580dd030a06cc07887e2807b00dc0668356806f1d4c1ab8837101e128437080cb0ee200dc1ab8837101e113c0b483ee806f1ef413e881a806b00f401b80350e7d00f6363803d0d990d5e1ab883687b7057c3d443578fea203c1ab86670bc605543de83db02c603c43c543db82aa1ef422781fb0fc617cc01f816702be06d43e786e10f4a039c1078125058a04dc1f4875287b301f400543d18152084c0cd43a982c603c4365439f82ce1b3a1cec1670d990dc6585881e853f058c14f43618f8203c41b0436f81e2058c3c14367907e142c3f3436182c61e3a1abc8370c861fd212ac25509d10d3e1008062867b0e5c2d285a70b5e19a43108667166e120c1da406f843a135c03742ad838a0ab2197c0cd00b10ae62dc867307390a9e3578294851b002402c40e9858603a2075c233041e05bc05483e701d623b20aec393072a2562008c1c3024d0026004828d0fda057424b82a7009e002414687ed00220cf43a580a9018e1da41cc83b50c56178c0af879d065e028c57887db057200fc3e4433f82be1e7219ec009054e0a343f680111026202c58182710c4218ac3ce85e30bd6083c3e4850d001e1da2153c009102a002414687ed092e0a9a0aec0010db205743ce42a78526202a146c009051a00043ce881304e2202a146c04f019a0024146879d01961da41cc899110250a3600488930e96004406587690732082c02783b50c4217ac40940a1964e196c58683a5014211ea061c0c30c41022e3ce86d916ca1d2a004c0110012007e11a839e8013002400f87650ed61dd41ca807f83f6267200fc009003e0004364875d0eea00dc168808a803f002400f8557019a1cec3b582d10ee60c34146401f803e0024000875d02c21b22036c0cd0e75007e0088009003e1ddc1cb877506f20ed425e86210eba033410585eb0e75) (ReplayFast.packedGroup 6 0x5ec1b3806f05720cac1988207031210f44ce828c8313202428587d882f70f0c3ba87770e76005c47880b50ed2046e160846a81df03bc131832d0c3e01bc33484c90eed03de2ab81cd07260624142822702de03dc2d2861f04c605ec2e1811b01020f0c1da846509be0c6c363428583120e4c1538367161a0dec30f80e107690626364877503121dda04dc4690eb9014602885588017187c3108b0d0482169c05f825b0d561d6441f809b001507ce1e1848483ab0ccc17d417b8dba137441540f7961a09041c386e680db0a140bd405180da021401883930132010402881d506ea0f0c0f980f7052b13ec096881081ef070c0b782090c3e188458684db103e04340a880f70e7907ce0208031010a01b404c81d5078607cc14a8b5709090a5604c8031010a01b4020805103aa0dd40f982f10442136c40e874d103e1a5c1f541f3838605bc10488ed0122126a0eac0cd00a3070c0b78209072610fc30f8621161a01440ea822105ce0e1c05f825b025619dc372824b0d8d07563ba810d0e75014621f81c3041202a40ea861d052a0234099863101ce014417381f2875b0ecc1db837b08c90b9e30f8621161a2c441c384c70dc907560e1816f04120c343f083e70c3e1884586842503aa0e1c37186e50a961b7417388ed0102126a0eac7730d921dd40f9876d0ed20f940ea40ef81de1db2037c22107260ecc424861f013a19a426487e880db1174042803101320104037849700da08841d682f1019a123c04e8849083a0ccc57e43ad819a121a036c3930eea1da44ce820700d901be04280310132010406683750442121c178848f049e0274586861f07d212141a8837b075a01bc41d448f8d1a1f943f3874507d70ccc1bd83ea890f0c343f083e7110a2124310840b013a2c4425987e686eb03343b982990eea1cec27d86210b4e2c4401183750056123c2744465890e1b9222ec0410062026422e84fd0c3e2c34153846489fb125c141c3e909f60a0a22ec0310132010422e80ce890b0fa4160839309f60ecc41d846b0ea911760f982a7161a187c21fc0e107d30e4c55583b506f620ea1f3c26307260c343f083b306f620a2153c24f03c21b4a0f9c3930ee61b243ba82db06660dec1b183b70eba18840f982b7084a0fa43b64085810a00c404c8041054e0342165c765049e1f5a153c2a703d6055418688cf05961fba1e0c15f0f410c9e3cc87f913220b6c168837b06321b543f686650a06175c46783b285731d6415c8744851b1f6c285881481df1f7c285882a810b0f9c04c4031813201040778085051a09943b78399006220c4168844f081a0c9a018c76f0412203419783af021210fc43f83c1039a25644b580310cd90f0619783af078202d4419443f865e0ebc084826500ca155c21f83c112ae1adc17d40318062255a21fc32f10fd0c9e0668750851b010404c80ef010a1dbc146837d029e0c9a1e0c059065614740c082dd08b90c9e0848910851b0164066814f10c1021607783c1010a026400480cd051a0f641bd832706560924242843f05d60e2c27e874c887f0e6421f820901be0734282443f887e1d32282c87d12a600c43368b3a890b0924195837b00121214175838b06da13f618f81170cd912161cc836d102e10fe2ea831e864f0dec110839917320ecc02f861f0cd20c7e4b58820851b002406680650aae0e9c242804903be0a34193805f087e0cac18f80de887f1d3434b82fa864f0a341bd83a70aae00241108b9906560c9c18fc2eb071610fc18f432784420dec5cc810901bd0a3600483a704420a34175838b087e0c7c195832709f90c7e17583a70b9e079c18f44fd87320304586861f17320edc1be82cd11010a362ab828c890b00242ab822109fa0bac1c585050a0e12141bd839901822e642d9832b022e1cfa283c5050012155c27e838b05d60e64283805f06da143603985bb0ff911f61bd839908f9141e1bd8221073203045cc85b30656045c1b645058a0a0df40a788628a0b053c084891289fb0884442814f05e62e64242c05f0f3d11f638283b2851b2214110828d064f017c40f428d9732160416680de810b03bc04c8041019e02142ac8561051a0c9c23e86e6864f038424240858012033c50283a70a720214175856f011a0a2c32884c103ce0c9c2c440858aae02141bd831b0793092436d4085800208841cc83c901822c3430f8085029e2452042c085107511960ab86c8878303bc04c804108ca11a403680cd05321dac3ae8775160618841e080e709d305443ad448f83960772234c76b04e21dd2232c001029e1d72217c31911290fae1038399173221241d98b4702310f6640f860f107d0a361bd8377051a183c4b243c980be015439843c386f60df43ab429986f60df442640ef81de0a6404c43af86f60f0a077c09902aa03ba1cfc841063221321bac73b0eba176c3ba40ef8012010404c876506ea03bc068437591ba04243f7420588a208141f5431b85b6121217dc37d04420e644248b990766016c3108b110bb6091a165c4db059a2d8a14ec2cd05ae22ca14cc1550fe50a361bd837712a107ae0aa8764830b122424785c882330f6405840998f5a046404c80410f820dec3af8557053105a63c982710f6d046602080d100821d7c04c811902d21f0c0c280090f761194285811b0f5d0616020809902d21f0c3d880ef0f72)) (q (ReplayFast.packedGroup 6 0x662048c76f06621d9a003c1770016001c04880af0f32058c0798778815f09c419a40918f52057c3fc401b859a207a003c01b000e03b404880c5065e033400f80af06f60e6407b80e1132210743cb40f7873202745b583630f2d031619780cd02ee002c1148399018a187c1d688bb0662076c40340c5839a2c3412787e702de155c120883e8123001c06680ed0036155c2b080c506f60e640708991076a1eac3108b1106320242062c829107e0ddc06240ed803e026a003c01f01a2007c00d85570786026c00387ab02861e7a003c01f0136001c41f82711041001e1e18177001608a40a180ed07ea0c6432d8b11000e14943ee40ed878603160a1881e81231e843cf8377028501d60a187ee8037006c24b801f00ea01343108b110c3e2c34046824f012202be0bb80fb001502463ed87970bca1f9a046c2c70ed101d6004876f101a1e8c03a8830809b0e4c14a4035806a1de40b18798806b057c0ad877e804b002440684630ea1006e0bb800b01f6007c00d808d0a0603440bb800b004a0cac01a8091030100d617585590b9e00d2012c177001603cc00f801b011a140c068824301ee009426080af069610c4183808111c20132057c08d004a130400f80f70036140c0688243020a0b7407683f10b260a94040802b018a02bc1a8837b06fa0ebc4378291111502be1d9861f0c422c342d380af020e043c42f827110d9043e1278750820f2224127886e818b0a640628b6e820b0e4c24a4025803e006c046850301a205dc00582090452090c07b8559050a04141a58431004a07b417a4025803e140c25288e10542089c0e083b30c3e18845868b11004a04fc47e824f11cd041616e8281085614641ea845f045503de0bb800b01e605dc005801f0036023428180d10412090c2ac838b006a13042c18b4d086202040268107031603dc1db810507320ecc16b8874820b0a741db40f7803e188406283c30b4e03dc26687a881ef0e6449a874900e61d5a062cb110b4e0a641cf84a70162080c44c404d844e0704026862107660e641ca8890809b169c25388d8806b00d402684f701ed0236046801b031a0cac048c2dd04fd02360bb800b01e6006c0468349003e1574066824301222ebc082409185ba0242046c0c50aba090c00d80cd003e02341a68431020b2384442875b07320b541d9409188620d3416083b711c20b52046c08d0aba090c00d80cd020a02442c94105803603b616e8280811b05dc00585590aba00d41d3804d0b121424144404d846e15442768128806b11dc2788588803700d400f80cf011a05dc00580d3140a156408280590726006c30c868306660d8c41d401b82ee002c0798177001600d400f80d3140a033c04682090452090c2ac810500b203b409980fb02e2052c0268b8b050a13042c983070696097400d816516d62a040898ab8803704440878a95154229fc00d8aa2820b0e2c17582ef0ca20a2c26084bb03ce03de144858881df0bcc0b0845a806b00d4062c17701e6002a01ac177001603ec01a845b052e0564179404d872607041d9861f0c422c345888025049e1df201ac0ef003e1c0c1db861f0c422c34588802507321b2c01a80c1043a234c18c88e6806b015c46b847d11f50096217888c803f10b400f8177004a002a018c5a90c41007e00784bd003d008e1cb815c803f007c0048193092e01641c983b50c422c4401180350559008e00f800900b20e4c0648104803f007c0648586803f03540bb800b01e610b40118177001608d42ab80fb003e07a40188985166a0662018c17103d2261459a8b7b009a197200fc177001610b401181cd0412007c2ab84bf05ea157c06280310a5e14ec1a282e3045500d624b83b50c42168c045803505460682011c177001610b40118025801e0c142ad4023804a008c00780cb001205fc063817a804b008c0c9802505ca00241a3805901ee1c3c57486d90dba093436b4025804610b4170802505c20a02094c1290295031646f82f48047003c25e842d02ee002c0118273018a05bc055823501aa08242c281c70122132a0c4c79702061eaa08fc4a10ff5008e0078022820b0e1419340f7865a0cc43ff402380460316064855a804703dc1c9842d02ee002c06a83050412073415c83ad00461884015810503d2035418282350296031459a8b3906b6047a082c1050d8e043437241058312041215cc30d065a22ec3a784cf0db90ab6194881e823b1cf43c1811d0ef10a9e101837d0161008e07083b7004618820f2c33f0fd905ee0f283f502f50a3641d899d1021079624b804f076a1884588817b06520794138879c82f7125c41f881f05261fe2011c17b00460416082875682f72c442d3897702f6130a011c6210b4e187c334837d0066008c483810312350a1614482ed0b320f14144422790b6215c13888508313169c5bb810d0f5105ee01189710e1503de02c8177003e002a077c16502b61b32042c15f0f4501be166882080a3053c3d4403187a60f3c280400b80820264018808500a2155c0e6839301ee0194037822702de03341e180ef05e205ec110800b07b20e4c1da82c107660824084812d0312001c156874c83132054235875881df0f0c18680ef031208241428007016a0ab426242858d561d6423c82fa831320fc45d80b481df0e4c3ba87770e761db42ea84c880df0e4c06683c301de) (q (ReplayFast.packedGroup 6 0x4b607686d0806700cc2fc89168247169c27c41138cae2bac1a2835e81f3060c20d40e986da1d02059c24f0fba136c3d740b1818e02c400380b30162001c3e580b1000e1d0c1be8293001e1f52059c0cb0f8d02c6007801d818e007405980cb016206f4100837b002a1fbc3f88b03071618842d38b1109be150404084a509b20c22059c0cb0e8d0076058837b072602cc07480f91042007424481d281f30dec1498b030292085414f87e881d30dec059823b03020ed4037821b055e18e44b5832081671d64149874c80770c3401d40b1818e0f0c40f8b030c56178c03f803f013b05541b087e680ff032c3fc404f8f1e03c43f3404d8526207a01cc775013a20ea017c0a50a62048a014c7e501fe1f9a00ac009002a0e64014807f005e097c017881303b601fc00a839900721ed402783b5132218844c1879c807300bc0ed80f9002900be003807f002a0e6401787d3133a033417e402f802e01fc2ab807f019a00541cc83cb107602743f382d10666076c02686230aee189431f86210b4e1a9c058875709f2106c017881f01e2110401c878e816300541cc80b101d20f2c40f4061903a03fc40f4017802a005c1cc80090053001c0f287cc802f001c0ed807f002a0e6400b822900521f243ea8113044a018409687c50fa2187c0e48606805300541cc817f00fe005c066807f002a019401488130e9601f4302879c80530e6401483cb0eae06dc3d4402984520e6409284010471005e00380290f921f5400b8098805300541cc817f00fe00541cc80b3040603340144203802a076c03280170d26204c2378b3b040a100c336824b033d079e41f80ff107901fe003807f0fda1f1c00a8399046d01fe00380150732079c3e4807f0fa5079e0f38015073207dc0f280c5048200541cc81f703ca031410183cb0fcd080e00a839903ee076c0f380f1009e0ed431585e3062206e41e5878e83cf079c0aa809883cf00541cc822a823b050c3e540158012001c08e80cb002905fe0bf881483cb002412181e6802b001c0048015023b1da43b7876107260f2c3ba4015818e005208cc7f1010b06f43fc401581a2001c0048119002a1f1c3a187c90f9a07e41c9899d0fa500561018009002a021400a81e508a60e4c09681b70c4218ac2d385e3007e1e5c0b180f102390056007801484870f2c418424186de1f6a00ac98b08ce07dc00a417f879620fa08cc11902fe080e3f68203072608de1e587f882ff00240bf822a846b05543dd422b82aa02ce3da80b187961f02014c74b0e82005c3ac4015912608ac00a801d058620541578812803b2084157881e802b00240bf83b5121e187c310881510661aac41f88210b9a169c5888287003a02cc0588543027e0aec01480150106112c22a84ab04a908ae44987590456243a113c7bb0f8203fc3df41818c3e188431586690bc608d40c087fb0eb2089c41f418184de07bc3a687ef0302207a11ac62b0bc6188413787b10e821f0c0c087c080771f0c3db87bf07c600ea115c74b05861d3208cc00b00821d82088c6210b4e2bfc30f8b0d07722c4410c81f907320df40a4813f02220bdc08c411186fa0442113c217029307fc31086330c5501762a88322800b001415a805d0b2210ec18b8499029106ee0dd8b17167d06160fd837b073206141588062811f0d0c047420380121fca0f6c193006d079e004880c809f013c01b418d831a0ce20edc497006d002e0bb800a83a70df415e41cd85820ed40d0c6210b4e2c440d040a9863a02a2050c3ed0141071e0e38736830f06cc0b681870555068626c811680fb0c640d0807c838307fc0e041c796d2256a0e0c377011200c20d0c1a10cb500c61cc80310765067e1128b99062a067a0cec397033906161bd8184837b128c131419d84360672083c941020e242a0ccc2d30331069e0b681b3034d03de097862081d30de4074407d87320df41d980b500f900e620b81bd0a261454269840f079a111c249402d86fa0e641d986210b4e0a9c0418971005a00e431185770c4a18fc20e81b30346144c22083f3096212a426a840f08221124249407d8c3e2c341d286210b4e0df410182a712e200e403e8b0d014e14cc11280d901ed068658686690a2e0e92062c1af0189043e383810f0e39066620f83b48317224c1c9887910a621da0c0c5d107f500ee199803a82bb0b6c0ae40e38bf2169c310833706aa038a0bdc103118200fa0b8c5230cb500ee166846d00750576166871482b305b40d9827682970cc43f9413382b61e3a094c65b0cca2c342bd80bf02332c3429880a70182036408c409d86660272088c219040e14c41cc80a70766159442486210b4e10240598029048d043e138871a820f09c449e408f811e139416f83bb051103de0a1800508f5027610e809d05220d4442440c5813a0982054c1170c41007e1cc860280270dec1be888a800f001c0bb800b01da007c06285ab01a208bc09280a900250316062800702ee002c076820f003e04a40578009092e013c0bf83b50c3e188458680f7008a0f4423a81ec81ef2c4424b8009021e03dc08383b9049e04442054129818a156a089c09d05a21072088c7db09721f9a087c8310bd61d42083c76903a61dd207bc2cb0e8e1fe42f585b281db007c06980c5800e05dc1ee800a815f08dc1078049015e077c0cd40af841e0494024813d07f2) (ReplayFast.packedGroup 6 0xc3c5888409033e1134222848b0ae2150402d81470956101421a401b80021b9a009c7c30003001c0008029001e010c09580650002004c21b80390fa61d843a187cb02222c0a009c0010036004c00a80850051004e00d801301ba034a021c0390002059c3684039802600043e3401b800202640aa80010026002c3e34001801e0002001c37b002a2c0c40b843d0ff9000600d8051018e014400a8001009e05dc0018079008600e4042823480f3000c04e8051002a0e3c000804f02ee025404d8039073213941e080930cca175c03c832b0649000e04e8051002a011c00081f7009e05dc1c980e500060214076809b043203140af839300021e5c3cd80f106621de40dc8250810b011c10982c5071a2ca2001c09d01ca0004001815502d1000e000827d00a200541c780bb0102013c023839306f6000414d80b30466139c07481ad0356021408081e9000503a610c839306f600540fb81d704a20c44252832b0662178413c836b0ff9039604e81bd00a200541c7800102ee02541e0409d80a200040fb804f01ca031c021877510620414062809c81cb00041ed8051002a0e3c0bb8095812a02ea028c00102ce0144000815501ba1b3a042c23302e5000600080c70026021407480e4810b004c0008015008e084c0f880e504020212076c2dd084103a63f782710f3102163b287ef04920b340318b2f0f6100060278085008602140008013021e237408380e50126199427587ee81bf0d8c3cc40dd875614ea042c013057e0e4c0428481021e0b3c07289910f310216009804f057e0e4c06780850096037c16d80e506f6080406e83b481cb004c3fc40df87261c7438d837b04020b3458180dd80c618842218b110a821294089408580260afc009839302ee033c3008085020d033e11b87ec8187169c27040b984ca0e12030c79916e21d1a028c01301a5013e009855c80370344009c0510026005406580cd0036082c0248125015e04f42218557009e1d843e987cb07320bf409c404f80a2004c00a801b0092013c0ef820b045a14e409281f502d604dc06e813d088603341e180610eaa1d5c3a281b3040212bc21940618026005406680510036032c0248125041604f4221804f03be08b429c81f5015e0fe424e817502d604dc06e81ff00c202e407981b0817307fc1e180f90102194410184b5086501863f387dd07061d8a027c22d005b03f406f401b8aae006c014c0070f2a1f4c13887ca8037004c00a80cd005200b401c801b05ae0b343fe881d0e9a16ec0718816805b0b3403040298026032c04d83990186004c00a80510196026c1cc80cd07860ed431085a70052080c3d486a71076207c3ab82a701021634403833b082a056c016804e805300a401cc7a3106209c440c40298026032c082801300a2032c06187a9007200a407881328027014406783dd017203240288013019e000402c839302ba082c21b83b50c421f4c2f58742817303b400980cf00a2049436880e50fa61d843e580570172110c22782570f9103960288013019e0574368800100b20e4c21b83b50c3e188458687d3041617ac422824f10ca03c40b28854819f033c00980e5000e1f4c3ca81cf01921d0a067c013000e1f4c3ca86d106d21d8200cc1c71231004e2ab80cf019204c41328393019e014410580e90026224c0c982830c42169c00c883b040226742f5818a803303fc00c817e80270e4c028820b0306004c16d83b50c4220ec2f587548307014409284230156082c0cd83ab02ee08b429c80ff05b62aac31085a7078605fc101841b09f20e2c040802b07f2037c24e817506b904c607480cf01920f0c0c080f5026220745b487a682632c9c257866506e6175c581879e81eb1ea45b4881e81d3155c07480e58d9a04c437240cf8aae03941328393019e060c07a820101fe0a3207ac05100721f9c07881650f1d033e067820d02ee014411680e5000209940258125020a2cf409b80e108862b342ab80f501be00a41a7803881cb155c07281d505b6030c1cc809a81870dec4c883b501861e9a0eac6cd026309c436d40e581ca1ea200cc0191025037e092820b167a077c2f8405181be032c028800101be04c42ab804102ae089a098c0df008201442ab80e98002060c02c40df80a2037c066800101d202642ab822681d3014406f80cd000201641c9800b01d20dec09883ff05b61d8442985570ee504c606683c90d9103a602880df019a000402c87750dca0e1c16d8b0d0c3e2aac2ab883a81bf0f0c07480df0aae02643df8b3f0cca0dac3db40df8a3e03a400580510aae0f0c098826501be1d8412487ca81bf037c3b982491039037e59f84af0cca175c581876b160600541cc83b507660b0419580df06061d320dbc2450ea104c609887430ec21a240ea87d082630f0c0db40e987861f043ba8109103d014602880c900a204c407487410f26073c06586ce81d3014406580e902ae1b32074c13104e203a40e786da826301443d4816101961b92028c557013605a4110805106f6079409880e9019a0384036858083cb001c1144131813605a4028821506f60e640f2863d001204c42868816845304243e5421584921e7a098c13109b505a60b487c084071d5c41d80e31051079611383fd036f0184084877301fe1dd20c1c6e501fe1b8a0c0c3c30d8e1d5c3aa84d10e9905fe3ab80ff0ea9)))) (q (q (ReplayFast.packedGroup 6 0x2c431087770b4e2c442d084f908c2176c3fd802b08862cf43d54025808200a4000882b1066070411887768043008403c8033072e013c1be83b30c3e188433485a7162200fc03080950bb2026402c8025071604bc04686e281330004081818916ee1b4a030c39706fa0ecc30f86690dca1f9c5b8810304ca1ea201fc39706fa0ecc310862b0bc6187c334803b000200fc03785d101ae018408f826480df1fe43f381af01ad013e0198397004201ac1bd8201076618842d38b110a8212940278059004a0bac02883410ae501461cb806b06f601ba027c079006601ac1bd83970766187c334803b009d00ce0108001008601041be805b00a20254019805900120bac1a0838b022e188427183b2812b002c132820b06b2025a046cb710f4d0146028826500021b9c41e85ed0f5501e607d800a80df0ecc3108b110bb200ec3aa406b80761d5a01fc6d5007e1b4a025c04b0e8d00ce00083930dce2dc43d54021807622140058033072e0ecc310862b0b4e178c03581ff09f2106c2fc802b00f2008401385d103a2110c4c087a1167a09ea035c03b00661d3c01d8885072e0ecc31085a702fa01e2019c041005200cc2d78667000214f441f40538cd2013e0818744809b00ec363404b83ee00ec005819d01e20f7a014c0010051010e01d80d48067099401d8043000200cc3734041807601b2014c0291055009601d82650049005e00b803b8076059c025804d00820e5c01d82db009e0dec1b187970c9e11b43cf404f808200ec1cb804b00d60324037404b809a0104003803b00ca099416d804b0fa61f141bd821f00a5012e01d806504ca01041cb800b00020b6c027804b011a0dec1008063076a110c30f8b3d0cd2047a046c03b00ca099400087f906ce0aa2027c39703b60ed430f866902061f9c1e587da809b013401d8041072e013c03580c901362c2c3cf8363103d01be1b8877480d7037c3fc404f80d6001c005802d009e1f1a016c22f009600b2027c06b009600ec0328265001608bc0208397009e1fe4069820105b6018c22184f30cad01ae01d816703b601041cb803b00ca07b41da8621162201ac037849f0ff101be03581db00820e5c01d806503da0ed43108b11011a076c1cb806503da0ed43108b1116160ab2035c03b00ca07b40ed8041000e002c04a87c700d601ba04ac00b024a076c0208397007601940f683b50c3e08bc067840101921dd41e58768811b0324046407585261f2a037c0c90ec1010600080410eee1234026c1670075010601d8399000220fc02083630f55010600080070faa20fc10080410076002c092825708860b6c4c44041873200040038608807700ec026804106f6031c3ba40418076013403a806f0526010203ac0c70ed50136020806f072e00ec003800b009a0dec3e981f7103e057c23687a9080e028c29b404d80de01040c2804c80df010401d80cd0ff20dec06380750ec9019e0c28806809f001c08c87c6808300ec06680010ff620fc21480010016031c3bb8399000e1f5406687fb03ee00540928257088601bc031403b80021b9c01d80c90d921b941bd81430db500ee36a80b900021b9c36a812d02f61b4c36a83a90015004e25283008017004c01d800b0082032400087c3072e032c027826501290106277800a8077027404c800b01620e4c0098041000211fc3e1874100ce0c84070837d03fe193c01d83b50f5e072431087c10b4e2c442e8854108362b84252808104d60b8a04ec00b0192026600580b1002608fa04ac79307221d02033c013001601043a080290f71013e36780138026013c03383c70e9a0df44a6406780ce013c009800b0196088c4bb84830db501e63ab85f91051019e009806700160104009804f02aa088c0bb87ef0daa1d1c23981ef002a0df40d489310cda0b0419585a7083613e404084ff04f5013e00580c90026013c033c3c702a61fba027c00b0192002c02780c704ca2922027c00b0162055436a403984ca09d2009c0010026013c00084910015004e01c80010016010402d80130eb218f4415838b06f6085c0dd8149107a019c4198023012e046c1da406780160104100817700020bac09783410bbe2e4c29f823c80b7000441f404f82ae1b9a01cc0130016005c0204029818617e200bc0290002005c0048759102a1b9c0118198805300041be837910f5004e00580010026054c06386e6802702b405e80011681002e005875f0026002c01c822300521cec1be876b08e60b340d44029819a07aa009c04f0017002c009802906f603aa014c00b0f81004e009800b8072025403c80670016005430787cb0c7a205c1c5820706f60a3c000831f0cda23c4014833d16220b0404c826900b50266056801500ca1a7417d832b036d025600083d880f3019c1be800102122082033c07900ce0bfa03cc06700db00043ac406780720554066800106ad016e000881d0f962cfc1ec4055800220fc3ea8b3f1079014600081e6808700041be8377110d00e6021803900a204ec3af40518072013e000877680871b2401cc039009e2c2c02187b6809f004c021c039008607842dc8673078e000418f4043807207842db857900aa0e6418d82db06a6189c000882080731b3c00d83990442019c33985b900da0302014c37b0402183c29982210732029c033846f11e202d4336866f0ce6100c2e483150626) (ReplayFast.packedGroup 6 0xf60b1801c802b000c00a81c5006a00f42b0808300b600940fd81ad047a177c588804703fa057c2218057031e002a023c381009d00f62ab8099000500d62ab803e803f155c00f4015802a155c047801e802b000c00a855701e600d200ac5570006020c06885570042022c02381e300ba148400a81910079011e00585570006022c1d384e50aaa011c010805d0a4e2e541d8405d84ce01740df8014813716c412d40358ab600f401c80348133020c0684097819a005a04ac03f012700c40d7803a8013057c2ee85df161a0e8c10c800904b10226013803b0112013a048c0fb00a501b603680a0811b081402a4039815e002a00dc26f007207e400d408b82de08cc27a81aa810f03c400e808582b6015a041c00f097901562378b3b0806153c125866c803f00fc0aa8052802b005400f815500a901fe236800c802b053c0af801480a3179c028407d82e2176a001c003002d01e60b0805680bf014c02f805880eb057c02b407380920772037c003007501b61c482e880cf019c01d406b815e0212033c1af037200c4078801c800300041fb406380020c2a030c0010d01017600081b480b70004159405980021dc202bc0010f490156000890280a700043de4051800224da027c001104901360008926808700044b040418002258a01fc0010fe900ee00087ce80730004496403780021a82019c001105900c600087e28053000441c402780021d4a012c001106d008e000883480430004401401f8002243200ec0010f15006e0008866803300044a7401780021b8200ac00112410036000881a8017000401b4009882602fa003c3a700b9001602b81a680070034000c0070016000c0658000800700140018761000600241be811c8003000c004800106fa01d43e3400b802e002400a800b0006073c3ca4017800a002400a800b0832010c0018265012a00943e4401580061f4a005c00302590026001803b0e85000600087d4800b00043ea8003802e006c31e837d00120054002832b00320e2c21e800b05d6045c3108003003a0e5c16b83b4803b000458188208017005400580010046007400f833105ae01cc20681d30f46110c025814a803f0074032800b100202c4048806700fa1fac302879a803b00044b94019802e006c31e8009102e0004415839706fa005400582cd04e20a4c20687a100321fc200dc01700120df4000883f103e050c149807f0ee90066221804a802f0014004806b000200ec3ac839704020dec00a832b0016006400b874905ae01cc031873f08861d3402582930e8d005e100837b002a00ec16e8017077d00661bd803b0e9e024c00bc4570cc900260028009002e0e5c00c801b06fa0074010801f00b2009c1c585bb025e18841b280b70769009e00f82650c7a1e845b48816803f0e5c1958025004e007a012c39706560094013c38b06fa07341224025861a0df41cb800b02ce0b6c467810b0769008600d8005002e006400e863d072e0df419586dd048a0e2c0e6401d8dca007413280f4803b1b941be839700160b6c1da861f0cd2040c07d87e68037005c1cb806b009a006c132803b06c61cfa00dc37b072e00ec16d83b50c3e01e40294019802e006400e83e10036076c1cb803b001607b404583b502ce18844c180ce803b005c00c801b072e0f2c36c401b90260f843724019872e00ec3ab83cb0e95005e0028001002e010402d801b00720df41958001072611e4235838b058202a41da4009800a0cac012837d003a0e5c0048021004e099402c80ef07160bac00c85bb022e225c31083b506ca0b644a2402786fa0cac01d830d0fc220ec1c581a103e50086012801d0012038c199833b04ca016401080270b7612bc44b83730f35009e07a86e4804300ec10186dd0f4212d41b940098012008402c401d804a0004108896d003a005c22c8058804b00ec0c040218c320ccc1f08810803f0cb43d083910db900760008333107900160058021003e00140148533072e0094052837d03fe0ecc30f801d0062087c0b68931013e119c0908985004d00761cb837d076618842d385f916220054000806f007e17642e8801d01ae1fc43f984390fed00c60658762804b00140108025003e00a41cb8033043e00ec3ab80310e8d00ce1cb803b10de21ac10d8031873a0942014c021003e001402081ff06fa00043f487771042032c1ca87fb0a7e154a002c01f004200a40328005044a0e6401d800b0e8a0f0c3ab83b31262080430f83d708ce06943a381210a5900161cc80a7001605041be81ff038200c41d980870106187c3108005024500a61cc8021002a00ec000806d06fa07041d98621107e20ac5888029071601540978832803f0084032800b0282007c1cb8033014a0df40ff83b30c3e18842d384f9083617e40438083000a013c0658027802a002c3ba80270886012c04d404f801605040328397014a0df40ff861f0c42169c27c85f90836021c0418005000200fc00e82310fe604d4418403f8eca04d43ba40058cd22c34299822508f60e9459b811501b20012019c021006600fc012404b80922cf2012c03b004900fe0058033003e0e5c01d803f00a2007a01fc1c90cbe187c1e183b28067007c01d83c300950096065873a803f00840208025002a0e2c1be8001107e00a441985bb04622084404801f05920ecc07b883c80530df40058001012e)) (q (ReplayFast.packedGroup 5 0xe01f802503f60034000801702c605540af8029003a014c1d0800308da19b433a85e300ae049400c819501ce02542034019804e17ac4c0820f0129004e068800f8002020c00b4001804a00340008059001e2c2c014400f80f201142ab8023001e00d4018400f8002002c03784af0402016400682ab030e16cc0408b11056e2c9c0134001801e011400280c900de05dc0008031001a00a42f3866d1622007c175800b0716009c0128559027e0d0400940118ab615742a38008800716f40284001801e156400085b5000a156a000c00f0ab6032404180270002155c00180110049000e00180890086137c2d280fb0cd20062000c0c90106009c0018089004a00041de401980320102016c4af05f1007e013804f007618f40124011800618f401d4005802200c4012800500ae00cc228801f00b201e400b80cd004e036c230401f88a20324041802704a6005a008c025001a004410481c302de000c06680fb0196009c0298059021a065a008c00d000a0094019803b0022002401184af005a014c00f80cd0196009c02c805f027e088404d402d800a021a008c03b000a015c01280110122088c0a68017019a00bc0134011801a07bc0484005804a082c0068033001614c40028029005a03340248027014a081c01e803101f6014c0f782230cda19a45888461088604f409081d9002205e401d403d801603340138029020619b458884610886012c029806901960162016c017005a00d601a80f102ca0072016c017000a00a4006802d0192009c01885e70cda260c01a402d802e2c2c02c4005806600341cd800b009a005c0018005007a01640238027005a00d201ec22d0bf900162a38009004600c426b80170416002c01d84af02da06cc00280590156032401381590a22170401e804f06560204309819a809b151c00480230416003401980cd0106009c02c804d0062018c02d803b164e0dfc136405b8106016410e800b009200e4029805f08e2109c2d985b7162217142308443027a04840a2404d81060164066802701f6014c026803b0386049c0cb404d81f6014c0418059019a12dc01340478076009404884dd00e200242d98b2b0045007e03c8016801300a4004855700ea00fa004c029008e18ec00f800b004a016401b806500d600e42ab8027007e0034004806700ed011e0148083002e155c022c167007d00f600b803582ae014a00cc04d03de0062010c4150041006e1c48128802b00d400a8167002d00562ab803f003e0054078803c802b155c00a8045003600940418065007e024c030853100b608f42ee80d900b200340048026808b007c16f84750aae00fc03a806b0089) (q (ReplayFast.packedGroup 3 0xbac010800d09b6014c07d803102da06cc10e809f005a048419580070a590006001855902ee009c0008025040e000c011800b001e016400b8009039601cc02b85db08a2196c33083ef161a15dc015814f00a603ec018800d043a0e8c05f801b05e212b403d818d0042068a004c01d0012000400b80390109002600e815100a5000e0018027001e0004012803700b200241c480fb011a014a001c015001200142a38002802b009c0048031003e005402b401f804a01f40064015804a0e241038009001e016400a844300fe172200ac00b0002005c00a800302560094025800f000200dc02c800900aa014a00cc001012d) (ReplayFast.packedGroup 1 0x110032009401380030046004c000803b164e196c58680050712081c298800b001e016401b80610c7a01b402780290b76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20141 : (runProg 6 (evenMask 217) (s20141,get4 s20141 0) p20141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h67 h76 h80 h83 h88 h98 h103 h112 h120 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u83 (R u67 (R u65 Z117 65) 67) 83)
  have u71 := (R u83 (R u67 (R u65 Z126 65) 67) 83)
  have u75 := (R u83 (R u67 (R u65 Z128 65) 67) 83)
  have u99 := (R u83 (R u67 (R u65 Z130 65) 67) 83)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20141 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5015 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1507 29),Z6392,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2587 49),Z3680⟩,⟨⟨Z459,(R (R Z5170 u103 103) u126 126),Z459,Z459⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R Z6768 u68 68) u75 75),(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4057 u12 12) u76 76)⟩,⟨⟨(R u83 (R u67 Z982 67) 83),(R Z5411 u112 112),(R u83 (R u67 Z982 67) 83),(R u83 (R u67 Z982 67) 83)⟩,(R Z2183 u98 98),Z3051,Z4785⟩,⟨⟨Z1327,(R (R Z5992 u68 68) u98 98),Z1327,Z1327⟩,(R u45 Z2335 45),Z3351,(R (R Z4942 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R Z5035 u12 12) u76 76) u103 103),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u29 Z1567 29),(R Z6538 u98 98),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2664,Z3759⟩,⟨⟨(R (R Z536 u3 3) u12 12),Z5238,(R (R Z536 u3 3) u12 12),(R (R Z536 u3 3) u12 12)⟩,⟨(R Z1971 u98 98),(R Z6871 u68 68),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u113 Z2939 113),(R (R (R Z4101 u12 12) u76 76) u112 112)⟩,⟨⟨Z1042,(R Z5537 u112 112),Z1042,Z1042⟩,(R (R Z2237 u75 75) u99 99),(R u128 Z3089 128),(R Z4863 u112 112)⟩,⟨⟨Z1360,Z6034,Z1360,Z1360⟩,(R u45 Z2396 45),Z3427,(R (R Z4959 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,Z5058,Z269,Z269⟩,⟨(R u80 Z1644 80),(R Z6582 u99 99),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2731,Z3830⟩,⟨⟨(R Z748 u16 16),(R Z5289 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2030,(R (R Z7522 u98 98) u99 99),Z2030,Z2030⟩,Z2992,(R Z4687 u126 126)⟩,⟨⟨Z1148,(R Z5736 u126 126),Z1148,Z1148⟩,Z2271,(R Z3181 u64 64),(R (R Z4907 u12 12) u76 76)⟩,⟨⟨(R Z1438 u12 12),(R (R Z6132 u71 71) u98 98),(R Z1438 u12 12),(R Z1438 u12 12)⟩,(R u49 Z2494 49),Z3495,(R (R (R Z4977 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5096,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1820,Z6664,Z1820,Z1820⟩,(R Z2783 u120 120),Z3876⟩,⟨⟨Z905,(R Z5335 u112 112),Z905,Z905⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z7708,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3028,(R (R (R Z4746 u12 12) u76 76) u112 112)⟩,⟨⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5845 u112 112) u126 126),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R u109 Z2316 109),Z3318,(R (R Z4924 u12 12) u76 76)⟩,⟨⟨(R u93 Z1488 93),(R Z6272 u75 75),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2525 49),Z3618,(R (R Z4996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5020 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1527 93),(R Z6498 u99 99),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2603 113),Z3708⟩,⟨⟨Z478,(R Z5181 u126 126),Z478,Z478⟩,⟨Z1894,(R (R Z6829 u68 68) u98 98),Z1894,Z1894⟩,(R u56 (R u24 Z2850 24) 56),(R (R Z4069 u12 12) u76 76)⟩,⟨⟨(R u24 Z1001 24),(R Z5456 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R Z2187 u98 98),Z3062,(R Z4805 u103 103)⟩,⟨⟨Z1336,(R Z6002 u68 68),Z1336,Z1336⟩,(R u45 Z2339 45),Z3359,(R (R Z4946 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1581 93),(R Z6548 u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2675 u120 120),Z3763⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5249,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1975 u98 98),Z6951,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2950,(R (R (R Z4115 u12 12) u76 76) u126 126)⟩,⟨⟨(R u93 Z1083 93),(R Z5570 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2241 u75 75) u99 99),(R u128 Z3096 128),Z4869⟩,⟨⟨(R u83 Z1395 83),(R Z6066 u99 99),(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R u109 Z2421 109),Z3454,(R (R (R Z4964 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨Z289,(R Z5068 u112 112),Z289,Z289⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6590 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 Z2738 56),Z3850⟩,⟨⟨(R u80 Z806 80),(R Z5301 u126 126),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z2035,(R Z7533 u99 99),Z2035,Z2035⟩,Z2996,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u83 Z1192 83),(R Z5782 u112 112),(R u83 Z1192 83),(R u83 Z1192 83)⟩,(R (R Z2291 u76 76) u112 112),(R Z3232 u64 64),(R (R Z4911 u12 12) u76 76)⟩,⟨⟨Z1446,(R Z6146 u71 71),Z1446,Z1446⟩,(R u49 Z2502 49),Z3564,(R (R Z4982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u24 Z356 24),(R Z5125 u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1824,Z6678,Z1824,Z1824⟩,(R u56 Z2790 56),Z3880⟩,⟨⟨Z922,Z5373,Z922,Z922⟩,⟨Z2107,(R Z7741 u98 98),Z2107,Z2107⟩,Z3033,Z4753⟩,⟨⟨(R u24 Z1222 24),Z5879,(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R u109 Z2320 109),Z3323,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨(R u93 Z1493 93),Z6360,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2529 49),Z3633,(R (R Z5001 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5026 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1532 93),Z6512,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 (R u83 Z2616 83) 113),Z3729⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R Z5200 u103 103),(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨Z1930,(R Z6833 u68 68),Z1930,Z1930⟩,(R u56 (R u24 Z2859 24) 56),(R (R Z4079 u12 12) u76 76)⟩,⟨⟨(R u24 Z1007 24),(R Z5482 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2197,(R Z3075 u64 64),Z4819⟩,⟨⟨Z1348,(R Z6010 u68 68),Z1348,Z1348⟩,Z2382,Z3382,(R (R Z4951 u12 12) u76 76)⟩⟩,⟨⟨⟨Z257,(R (R (R Z5045 u12 12) u76 76) u126 126),Z257,Z257⟩,⟨(R u93 Z1591 93),(R Z6556 u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2679 u120 120),Z3769⟩,⟨⟨(R Z694 u16 16),(R Z5260 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1987,(R Z7165 u71 71),Z1987,Z1987⟩,Z2961,(R Z4415 u126 126)⟩,⟨⟨(R u24 Z1111 24),(R Z5633 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2247,(R u45 (R u29 Z3115 29) 45),(R (R Z4881 u103 103) u126 126)⟩,⟨⟨Z1415,Z6082,Z1415,Z1415⟩,(R Z2457 u16 16),Z3460,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5073,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1736,Z6634,Z1736,Z1736⟩,(R u56 Z2749 56),Z3857⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z5314,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u56 Z2044 56),Z7542,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3006,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5821 u103 103) u126 126),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R u45 Z2298 45),(R u128 Z3242 128),(R (R Z4915 u12 12) u76 76)⟩,⟨⟨(R Z1464 u76 76),(R Z6156 u71 71),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u113 Z2507 113),Z3579,(R (R Z4988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u24 Z363 24),(R Z5146 u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1830,Z6690,Z1830,Z1830⟩,(R u56 Z2797 56),Z3884⟩,⟨⟨(R u83 Z967 83),(R Z5380 u126 126),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z2136,(R Z7789 u99 99),Z2136,Z2136⟩,Z3042,(R Z4766 u126 126)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5958 u68 68) u71 71),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2324 109),Z3327,(R (R (R Z4932 u12 12) u76 76) u112 112)⟩,⟨⟨(R u93 Z1497 93),(R Z6368 u99 99),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2549 113),Z3642,(R (R Z5005 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1556 29),Z6524,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u56 Z2647 56),Z3739⟩,⟨⟨Z524,(R Z5220 u126 126),Z524,Z524⟩,⟨Z1953,(R (R Z6850 u68 68) u99 99),Z1953,Z1953⟩,(R u49 Z2907 49),(R (R (R Z4091 u12 12) u76 76) u103 103)⟩,⟨⟨(R u83 Z1019 83),(R Z5506 u126 126),(R u83 Z1019 83),(R u83 Z1019 83)⟩,Z2209,Z3080,(R Z4836 u126 126)⟩,⟨⟨Z1355,(R Z6018 u68 68),Z1355,Z1355⟩,(R u45 Z2386 45),Z3417,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨Z264,(R (R (R Z5050 u12 12) u76 76) u112 112),Z264,Z264⟩,⟨(R u93 Z1595 93),(R Z6574 u99 99),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2708 113),Z3797⟩,⟨⟨Z715,Z5279,Z715,Z715⟩,⟨Z1996,(R Z7347 u75 75),Z1996,Z1996⟩,Z2976,(R Z4627 u103 103)⟩,⟨⟨(R Z1143 u88 88),(R Z5691 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2256,(R u109 (R u93 Z3147 93) 109),(R Z4903 u126 126)⟩,⟨⟨Z1424,(R (R Z6106 u71 71) u75 75),Z1424,Z1424⟩,(R (R Z2461 u16 16) u64 64),Z3465,(R (R Z4972 u12 12) u76 76)⟩⟩,⟨⟨⟨Z310,(R Z5083 u112 112),Z310,Z310⟩,⟨(R Z1788 u3 3),Z6654,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2770,Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5325 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2048,(R (R Z7688 u98 98) u99 99),Z2048,Z2048⟩,Z3018,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u24 Z1213 24),(R Z5827 u103 103),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u45 Z2312 45),(R u128 (R (R (R Z3311 u112 112) u120 120) u126 126) 128),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨(R u29 Z1483 29),Z6218,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2515 113),Z3591,(R (R Z4992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u80 Z394 80),(R Z5163 u126 126),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1834,(R Z6723 u68 68),Z1834,Z1834⟩,(R (R Z2834 u103 103) u120 120),(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u83 (R u67 Z972 67) 83),(R (R Z5392 u103 103) u112 112),(R u83 (R u67 Z972 67) 83),(R u83 (R u67 Z972 67) 83)⟩,⟨Z2156,Z7844,Z2156,Z2156⟩,Z3047,(R Z4776 u103 103)⟩,⟨⟨Z1317,(R Z5976 u68 68),Z1317,Z1317⟩,(R u45 Z2331 45),Z3335,(R (R Z4937 u12 12) u76 76)⟩,⟨⟨(R u29 Z1503 29),Z6378,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2555 113),Z3651,(R (R (R Z5010 u12 12) u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1508 29),Z6394,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49),Z3684⟩,⟨⟨Z465,(R Z5173 u112 112),Z465,Z465⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),(R Z6795 u68 68),(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,(R u56 Z2843 56),(R (R Z4059 u12 12) u76 76)⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z5426 u112 112),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,(R Z2184 u98 98),Z3052,(R Z4791 u103 103)⟩,⟨⟨Z1328,(R (R Z5994 u68 68) u99 99),Z1328,Z1328⟩,(R u45 Z2336 45),Z3352,(R (R Z4943 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z5036 u12 12) u76 76),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u29 Z1568 29),(R Z6542 u98 98),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2668,Z3760⟩,⟨⟨Z618,Z5241,Z618,Z618⟩,⟨(R Z1972 u98 98),(R Z6872 u68 68),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2942,(R (R (R Z4103 u12 12) u76 76) u112 112)⟩,⟨⟨(R u29 Z1044 29),(R Z5557 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2238 u75 75),Z3092,(R Z4866 u126 126)⟩,⟨⟨Z1370,Z6046,Z1370,Z1370⟩,(R u45 Z2397 45),Z3430,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,Z5059,Z270,Z270⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6584 u99 99),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2734,Z3842⟩,⟨⟨Z750,(R Z5291 u103 103),Z750,Z750⟩,⟨Z2032,(R Z7523 u98 98),Z2032,Z2032⟩,(R Z2993 u126 126),(R Z4723 u126 126)⟩,⟨⟨(R u24 Z1158 24),(R Z5762 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2276,(R Z3182 u64 64),(R (R Z4908 u12 12) u76 76)⟩,⟨⟨Z1440,(R (R Z6134 u71 71) u99 99),Z1440,Z1440⟩,(R u49 Z2497 49),Z3496,(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z5100 u126 126),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1821,Z6666,Z1821,Z1821⟩,(R (R Z2784 u120 120) u126 126),Z3877⟩,⟨⟨Z906,Z5342,Z906,Z906⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z7712,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3029,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R Z5846 u112 112),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u109 Z2317 109),Z3319,(R (R Z4925 u12 12) u76 76)⟩,⟨⟨(R u93 Z1489 93),(R Z6274 u75 75),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),Z3619,(R (R (R Z4997 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5021 u12 12) u76 76) u103 103),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u93 Z1528 93),Z6502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 (R u83 Z2605 83) 113),Z3715⟩,⟨⟨(R Z483 u12 12),(R Z5190 u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u109 Z1905 109),(R (R Z6830 u68 68) u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2852 56),(R (R Z4071 u12 12) u76 76)⟩,⟨⟨(R u24 Z1002 24),Z5457,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R Z2188 u98 98),Z3067,(R Z4811 u126 126)⟩,⟨⟨Z1341,(R Z6004 u68 68),Z1341,Z1341⟩,(R u109 Z2360 109),Z3372,(R (R (R Z4947 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5041 u12 12) u76 76),Z247,Z247⟩,⟨(R u93 Z1582 93),(R Z6550 u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2676 u120 120),Z3764⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5252,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1976 u98 98),Z7029,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2953,(R (R Z4117 u12 12) u76 76)⟩,⟨⟨Z1095,(R Z5575 u126 126),Z1095,Z1095⟩,Z2242,(R u128 Z3097 128),Z4873⟩,⟨⟨(R Z1409 u75 75),Z6074,(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u109 Z2424 109),Z3455,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5070,Z293,Z293⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2742,Z3852⟩,⟨⟨(R u80 Z811 80),(R Z5310 u126 126),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u56 Z2036 56),Z7539,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R Z2998 u126 126),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5793 u103 103),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,(R (R Z2293 u76 76) u112 112),(R Z3234 u64 64),(R (R Z4912 u12 12) u76 76)⟩,⟨⟨Z1450,(R Z6148 u71 71),Z1450,Z1450⟩,(R u49 Z2504 49),Z3566,(R (R (R Z4983 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨Z357,Z5127,Z357,Z357⟩,⟨Z1825,Z6680,Z1825,Z1825⟩,(R u56 Z2793 56),Z3881⟩,⟨⟨Z927,(R Z5374 u103 103),Z927,Z927⟩,⟨(R u109 Z2110 109),(R Z7742 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3035,Z4755⟩,⟨⟨Z1254,Z5899,Z1254,Z1254⟩,(R u109 Z2321 109),Z3324,(R (R (R Z4929 u12 12) u76 76) u103 103)⟩,⟨⟨(R u93 Z1494 93),(R Z6362 u98 98),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),Z3635,(R (R Z5002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1534 93),Z6514,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2628,Z3733⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R Z5203 u112 112),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨Z1940,(R (R Z6840 u68 68) u98 98),Z1940,Z1940⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4085 u12 12) u76 76)⟩,⟨⟨(R u24 Z1008 24),(R (R Z5486 u103 103) u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2198,(R Z3077 u64 64),(R Z4824 u126 126)⟩,⟨⟨Z1350,(R Z6012 u68 68),Z1350,Z1350⟩,(R u45 Z2383 45),Z3384,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨Z261,(R (R Z5046 u12 12) u76 76),Z261,Z261⟩,⟨(R u93 Z1592 93),(R Z6560 u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2680 u120 120),Z3773⟩,⟨⟨(R Z695 u16 16),(R Z5269 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1990,Z7207,Z1990,Z1990⟩,Z2962,Z4527⟩,⟨⟨Z1127,(R Z5644 u112 112),Z1127,Z1127⟩,Z2248,(R u45 (R u29 Z3121 29) 45),(R Z4887 u126 126)⟩,⟨⟨Z1417,Z6086,Z1417,Z1417⟩,(R (R Z2458 u16 16) u64 64),Z3462,(R (R Z4969 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5074,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1737,Z6636,Z1737,Z1737⟩,(R u56 Z2750 56),Z3860⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),Z5315,(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨Z2045,Z7543,Z2045,Z2045⟩,Z3007,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u24 Z1209 24),(R Z5822 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2299 45),(R u128 Z3243 128),(R (R (R Z4916 u12 12) u76 76) u112 112)⟩,⟨⟨(R u29 Z1468 29),(R Z6158 u71 71),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3581,(R (R (R Z4989 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u24 Z365 24),(R Z5152 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1831,Z6694,Z1831,Z1831⟩,Z2807,Z3885⟩,⟨⟨(R u83 (R u67 Z968 67) 83),Z5381,(R u83 (R u67 Z968 67) 83),(R u83 (R u67 Z968 67) 83)⟩,⟨Z2150,Z7810,Z2150,Z2150⟩,Z3043,Z4767⟩,⟨⟨(R u93 Z1293 93),(R Z5962 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2326 109),Z3328,(R (R Z4934 u12 12) u76 76)⟩,⟨⟨(R u93 Z1498 93),Z6370,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2550 113),Z3645,(R (R Z5006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1557 29),Z6526,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2652,Z3741⟩,⟨⟨Z525,(R Z5227 u103 103),Z525,Z525⟩,⟨Z1960,(R Z6856 u68 68),Z1960,Z1960⟩,(R u113 Z2921 113),(R (R Z4095 u12 12) u76 76)⟩,⟨⟨(R u83 Z1024 83),(R Z5508 u126 126),(R u83 Z1024 83),(R u83 Z1024 83)⟩,Z2210,(R u128 Z3083 128),(R Z4851 u103 103)⟩,⟨⟨Z1356,(R Z6020 u68 68),Z1356,Z1356⟩,(R u45 Z2393 45),Z3420,(R (R Z4956 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,(R (R (R Z5054 u12 12) u76 76) u126 126),Z265,Z265⟩,⟨Z1606,(R Z6576 u99 99),Z1606,Z1606⟩,(R u113 Z2713 113),Z3799⟩,⟨⟨Z722,(R Z5283 u126 126),Z722,Z722⟩,⟨Z1998,(R Z7390 u75 75),Z1998,Z1998⟩,Z2982,(R (R Z4643 u103 103) u126 126)⟩,⟨⟨(R Z1144 u88 88),(R Z5707 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2259,(R u109 (R u93 Z3150 93) 109),(R (R Z4904 u12 12) u76 76)⟩,⟨⟨Z1426,(R Z6114 u71 71),Z1426,Z1426⟩,(R u49 Z2490 49),Z3467,(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨Z314,(R Z5086 u126 126),Z314,Z314⟩,⟨(R Z1789 u3 3),Z6656,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2779,Z3873⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5330,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u56 Z2050 56),(R Z7691 u98 98),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3023,(R (R (R Z4743 u12 12) u76 76) u103 103)⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5835 u103 103) u126 126),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R u109 Z2313 109),(R u128 (R (R (R Z3314 u112 112) u120 120) u126 126) 128),(R (R Z4921 u12 12) u76 76)⟩,⟨⟨(R u93 Z1485 93),(R Z6238 u75 75),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3613,(R (R Z4993 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u71 71) u88 88),Z5164,(R (R (R Z402 u68 68) u71 71) u88 88),(R (R (R Z402 u68 68) u71 71) u88 88)⟩,⟨Z1838,(R (R Z6740 u68 68) u71 71),Z1838,Z1838⟩,(R Z2835 u120 120),Z4015⟩,⟨⟨(R u83 (R u67 Z979 67) 83),(R (R Z5395 u103 103) u126 126),(R u83 (R u67 Z979 67) 83),(R u83 (R u67 Z979 67) 83)⟩,⟨Z2157,Z7846,Z2157,Z2157⟩,Z3048,Z4777⟩,⟨⟨Z1321,(R Z5986 u68 68),Z1321,Z1321⟩,(R u45 Z2332 45),Z3337,(R (R Z4938 u12 12) u76 76)⟩,⟨⟨(R u29 Z1504 29),Z6380,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2557 113),Z3665,(R (R Z5011 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5018 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1509 29),(R Z6494 u98 98),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2600 u19 19),Z3706⟩,⟨⟨Z469,(R Z5176 u126 126),Z469,Z469⟩,⟨Z1871,(R Z6798 u68 68),Z1871,Z1871⟩,(R u56 (R u24 Z2844 24) 56),(R (R Z4065 u12 12) u76 76)⟩,⟨⟨Z989,Z5434,Z989,Z989⟩,Z2185,Z3056,(R Z4794 u112 112)⟩,⟨⟨Z1329,(R (R Z5996 u68 68) u99 99),Z1329,Z1329⟩,(R u45 Z2337 45),Z3355,(R (R (R Z4944 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R (R Z5037 u12 12) u76 76) u112 112),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R u29 Z1569 29),(R Z6544 u98 98),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2669,Z3761⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5244,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1973 u98 98),(R Z6876 u68 68),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2946,(R (R Z4111 u12 12) u76 76)⟩,⟨⟨(R u93 Z1070 93),(R Z5560 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R Z2239 u75 75) u99 99),Z3093,Z4867⟩,⟨⟨Z1376,Z6058,Z1376,Z1376⟩,(R u45 Z2398 45),Z3451,(R (R (R Z4961 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z287,Z5060,Z287,Z287⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6586 u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2736 56),Z3845⟩,⟨⟨(R (R Z776 u71 71) u75 75),(R Z5298 u112 112),(R (R Z776 u71 71) u75 75),(R (R Z776 u71 71) u75 75)⟩,⟨(R u56 Z2033 56),(R Z7525 u98 98),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R Z2994 u126 126),(R Z4731 u126 126)⟩,⟨⟨(R Z1174 u19 19),(R Z5765 u103 103),(R Z1174 u19 19),(R Z1174 u19 19)⟩,Z2282,Z3183,(R (R Z4909 u12 12) u76 76)⟩,⟨⟨Z1443,(R Z6138 u71 71),Z1443,Z1443⟩,(R u49 Z2498 49),Z3540,(R (R Z4979 u12 12) u76 76)⟩⟩,⟨⟨⟨Z353,Z5115,Z353,Z353⟩,⟨Z1822,Z6668,Z1822,Z1822⟩,(R (R Z2786 u120 120) u126 126),Z3878⟩,⟨⟨Z907,Z5357,Z907,Z907⟩,⟨(R (R Z2082 u112 112) u120 120),Z7725,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3031,(R (R (R Z4749 u12 12) u76 76) u126 126)⟩,⟨⟨(R u56 (R u24 Z1220 24) 56),(R Z5852 u126 126),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,(R u109 Z2318 109),Z3320,(R (R Z4926 u12 12) u76 76)⟩,⟨⟨(R u93 Z1491 93),(R Z6278 u75 75),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2527 49),Z3620,(R (R Z4999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5023 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1529 93),Z6508,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2612 113),Z3716⟩,⟨⟨Z504,Z5193,Z504,Z504⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z6831 u68 68),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,(R u56 (R u24 Z2853 24) 56),(R (R Z4073 u12 12) u76 76)⟩,⟨⟨Z1005,(R Z5459 u112 112),Z1005,Z1005⟩,Z2189,Z3068,Z4816⟩,⟨⟨Z1345,(R Z6006 u68 68),Z1345,Z1345⟩,(R u109 Z2362 109),Z3373,(R (R Z4949 u12 12) u76 76)⟩⟩,⟨⟨⟨Z255,(R (R (R Z5042 u12 12) u76 76) u112 112),Z255,Z255⟩,⟨(R u93 Z1583 93),(R Z6552 u98 98),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2677 u120 120),Z3765⟩,⟨⟨Z671,(R Z5253 u112 112),Z671,Z671⟩,⟨Z1983,(R Z7087 u71 71),Z1983,Z1983⟩,Z2958,(R (R Z4119 u12 12) u76 76)⟩,⟨⟨(R u24 Z1107 24),(R Z5603 u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2243,Z3098,(R Z4874 u126 126)⟩,⟨⟨Z1413,Z6078,Z1413,Z1413⟩,Z2446,Z3456,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5071 u126 126),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1723,Z6610,Z1723,Z1723⟩,(R u56 Z2745 56),Z3854⟩,⟨⟨(R u80 Z817 80),(R Z5312 u126 126),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u56 Z2038 56),Z7540,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2999,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u24 Z1204 24),(R Z5800 u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R (R Z2294 u76 76) u112 112),(R Z3235 u64 64),(R (R (R Z4913 u12 12) u76 76) u103 103)⟩,⟨⟨Z1452,(R Z6150 u71 71),Z1452,Z1452⟩,(R u49 Z2505 49),Z3570,(R (R Z4985 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u24 Z359 24),(R Z5130 u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1827,Z6682,Z1827,Z1827⟩,(R u56 Z2795 56),Z3882⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5375,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u109 Z2115 109),(R Z7761 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3037,(R Z4760 u103 103)⟩,⟨⟨(R u29 Z1255 29),Z5935,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2322 109),Z3325,(R (R Z4930 u12 12) u76 76)⟩,⟨⟨(R u93 Z1495 93),(R Z6364 u98 98),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2531 49),Z3639,(R (R Z5003 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5028 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1554 29),Z6518,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2645 56),Z3735⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R Z5206 u126 126),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z1943,(R (R Z6842 u68 68) u98 98),Z1943,Z1943⟩,Z2893,(R (R Z4087 u12 12) u76 76)⟩,⟨⟨Z1009,(R Z5492 u126 126),Z1009,Z1009⟩,Z2199,(R Z3078 u64 64),(R Z4830 u103 103)⟩,⟨⟨Z1353,(R Z6014 u68 68),Z1353,Z1353⟩,(R u45 Z2384 45),Z3385,(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨Z262,(R (R (R Z5048 u12 12) u76 76) u112 112),Z262,Z262⟩,⟨(R u93 Z1593 93),(R Z6562 u98 98),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2681,Z3774⟩,⟨⟨(R u80 Z708 80),(R Z5272 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1993,Z7285,Z1993,Z1993⟩,Z2965,Z4619⟩,⟨⟨Z1140,(R (R Z5645 u112 112) u126 126),Z1140,Z1140⟩,Z2253,(R u45 (R u29 Z3124 29) 45),Z4888⟩,⟨⟨Z1418,Z6090,Z1418,Z1418⟩,(R (R Z2459 u16 16) u64 64),Z3463,(R (R Z4970 u12 12) u76 76)⟩⟩,⟨⟨⟨Z308,Z5075,Z308,Z308⟩,⟨Z1782,Z6638,Z1782,Z1782⟩,Z2751,Z3861⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z5317,(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u56 Z2046 56),Z7544,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3008,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5823 u103 103) u112 112),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u45 Z2302 45),Z3263,(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R u29 Z1471 29),Z6210,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2511 113),Z3585,(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u24 Z369 24),(R Z5155 u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1832,Z6702,Z1832,Z1832⟩,Z2828,Z3886⟩,⟨⟨(R u83 Z969 83),(R Z5385 u112 112),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z2151,Z7825,Z2151,Z2151⟩,Z3044,Z4771⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z5966 u68 68) u75 75),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u109 Z2328 109),Z3331,(R (R (R Z4935 u12 12) u76 76) u126 126)⟩,⟨⟨(R u93 Z1499 93),Z6372,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2552 113),Z3647,(R (R (R Z5007 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1565 29),(R (R Z6534 u98 98) u99 99),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2662,Z3756⟩,⟨⟨Z531,Z5229,Z531,Z531⟩,⟨Z1964,(R Z6857 u68 68),Z1964,Z1964⟩,(R u113 Z2928 113),(R (R Z4097 u12 12) u76 76)⟩,⟨⟨Z1030,Z5512,Z1030,Z1030⟩,Z2212,Z3086,(R Z4857 u126 126)⟩,⟨⟨Z1357,(R Z6022 u68 68),Z1357,Z1357⟩,(R u45 Z2394 45),Z3422,(R (R Z4957 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5055 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6578 u99 99),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2714 113),Z3823⟩,⟨⟨Z724,Z5284,Z724,Z724⟩,⟨Z1999,Z7514,Z1999,Z1999⟩,Z2987,(R Z4667 u126 126)⟩,⟨⟨(R Z1145 u88 88),(R Z5725 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R Z2266 u12 12),(R u109 (R u93 Z3151 93) 109),(R (R Z4905 u12 12) u76 76)⟩,⟨⟨Z1428,(R Z6126 u71 71),Z1428,Z1428⟩,(R u49 Z2492 49),Z3488,(R (R (R Z4974 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z315,Z5087,Z315,Z315⟩,⟨Z1818,Z6658,Z1818,Z1818⟩,(R (R Z2781 u120 120) u126 126),Z3874⟩,⟨⟨Z883,Z5331,Z883,Z883⟩,⟨Z2069,(R Z7699 u99 99),Z2069,Z2069⟩,Z3025,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u24 Z1215 24),(R (R Z5837 u103 103) u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 Z2314 109),(R u128 (R (R (R Z3316 u112 112) u120 120) u126 126) 128),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨(R u93 Z1486 93),(R Z6262 u75 75),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,Z3614,(R (R (R Z4994 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5165 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1861,(R (R Z6741 u68 68) u71 71),Z1861,Z1861⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4051 u12 12) u76 76)⟩,⟨⟨(R u83 Z980 83),(R Z5406 u126 126),(R u83 Z980 83),(R u83 Z980 83)⟩,Z2159,Z3049,(R Z4782 u126 126)⟩,⟨⟨Z1322,(R Z5988 u68 68),Z1322,Z1322⟩,(R u45 Z2333 45),Z3339,(R (R Z4940 u12 12) u76 76)⟩,⟨⟨(R u29 Z1505 29),Z6382,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),Z3672,(R (R (R Z5013 u12 12) u76 76) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1510 29),(R Z6496 u98 98),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2602 113),Z3707⟩,⟨⟨Z476,Z5177,Z476,Z476⟩,⟨(R u45 Z1873 45),(R Z6800 u68 68),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u56 (R u24 Z2847 24) 56),(R (R Z4067 u12 12) u76 76)⟩,⟨⟨(R u24 Z1000 24),(R Z5452 u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R Z2186 u98 98),Z3061,Z4802⟩,⟨⟨Z1330,(R Z5998 u68 68),Z1330,Z1330⟩,(R u45 Z2338 45),Z3357,(R (R Z4945 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z5039 u12 12) u76 76),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R u93 Z1580 93),(R Z6546 u98 98),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2670,Z3762⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5246,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1974,(R Z6893 u71 71),Z1974,Z1974⟩,Z2947,(R (R (R Z4113 u12 12) u76 76) u126 126)⟩,⟨⟨(R u93 Z1077 93),(R Z5567 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R Z2240 u75 75) u99 99),(R u128 Z3095 128),(R Z4868 u103 103)⟩,⟨⟨Z1383,(R Z6062 u98 98),Z1383,Z1383⟩,(R u109 Z2420 109),Z3452,(R (R Z4963 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z5061,Z288,Z288⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6588 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 Z2737 56),Z3848⟩,⟨⟨(R u80 Z805 80),Z5300,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z2034,(R Z7531 u99 99),Z2034,Z2034⟩,(R Z2995 u126 126),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u83 Z1187 83),(R (R Z5781 u112 112) u126 126),(R u83 Z1187 83),(R u83 Z1187 83)⟩,(R (R Z2290 u76 76) u112 112),Z3211,(R (R Z4910 u12 12) u76 76)⟩,⟨⟨Z1444,(R Z6142 u71 71),Z1444,Z1444⟩,(R u49 Z2500 49),Z3546,(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨Z354,(R Z5122 u112 112),Z354,Z354⟩,⟨Z1823,Z6674,Z1823,Z1823⟩,Z2787,Z3879⟩,⟨⟨Z920,(R Z5361 u126 126),Z920,Z920⟩,⟨(R u45 Z2084 45),(R (R Z7733 u98 98) u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3032,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5866 u112 112) u126 126),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R u109 Z2319 109),Z3321,(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R u93 Z1492 93),Z6358,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2528 49),Z3632,(R (R (R Z5000 u12 12) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1531 93),Z6510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 (R u83 Z2614 83) 113),Z3719⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z5198,(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨Z1924,(R Z6832 u68 68),Z1924,Z1924⟩,(R u56 (R u24 Z2856 24) 56),(R (R Z4075 u12 12) u76 76)⟩,⟨⟨(R u24 Z1006 24),Z5467,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2193,(R Z3073 u64 64),(R Z4818 u103 103)⟩,⟨⟨Z1347,(R Z6008 u68 68),Z1347,Z1347⟩,(R u109 Z2364 109),Z3375,(R (R (R Z4950 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨Z256,(R (R Z5044 u12 12) u76 76),Z256,Z256⟩,⟨(R u93 Z1590 93),(R Z6554 u98 98),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2678,Z3767⟩,⟨⟨(R Z693 u16 16),(R Z5256 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1984,(R Z7145 u71 71),Z1984,Z1984⟩,Z2959,Z4265⟩,⟨⟨(R u24 Z1108 24),(R Z5623 u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2245,Z3102,(R (R Z4878 u103 103) u112 112)⟩,⟨⟨Z1414,Z6080,Z1414,Z1414⟩,(R Z2456 u64 64),Z3458,(R (R Z4967 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5072,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1735,Z6614,Z1735,Z1735⟩,(R u56 Z2748 56),Z3856⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),Z5313,(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨Z2039,Z7541,Z2039,Z2039⟩,Z3005,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5818 u103 103) u112 112),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R u45 Z2297 45),Z3237,(R (R Z4914 u12 12) u76 76)⟩,⟨⟨(R Z1463 u76 76),(R Z6154 u71 71),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u113 Z2506 113),Z3575,(R (R (R Z4986 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z360,(R Z5136 u126 126),Z360,Z360⟩,⟨Z1828,Z6684,Z1828,Z1828⟩,(R u56 Z2796 56),Z3883⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z5377 u112 112),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u109 Z2121 109),(R Z7770 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3038,Z4761⟩,⟨⟨(R u93 Z1281 93),(R Z5954 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2323 109),Z3326,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨(R u93 Z1496 93),(R Z6366 u99 99),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2532 49),Z3641,(R (R (R Z5004 u12 12) u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1555 29),Z6520,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2646 56),Z3738⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5216,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1948,(R (R Z6848 u68 68) u99 99),Z1948,Z1948⟩,(R u49 Z2895 49),(R (R (R Z4089 u12 12) u76 76) u103 103)⟩,⟨⟨(R u83 Z1017 83),Z5493,(R u83 Z1017 83),(R u83 Z1017 83)⟩,Z2205,(R u128 Z3079 128),Z4831⟩,⟨⟨Z1354,(R Z6016 u68 68),Z1354,Z1354⟩,(R u45 Z2385 45),Z3413,(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),Z263,Z263⟩,⟨(R u93 Z1594 93),(R Z6570 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2682 49),Z3787⟩,⟨⟨(R u80 Z712 80),(R Z5277 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1995,(R Z7312 u75 75),Z1995,Z1995⟩,Z2970,(R Z4625 u103 103)⟩,⟨⟨(R Z1142 u88 88),(R Z5658 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2254,(R u45 (R u29 Z3125 29) 45),(R Z4901 u126 126)⟩,⟨⟨Z1420,Z6094,Z1420,Z1420⟩,(R (R Z2460 u16 16) u64 64),Z3464,(R (R (R Z4971 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨Z309,(R Z5080 u103 103),Z309,Z309⟩,⟨(R Z1787 u3 3),Z6644,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2754,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5319 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u56 Z2047 56),Z7559,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3009,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5826 u103 103) u126 126),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R u45 Z2303 45),(R u128 Z3297 128),(R (R (R Z4919 u12 12) u76 76) u126 126)⟩,⟨⟨(R u29 Z1473 29),Z6214,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2512 113),Z3589,(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u24 Z372 24),Z5162,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1833,(R (R Z6713 u68 68) u71 71),Z1833,Z1833⟩,Z2831,(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R u83 (R u67 Z970 67) 83),(R Z5391 u103 103),(R u83 (R u67 Z970 67) 83),(R u83 (R u67 Z970 67) 83)⟩,⟨Z2152,Z7835,Z2152,Z2152⟩,Z3046,Z4774⟩,⟨⟨Z1307,(R Z5974 u68 68),Z1307,Z1307⟩,(R u45 Z2330 45),Z3333,(R (R Z4936 u12 12) u76 76)⟩,⟨⟨(R u29 Z1501 29),Z6376,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z3649,(R (R Z5009 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u29 Z1566 29),(R (R Z6536 u98 98) u99 99),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2663,Z3758⟩,⟨⟨(R (R Z534 u3 3) u12 12),(R Z5233 u126 126),(R (R Z534 u3 3) u12 12),(R (R Z534 u3 3) u12 12)⟩,⟨Z1966,(R Z6863 u68 68),Z1966,Z1966⟩,(R u113 Z2934 113),(R (R Z4099 u12 12) u76 76)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5518,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,(R Z2236 u99 99),Z3087,(R Z4860 u103 103)⟩,⟨⟨Z1359,(R Z6030 u71 71),Z1359,Z1359⟩,(R u45 Z2395 45),Z3424,(R (R (R Z4958 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5056 u12 12) u76 76) u126 126),Z268,Z268⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6580 u99 99),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2719 113),Z3829⟩,⟨⟨(R Z747 u16 16),(R Z5286 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2001,Z7516,Z2001,Z2001⟩,Z2988,Z4671⟩,⟨⟨(R Z1147 u88 88),(R (R Z5730 u103 103) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2270,(R Z3179 u64 64),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨(R Z1437 u12 12),(R (R Z6130 u71 71) u98 98),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u49 Z2493 49),Z3489,(R (R Z4976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z320,Z5090,Z320,Z320⟩,⟨Z1819,Z6660,Z1819,Z1819⟩,(R (R Z2782 u120 120) u126 126),Z3875⟩,⟨⟨Z904,(R Z5332 u103 103),Z904,Z904⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z7707,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3026,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z5844 u112 112),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u109 Z2315 109),Z3317,(R (R Z4923 u12 12) u76 76)⟩,⟨⟨(R u93 Z1487 93),(R Z6270 u75 75),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2524 49),Z3615,(R (R Z4995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5166 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R Z6758 u68 68),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4055 u12 12) u76 76)⟩,⟨⟨(R u83 (R u67 Z981 67) 83),(R (R Z5410 u112 112) u126 126),(R u83 (R u67 Z981 67) 83),(R u83 (R u67 Z981 67) 83)⟩,Z2178,Z3050,Z4783⟩,⟨⟨Z1323,(R (R Z5990 u68 68) u98 98),Z1323,Z1323⟩,(R u45 Z2334 45),Z3341,(R (R Z4941 u12 12) u76 76)⟩,⟨⟨(R u29 Z1506 29),Z6386,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2586 49),Z3675,(R (R Z5014 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20141 ok20141)
