import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 8781695123058330501190) (lf 155653)) (node (lf 57728185999399) (lf 131951596797976) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 8265060184905422045248) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 140747018076174) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325703) (lf 3408241) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466419) (lf 11274928168) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1130531059885998102) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 101165136543766) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182836929063844724740) (lf 13423370312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558581) (lf 116561923440716) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 1130537662727225452) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 140753863868448) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 100066497511478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 9297969755648862617644) (lf 1581245) (lf 1581245)) (node (lf 8389369941) (lf 17180983304) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131196) (lf 129755660517446) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 1153052362060709992) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 8855211858086892765208) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028807) (lf 8265096218100487585864) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 7231952417295469838350) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 93091568007182266614972436) (lf 131952938975276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100948774286038799349235726) (lf 1130512369261789222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 8781587010278994346006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408773) (lf 16107724912) (lf 14295408773) (lf 14295408773)) (node (lf 35737953443865) (lf 138552827412566) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804653068487) (lf 81372987424776) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 7305739405685070168100) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 7822230230848925761582) (lf 12953575599) (lf 12953575599)) (node (lf 778319) (lf 8560181037701221892104) (lf 778319) (lf 778319)) (node (lf 1157563658807279808) (lf 130857722298476) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 7822239225953552613400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 1008923970718318670) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 9003083042754686468110) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5301985295) (lf 878301993096364056) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 2097403) (lf 6510223437) (lf 6510223437)) (node (lf 131957436268718) (lf 15570108448) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 963870386017198226) (lf 819749701120606252) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 864792845495992472) (lf 9297969753449839362088) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5839069209) (lf 738665108095631368) (lf 5839069209) (lf 5839069209)) (node (lf 135805189939383) (lf 134151559610406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413499013) (lf 1135019267223158860) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 8855446057362144362542) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 1153056753664835592) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 8707755016679445807160) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 954846689524039704) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 1130534357481406472) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1153022669609173012) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691770441736) (lf 11275624488) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 1130517868967493702) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 140750642249760) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338296188949) (lf 900827139535339566) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564851) (lf 954855485617061928) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 91268592222216) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 860217) (lf 127555697705016) (lf 860217) (lf 860217))) (node (node (lf 127005338443943) (lf 1135030262339436640) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 8855401024664405458996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 9002839847275296391180) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 9002902928456405270596) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8781713137456840015942) (lf 1204357)) (node (lf 57727112224777) (lf 7084306412609045069848) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 7896161332227578953792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 91268994875406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370117) (lf 3539313) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170899) (lf 131952670539816) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 138001863180320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 135249997512726) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876947) (lf 639043) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 138552156323916) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364884) (lf 140754334629998) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566579) (lf 8560036937906308562980) (lf 8389566579) (lf 8389566579))) (node (node (lf 14832279693) (lf 900827140743299136) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 7896071249239915102252) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 8560117987306438590472) (lf 16980386013) (lf 16980386013)) (node (lf 210014640652382) (lf 17181491270) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 1153052362329145452) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 7527055291976643887128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 963882476215320652) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 9002839848374808018958) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 105564793733166) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412365) (lf 140754334040102) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 9076897045045469675542) (lf 7584211023) (lf 7584211023))) (node (node (lf 47832447000599) (lf 878300894658461736) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 7379472340983537303592) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 675614713043927048) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1103514964915290292) (lf 8781541981979301953572) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 1080973869248479299) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568160) (lf 864786791201767470) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510223393) (lf 8560226073697495678984) (lf 6510223393) (lf 6510223393)) (node (lf 3293443) (lf 134156391448686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 11068316684945203691532) (lf 7379562404179991855128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 8855401042256591503444) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 1153056754067488782) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11678113930) (lf 918817891968114712) (lf 11678113930) (lf 11678113930)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 7584096337) (lf 1130531062167699512) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 16509747232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 918828892922937388) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 8265006128515753967656) (lf 516157) (lf 516157)) (node (lf 696393) (lf 891787497707929608) (lf 696393) (lf 696393)) (node (lf 1112522164304265398) (lf 8560118003799113007142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412490009117514285188) (lf 117660831105102) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1062926485121400844) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 1153030368606601272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1134990677303214104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 16845471756) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 828744798566613014) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023081257467912) (lf 13087637548) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 135802102669463) (lf 117660629778496) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 1130538759688732742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 1071965570347876384) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 864790095440904244) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 8265096200508301541416) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 135252279214136) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 92369177608216) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 675618011578810382) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 8781587035567761784900) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 9003056057440805912656) (lf 1204359)) (node (lf 92919941079177) (lf 6420241640352802766872) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 918844280381472840) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 108861181181966) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 138004682096672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 8560117995003019984918) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295408787) (lf 14228676692) (lf 14295408787) (lf 14295408787)) (node (lf 3825655849) (lf 16107044942) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 108862657576996) (lf 7852564533) (lf 7852564533))) (node (node (lf 14765490316) (lf 1008913531800387648) (lf 14765490316) (lf 14765490316)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 7305793433487435923464) (lf 1810645) (lf 1810645)) (node (lf 1720439936224313406) (lf 134154378182736) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 8855220865286147522584) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 7896161338824648720460) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8707745986390446866446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 116559910174766) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436465225) (lf 16845946950) (lf 5436465225) (lf 5436465225)) (node (lf 7449927759) (lf 140748494503968) (lf 7449927759) (lf 7449927759))) (node (node (lf 118207768879251) (lf 918841537642201128) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 9297933724652820332584) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 7231799291609604079624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974963) (lf 9076843009546522525732) (lf 974963) (lf 974963))) (node (node (lf 88255274414894044227608610) (lf 112163272900684) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047669792) (lf 8265060175009817395246) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1153045214564942032) (lf 1153035862943596552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3514795) (lf 17181868148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 9298023787849274884120) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 936859236700815496) (lf 1130494775062216712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080992019110232232) (lf 9932374036) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435940877) (lf 954846689523949592) (lf 5435940877) (lf 5435940877)) (node (lf 65424633258023) (lf 109963377180726) (lf 65424633258023) (lf 65424633258023)) (node (lf 132506252353741) (lf 1130512371275055172) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 1044936275599491104) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 963877534184423468) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 8855337967672552390696) (lf 516139) (lf 516139)) (node (lf 794649) (lf 140746615422984) (lf 794649) (lf 794649)) (node (lf 974965) (lf 9002902911963730853926) (lf 974965) (lf 974965))) (node (node (lf 30239724216359) (lf 1080980466318344259) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 7822320306140008218676) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 108861046964236) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 1153035866164822072) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 9298167903037351002136) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 140754333843470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1107967979624333334) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433477) (lf 1130537660848177232) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731837136) (lf 1071971067906097184) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3825410057) (lf 954870335466537012) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 9298122875837170237480) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 107761266884616) (lf 1728715) (lf 1728715)) (node (lf 1711436585662906428) (lf 127556503011396) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 8486285992611741450374) (lf 100065759117336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 9298059833138968330294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 9076473702282449567758) (lf 7852564517) (lf 7852564517)) (node (lf 3522861) (lf 9003056050843736145988) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 1153052360450097232) (lf 1335435)) (node (lf 128104447402121) (lf 7379472332187444281368) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 963880277192065096) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64325255864357) (lf 11543363628) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 1130533259848810532) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167116) (lf 7674737329858134196246) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295441557) (lf 15033172035) (lf 14295441557) (lf 14295441557)) (node (lf 4362543157) (lf 131955623329876) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 6789041405042750504968) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 130852890460196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6510092321) (lf 1135014321366990912) (lf 6510092321) (lf 6510092321)) (node (lf 4228309039) (lf 8265105209906579554348) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 9002893888271801679880) (lf 1826911) (lf 1826911)) (node (lf 141303419248833) (lf 130857453863016) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 7379508360984463310872) (lf 15772000427) (lf 15772000427)) (node (lf 7047028745) (lf 8265105227498765598796) (lf 7047028745) (lf 7047028745)) (node (lf 7047028777) (lf 9002947934765865107470) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835717) (lf 756694357796782104) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 138550143057966) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 16846274670) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 12348489760) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 963877533915988008) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973658265) (lf 7084360464600666636328) (lf 101716973658265) (lf 101716973658265)) (node (lf 5839167513) (lf 8707538817509052563464) (lf 5839167513) (lf 5839167513)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413531813) (lf 963882483530252364) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 1008901980485697582) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668560) (lf 9003074032256896827400) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211529) (lf 8560172056890246201400) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 918817892102406168) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249731208) (lf 1130512367248523272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091))) (node (node (lf 2214699017) (lf 1080947480969371672) (lf 2214699017) (lf 2214699017)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 131956429430988) (lf 1130534361507938372) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 891820483057057824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 1135014320024813612) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 7896125290236420390952) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 7305649318299359805448) (lf 761931) (lf 761931)) (node (lf 974905) (lf 1153049059096592422) (lf 974905) (lf 974905))) (node (node (lf 88859811120682653817520134) (lf 1080981565829988419) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 8265060178308352278580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 130851279847436) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 9076897063737167347768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751668233) (lf 3244397) (lf 2751668233) (lf 2751668233)) (node (lf 1071952929991475342) (lf 100066832859176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1130531059751780372) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623227781164) (lf 7305649325995941199894) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 945853788350218387) (lf 12885450816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 123158724870216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 1130534363923857512) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1099005860212703264) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 1135006073083625524) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 129751499767816) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719037) (lf 135253084520516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338833174565) (lf 10201186328) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768226848834) (lf 8855446061760190873654) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 891790796242812942) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 8781587036667273412678) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 9003056051943247773766) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 138548666662936) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 963875879145553984) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 90169483231246) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 1130537656955863062) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 108861718052886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645284720658) (lf 13690830915) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 31339772813353) (lf 117661435084876) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 140754334613612) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 91270471270436) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165338640520) (lf 963870386754863158) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980123837) (lf 7379517379178834346028) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 7231952413996934955016) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 130855172161606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3342661) (lf 9076897090125446414440) (lf 872488965)) (node (lf 828755251310133384) (lf 9297933715856727310360) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528713) (lf 8855392028460266979400) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 7305739393590442262542) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 138550008840236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 1130531060959739942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007367613317292) (lf 9076734915458884042774) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295670933) (lf 16912769148) (lf 14295670933) (lf 14295670933)) (node (lf 4362543145) (lf 131956428636256) (lf 4362543145) (lf 4362543145)) (node (lf 122609976533143) (lf 6789068426640514777096) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980628) (lf 8560118002699601379364) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351843) (lf 963880282359513160) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 819750794927980590) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 8707754990291166740488) (lf 15101321431) (lf 15101321431)) (node (lf 141303352131776) (lf 134156257230956) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1080981565829988430) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 1153052356020912142) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95667109314694) (lf 864780748853870616) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 12080234548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965261) (lf 1130511270958104632) (lf 7583965261) (lf 7583965261)) (node (lf 131957436235950) (lf 15838576672) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7896026202252887867526) (lf 878301994438541356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 7084369471799921393704) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 712729) (lf 9127067656) (lf 712729) (lf 712729)) (node (lf 135805928259798) (lf 135251071254566) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 125906229502117) (lf 1135019264605519939) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 9298167915131978907694) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 78074720927756) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 8781541992974418231352) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 963853888912998424) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 1130537656016338952) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 8560181044298291658772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080049508360) (lf 13087604776) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135802505339063) (lf 112163071557696) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309215443) (lf 1130533262130511942) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363537) (lf 936857579513495584) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214797333) (lf 918841538044854318) (lf 2214797333) (lf 2214797333)) (node (lf 1564843) (lf 963862685006020648) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 6789149491433807593480) (lf 1827037) (lf 1827037)) (node (lf 1693418338862825528) (lf 129754720993336) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100616656707719) (lf 1135039058432458864) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 8855446060660679245876) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 8707754992490189996044) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 1153030369411907652) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1153051260267364422) (lf 1335429)) (node (lf 57728185999369) (lf 7822176175558769311768) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 9298113881832055013440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 7231871352502177021966) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308936883) (lf 138549740404776) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 138001997414432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 17181098006) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190675) (lf 1597518) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 14227767374) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098995421161226388) (lf 1130538762775740532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679221) (lf 8707610890496253411364) (lf 7852679221) (lf 7852679221))) (node (node (lf 12617678988) (lf 918841539252813888) (lf 12617678988) (lf 12617678988)) (node (lf 1548461) (lf 8265006130714777223212) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 8781478916191355863048) (lf 1843421) (lf 1843421)) (node (lf 210014640652350) (lf 127557308317776) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 1153056760509939822) (lf 2483134469)) (node (lf 1044936279962468488) (lf 783709903281045528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120437257) (lf 1008918473160114252) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 9076626824669780443150) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020005387) (lf 3441023) (lf 3020005387) (lf 3020005387)) (node (lf 99517816152213) (lf 109962840309806) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434573) (lf 12348489755) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 1153056754604359702) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777027746147745798) (lf 878301994170105896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951382) (lf 6051207670890045292552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 9002902910864219226148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600452128) (lf 8707800026287440527368) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3416479) (lf 135255903092846) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 7527136356769936703512) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 9298122900026426048596) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 82473304375316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11678113926) (lf 918841536568459288) (lf 11678113926) (lf 11678113926)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461298487368) (lf 1130533261190987832) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946257) (lf 2097184) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143619768341) (lf 918841537910636588) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 7527172394363048755240) (lf 499755) (lf 499755)) (node (lf 5704851481) (lf 936823494652723208) (lf 5704851481) (lf 5704851481)) (node (lf 135805122822326) (lf 9076626837863919976486) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8412526037914533249156) (lf 131952334995534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 7822284277342989189172) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8560226100085774745656) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 7896161310237346398232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 1130517865075179532) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 891795194289324054) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 123158187999296) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 140754334302278) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 1107994367903711264) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31338296188937) (lf 878307492533633076) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056363) (lf 8855392010868080934952) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 8707610875103090622472) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 17181376568) (lf 2072701) (lf 2072701))) (node (node (lf 127005875298439) (lf 94568200896536) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 900819986267308086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 82472901722126) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 9002947964452679057476) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1153049061915164752) (lf 1335431)) (node (lf 128104447402149) (lf 6641602569237720039448) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 114358739402766) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 138005084799008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 8781478923887937257494) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655833) (lf 16912449614) (lf 3825655833) (lf 3825655833)) (node (lf 7986667591) (lf 8707493781512778776584) (lf 7986667591) (lf 7986667591)) (node (lf 7852433461) (lf 114360215797796) (lf 7852433461) (lf 7852433461))) (node (node (lf 120958896734348) (lf 1080969474624847936) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362592311) (lf 9298059827641410191404) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 7674728314962298044424) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686305) (lf 135253889826896) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 3020251147) (lf 9297942723055982067736) (lf 3020251147) (lf 3020251147)) (node (lf 7047094345) (lf 8265096220299510841420) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 10939990040) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192783) (lf 16846028880) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 11140382752) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615582834823) (lf 107213658636328) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107875993) (lf 7822203205952626606120) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510272597) (lf 7305586267904576503816) (lf 6510272597) (lf 6510272597)) (node (lf 7986896951) (lf 1153049058962374692) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274378863047984037892) (lf 954875276826345539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452064) (lf 8855355985369596788782) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 123709958095056) (lf 8707908112678497615880) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 17181884534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 7822320290746845429784) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 16845438984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992018976014504) (lf 828743699054985236) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214715401) (lf 954870333587488792) (lf 2214715401) (lf 2214715401)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353737) (lf 1130517868833275972) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171728) (lf 1071957873766367264) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 18143619768329) (lf 1080958479508570156) (lf 18143619768329) (lf 18143619768329)) (node (lf 516123) (lf 9298059825442386935848) (lf 516123) (lf 516123)) (node (lf 598041) (lf 6125057697579801018376) (lf 598041) (lf 598041)) (node (lf 7986913337) (lf 8781587019075087368230) (lf 7986913337) (lf 7986913337))) (node (node (lf 88858040197222780681601030) (lf 1080980471888609364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 8265042163909842763828) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 114358605185036) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9003056044246666379320) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 94569274638376) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 1130494775867523092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630988) (lf 140747554947094) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 13422411848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 1130538760359821392) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731804368) (lf 1098992666072973344) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84122774184073) (lf 963877534721294388) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 8855446054063609479208) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 108860778528776) (lf 2056403) (lf 2056403)) (node (lf 1711436585126035516) (lf 129755526299716) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 8486322021408760414342) (lf 105563317338136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 963870381587415094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 738668406630514702) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 1153049061109858372) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 9076897076931306881104) (lf 1597579)) (node (lf 101716168319113) (lf 7527046284777389129752) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416071) (lf 1008916274136858696) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 134149948997646) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 116559775957036) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028331806735) (lf 16845684774) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 8560181045397803286550) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 138552693194836) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 7305550239107557474312) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 134151425392676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 516151) (lf 8855401020266358947884) (lf 516151) (lf 516151)) (node (lf 6510338127) (lf 9076680864566774104072) (lf 6510338127) (lf 6510338127)) (node (lf 141304157569248) (lf 134155988795496) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 7896017195049270280216) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 8855446073854818779212) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 9003056021156922195982) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758734477) (lf 878296495538143256) (lf 13758734477) (lf 13758734477)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 16846323828) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268774) (lf 13153894432) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118209782145159) (lf 1135014319756378152) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288604825) (lf 7379508369780556333096) (lf 106115288604825) (lf 106115288604825)) (node (lf 794711) (lf 8781325793804024987656) (lf 794711) (lf 794711)) (node (lf 7986896951) (lf 114360350015526) (lf 7986896951) (lf 7986896951))) (node (node (lf 95119098552453) (lf 1080976071694614604) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 8855392014166615818286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 1153051256106614792) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260681) (lf 1153029269094957112) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 8265060162915189489688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 1130517864806744072) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 101165002326036) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435924489) (lf 1080971123154092056) (lf 5435924489) (lf 5435924489)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 131956429430984) (lf 1130537660042870852) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363565) (lf 936856480001851424) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910025) (lf 810743601377476654) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 8265060171711282511912) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (node (lf 958569) (lf 107764488110136) (lf 958569) (lf 958569))) (node (node (lf 88859811120685952352403462) (lf 1080981571400237142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 963869282075787316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899151881) (lf 3285391) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176664260750) (lf 105564391079976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1130537656821645332) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 8560027923010472411158) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 131954818023496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 1130537662458789992) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 140753058463776) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 1135014320561684532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 7379508371979579588652) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 130851011411976) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 17181474884) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (node (lf 98530627489893313900199942) (lf 7822320312737077985344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241445) (lf 936826793187606542) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 9076734941847163109446) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 9076843028238220197958) (lf 1106053)) (node (lf 31338833158153) (lf 6641584554839210524696) (lf 31338833158153) (lf 31338833158153)) (node (lf 127007083520135) (lf 1008911876090347584) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547813) (lf 7305649321597894688782) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 7717953587) (lf 117659019165736) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 1130538756467507222) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 114359276273686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840614172431630340) (lf 13691805772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364932) (lf 1130537662861443182) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338624136) (lf 963877534855512118) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058221) (lf 7379562415175108132908) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 7305739390291907379208) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 134153707094086) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1153055660595642472) (lf 1409359877)) (node (lf 1044936279962468516) (lf 6715398552731947221016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 9298113886230101524552) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 7674674275065304383502) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1130537658029604902) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1153035863883120662) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 16912449603) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 138553498501216) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 8707529810309797806088) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 1153022670682914852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 105565935550638) (lf 7896026214343152943150) (lf 105565935550638) (lf 105565935550638)) (node (lf 15034212566) (lf 9002902895471056437256) (lf 15034212566) (lf 15034212566)) (node (lf 1157563658807279808) (lf 135255768875116) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 8264961083723387158552) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 1080987063388209230) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 9076897040647423164430) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597698182) (lf 878307490654584856) (lf 9597698182) (lf 9597698182)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 1130512370469748792) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877742) (lf 15972810784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386017198214) (lf 864785697394393132) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 864792845495894168) (lf 7896026211044618059816) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794709) (lf 828737101985218568) (lf 794709) (lf 794709)) (node (lf 135805928259766) (lf 17181229094) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6641602578041397330052) (lf 1135019269370642508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 7084369478396991160372) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 82472767504396) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 9002902921859335503928) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1008889885857792024) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153051256911921172) (lf 1941613) (lf 1941613))) (node (node (lf 1225023081257484300) (lf 11544059948) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 101717107859607) (lf 12885540928) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1130534361642156102) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 1044943972181000224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 1135014320159031342) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 1008898681950814248) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 7231871349203642138632) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 130854232637496) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 1135039055815114819) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 9298167918430513791028) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1153030365653811212) (lf 7047258181) (lf 7047258181)) (node (lf 3408169) (lf 8560226106682844512324) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 9076897071433748742214) (lf 1597573)) (node (lf 10920940896786378424328) (lf 7895963151853741735960) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 101164599672846) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 138004279394336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 7305739397988488773654) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108257235091) (lf 14228414548) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543159) (lf 14362001486) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 140754334679156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 101166076067876) (lf 8389566549) (lf 8389566549))) (node (node (lf 14765162636) (lf 105564055650368) (lf 14765162636) (lf 14765162636)) (node (lf 16980091053) (lf 900814488709169196) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 9076626821371245559816) (lf 14832804045) (lf 14832804045)) (node (lf 210014640521278) (lf 129756331606096) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1153056760912593012) (lf 4630618117)) (node (lf 1044936279962452104) (lf 7822203197156533583896) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028805) (lf 1080976068271784012) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1153022669206519822) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167751181) (lf 3473791) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573461) (lf 112161863598126) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 16845832248) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 11006148640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84023517546404981246148614) (lf 900827139132686376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 8264916056523206393896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 82472499068936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041811574325428) (lf 1153030367264423972) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29140078370853) (lf 1135017068199903304) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568160) (lf 8265006131814288850990) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345490641) (lf 8781587002582412951560) (lf 141302345490641) (lf 141302345490641)) (node (lf 3449251) (lf 17181818990) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1543577607) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 864774696573861912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035209) (lf 9298167936022699835476) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461608) (lf 6789077440436839301140) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739465) (lf 83568118751256) (lf 1006739465) (lf 1006739465)) (node (lf 65424767508519) (lf 138550545711156) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 1130537659237564472) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 891813885987192864) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13745439023113) (lf 94568939372588) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 900812289685913640) (lf 499739) (lf 499739)) (node (lf 696345) (lf 1062924286098145288) (lf 696345) (lf 696345)) (node (lf 1112522164304265398) (lf 7674728331454972461094) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113556504708) (lf 131954482479182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 101164465455116) (lf 1990887) (lf 1990887)) (node (lf 3162391) (lf 8781587028970692018232) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 8265096191712208519192) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 140754333827084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 936831191234117654) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 131954281152576) (lf 135801968418967) (lf 135801968418967)) (node (lf 5704933397) (lf 1130531063778312272) (lf 5704933397) (lf 5704933397)) (node (lf 9445818464107210014928) (lf 140750776483872) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214797321) (lf 107214463942708) (lf 2214797321) (lf 2214797321)) (node (lf 1126004373065187498) (lf 9298113868637915480104) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 9002758780282980319240) (lf 1827019) (lf 1827019)) (node (lf 1711436585663037532) (lf 108864805060676) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6715398561535624495238) (lf 95667712540696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 7896107283534492270646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 7305586271203111387150) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 1153035866970128452) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 8781713142954398154832) (lf 1597575)) (node (lf 101716168335497) (lf 6715389545532692463640) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899528773) (lf 8855355999663247949896) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 11006148635) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 9076626829067826954262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876933) (lf 14362894422) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839052823) (lf 639585916024897544) (lf 5839052823) (lf 5839052823)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362346521) (lf 1080971125838446656) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 7896125292435443646508) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 8560172030501967134728) (lf 1810637) (lf 1810637)) (node (lf 141304224686273) (lf 17181573200) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 6715425574329711493144) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 8855392030659290234956) (lf 5436416009) (lf 5436416009)) (node (lf 7584161865) (lf 9076689875064563744782) (lf 7584161865) (lf 7584161865))) (node (node (lf 11610988677) (lf 10201096216) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 16846225512) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 828753594659684384) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118207768879239) (lf 954855490918711336) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 8264925063722461151272) (lf 106115288703145) (lf 106115288703145)) (node (lf 5839167561) (lf 7674521149379438624776) (lf 5839167561) (lf 5839167561)) (node (lf 974935) (lf 101166210285606) (lf 974935) (lf 974935))) (node (node (lf 88255274414891845003001860) (lf 954875284275494988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 954858784151945262) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668572) (lf 9076842994153359736840) (lf 140752589668572) (lf 140752589668572)) (node (lf 3383707) (lf 7305793459875714990136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 1130504670667014152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 1062930883167911956) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940873) (lf 963853888912908312) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407855654) (lf 12214452278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 1130531062973005892) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657386792662138960) (lf 1098979471933243424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 31338296188951) (lf 1080971124496269356) (lf 31338296188951) (lf 31338296188951)) (node (lf 417835) (lf 918826688195428392) (lf 417835) (lf 417835)) (node (lf 12691792315561036808216) (lf 90169080578056) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 974953) (lf 8707908129171172032550) (lf 974953) (lf 974953))) (node (node (lf 88859811120685952419553314) (lf 1135023665269669972) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 8855337974269622157364) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 127552744914956) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9076843020541638803512) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677795335) (lf 3309929) (lf 1677795335) (lf 1677795335)) (node (lf 855780147877691534) (lf 95668786282536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 16845537300) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630956) (lf 90170020102166) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 116561655005256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852433429) (lf 140754334384208) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011597586640) (lf 1107999865461932064) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101715094462613) (lf 1008905283517022260) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 9298239969427482083368) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 114358336749576) (lf 2056395) (lf 2056395)) (node (lf 14020088509751603462204) (lf 130855037943876) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9529720846) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 1153051260133146692) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1153056758496673872) (lf 1335443)) (node (lf 128105521160357) (lf 7822194189957278826520) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 1080973869248528456) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 135249460641806) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 117659287601196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 1130504672680280102) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855504637150434525356) (lf 9002902903167637831702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136316053) (lf 16107462768) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 123159664394326) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 8707502788712033533960) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 135250937036836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 319523) (lf 109962102161480) (lf 319523) (lf 319523)) (node (lf 516143) (lf 8855446056262632734764) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1153029265873731592) (lf 794719) (lf 794719)) (node (lf 141304157569216) (lf 135255500439656) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 8264952076524132401176) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 9298167931624653324364) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 9076842997451894620174) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 810737553325326360) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 16509747227) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 13288128544) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 819738705199775878) (lf 878297596391964716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7084382990303170461848) (lf 7822230227550390878248) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510272537) (lf 9076473698983914684424) (lf 6510272537) (lf 6510272537)) (node (lf 7986667575) (lf 127554489745446) (lf 7986667575) (lf 7986667575))) (node (node (lf 125905692598437) (lf 1080976068271767619) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 8265105211006091182126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 1153052355618258952) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 7674737348549831868472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 8855355973274968883224) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 17181081620) (lf 16040943819) (lf 16040943819))) (node (node (lf 5436088333) (lf 1134996726496591896) (lf 5436088333) (lf 5436088333)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 1130538759554515012) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 1044942872669356064) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410071) (lf 819750800632234030) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 8855355982071061905448) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 8707601867903835865096) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 108863999754296) (lf 7852597305) (lf 7852597305))) (node (node (lf 100617059377319) (lf 1135024762163740739) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 7896161325630509187124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 17181016076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 8560181070686570725444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899282953) (lf 3342703) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664227982) (lf 109962437656616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 16845553686) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 91269531746326) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29138736029715) (lf 13423108168) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653868811560468630) (lf 138551887888456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319253) (lf 1130538761970434152) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 140753326932000) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122707067016) (lf 900819985864613942) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 7896017206044386557996) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 134149546344456) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 114362497499206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57727112241189) (lf 117657945423896) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 918839882334961728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1044913185855111182) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 1153035867104346182) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1138821) (lf 3391803) (lf 1153049061244076102) (lf 1138821)) (node (lf 57728185999397) (lf 6715371531134182948888) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 1080969471202017344) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 8781388847497343172622) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 3506545) (lf 92919001325701) (lf 92919001325701)) (node (lf 12282405043) (lf 123156577386536) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 2056224) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 134150485868566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645284720644) (lf 1335374) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 131955086458956) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 1130538762373087342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 7305658340891777351716) (lf 2007157) (lf 2007157))) (node (node (lf 12684796045) (lf 1135007172595253302) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 864785691690139692) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 7674674271766769500168) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 135253218738246) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 1153056760107286632) (lf 2483101701)) (node (lf 1044928033423917192) (lf 7084333434206809341976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416069) (lf 9298239987019668127816) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 8560117990604973473806) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820592747806859) (lf 3383707) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 100067235512366) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523156041) (lf 1130538757541249062) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 9076843001849941131286) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 138554572243056) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951430) (lf 1153002877594271752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041812513849524) (lf 8560181053094384680996) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1400995) (lf 1080973872671359048) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1153030365385375752) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 17181802604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 9297978751853001097240) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1135030259721961550) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 1153055654555844622) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95667109314694) (lf 900827138058944536) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965257) (lf 1130517868027969592) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 16375513120) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 900827139401121836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864792845361676440) (lf 8264961092519480180776) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510256153) (lf 882780298318970888) (lf 6510256153) (lf 6510256153)) (node (lf 135805928128694) (lf 7305739406784581795878) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8412526040113757855906) (lf 116553870327875) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 8264961099116549947444) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9395503116) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 9076689898154307928120) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1080947480969461784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 140754333794312) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 10066591766) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023081257484296) (lf 11543273516) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309182611) (lf 1130537660177088582) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 1062958370958917664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677893641) (lf 878301994975412276) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 1080956277062484008) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7674593206973476683784) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 134152767569976) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 864791189248278582) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1153049057351761932) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 8707800059272789360708) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1153056757825585222) (lf 1138823)) (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 9298167925027583557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 107761669537806) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309476966532) (lf 3424633) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 138004547862560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 7674674279463350894614) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147925139) (lf 14227767363) (lf 12147925139) (lf 12147925139)) (node (lf 31339772715033) (lf 15033172046) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653250196) (lf 140754334695542) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566517) (lf 107763145932836) (lf 8389566517) (lf 8389566517))) (node (node (lf 14765490324) (lf 107215269249088) (lf 14765490324) (lf 14765490324)) (node (lf 2072765) (lf 7822320301741961707564) (lf 2072765) (lf 2072765)) (node (lf 16980353237) (lf 1153022668803866632) (lf 16980353237) (lf 16980353237)) (node (lf 210014103650366) (lf 130855843250256) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8264925054926368129048) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 1135019264605536332) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 7674728318260832927758) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447589) (lf 11677581358) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434569) (lf 16845930564) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449960527) (lf 828752495148040224) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615582834835) (lf 918826688060915747) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719529) (lf 8855211866882985787432) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553853078) (lf 6789077433839769534472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543))) (node (node (lf 55528894341157) (lf 1135017070347386952) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702560) (lf 8855301942174068244526) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 141302345474257) (lf 9002947931467330224136) (lf 141302345474257) (lf 141302345474257)) (node (lf 3482023) (lf 135256305746036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 8265006119719660945432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 1130484879457419272) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 1153003977911222292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214715405) (lf 107212584894488) (lf 2214715405) (lf 2214715405)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579145) (lf 1130538758749208632) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 936849882931986464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 107213927071788) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 7822320299542938452008) (lf 516147) (lf 516147)) (node (lf 794697) (lf 1071931485487104008) (lf 794697) (lf 794697)) (node (lf 7986913385) (lf 8560181054193896308774) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368103) (lf 138551552344142) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (node (lf 3211543) (lf 9002947957855609290808) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 8855446045267516456984) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 16845488142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429613) (lf 1071939182068498454) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 138551351017536) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820693) (lf 1130533262801600592) (lf 6241820693) (lf 6241820693)) (node (lf 1085498367919587536) (lf 1044949469739221024) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825475609) (lf 954862087988478004) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 101164197019656) (lf 2056415) (lf 2056415)) (node (lf 1711436585663037500) (lf 114362363281476) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8486322024707362447522) (lf 98966247473176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 8855337975369133785142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 7674521152677973508110) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 8707908145663846449220) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 9076870055333542608976) (lf 1204363)) (node (lf 128105521160359) (lf 7084324427007554584600) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 954873077803106376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 129751902421006) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 16845668388) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127393965) (lf 1153022669743390742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147957909) (lf 15033720928) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 123159530176596) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667543) (lf 78074452492296) (lf 7986667543) (lf 7986667543)) (node (lf 139104664576213) (lf 129753378816036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509830169) (lf 1135012670153392192) (lf 6509830169) (lf 6509830169)) (node (lf 532543) (lf 8265060173910305767468) (lf 532543) (lf 532543)) (node (lf 2072797) (lf 8707745983091911983112) (lf 2072797) (lf 2072797)) (node (lf 141304224555201) (lf 129757942218856) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 7084360455804573614104) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 9298113888429124780108) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161833) (lf 8781587005880947834894) (lf 7584161833) (lf 7584161833))) (node (node (lf 13758472325) (lf 13087473688) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965263) (lf 16846258284) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 882796790993436704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 954870334661230632) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 6715425583125804515368) (lf 106115288703129) (lf 106115288703129)) (node (lf 712789) (lf 8559964864919107715080) (lf 712789) (lf 712789)) (node (lf 974903) (lf 107763280150566) (lf 974903) (lf 974903))) (node (node (lf 88255274414894044026257412) (lf 963882476215304259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 963865983540903982) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1153049057083326472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 7674728341350577111096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 8855337958876459368472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249747592) (lf 1130511267736879112) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 140747420729364) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436088335) (lf 1008913529116033048) (lf 5436088335) (lf 5436088335)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131955422757064) (lf 1130533261996294212) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792527921232) (lf 140749836845088) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 2214797335) (lf 1135001675037114412) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455200006170) (lf 7822338313941447966760) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 6789140484234552836104) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 9076843010646034153510) (lf 7986815033) (lf 7986815033))) (node (node (lf 88859811084653856798556166) (lf 1135023667417153620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 9298059832039456702516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 129751768203276) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 9003074058645175894072) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899020805) (lf 3195245) (lf 4899020805) (lf 4899020805)) (node (lf 1071961176664260774) (lf 98967321215016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 1130504671472320532) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630434348) (lf 6789140491931134230550) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161436819) (lf 12886237248) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 117661166649416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 1130533264412213352) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 140751447654432) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 1080962877555081268) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 127552476479496) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304224719085) (lf 134153572876356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1384489) (lf 112160387203096) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 8855401025763917086774) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 882783596853854222) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 8560226107782356140102) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 9003074085033454960744) (lf 1597587)) (node (lf 128104447385737) (lf 8264916047727113371672) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 1135017065582280776) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 17181032462) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 123156845821996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 1130511269750145062) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368015970476) (lf 1153030366324899862) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12147925125) (lf 16107044931) (lf 12147925125) (lf 12147925125)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 5534689829625983565832) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 17181212708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 352291) (lf 109964249645128) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 9298167914032467279916) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 7674737322161552801800) (lf 778327) (lf 778327)) (node (lf 141304157438144) (lf 17181769832) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 7084369463003828371480) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 963886874261880910) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 8781713106670514438158) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 109963242962996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 16846340214) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 13959299104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963853893275631750) (lf 810742501865848876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 864792845495992488) (lf 8264952085320225423400) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 712777) (lf 1153003977105915912) (lf 712777) (lf 712777)) (node (lf 135805995245751) (lf 130853024677926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517145063557) (lf 1080976073842098252) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 8855401021365870575662) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 1153055654153191432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 8560181064089500958776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 9298077831044803428376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7305739396888977145876) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436088329) (lf 1135014318682636312) (lf 5436088329) (lf 5436088329)) (node (lf 105015777091751) (lf 138550679928886) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 140754334285892) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 1107993268392067104) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619751945) (lf 900815593925050414) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056381) (lf 9298077839840896450600) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 1153011673687425032) (lf 778267) (lf 778267)) (node (lf 958521) (lf 114361557975096) (lf 958521) (lf 958521))) (node (node (lf 96218610196615) (lf 1135024766928781398) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 8265096207105371308084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 8707755023276515573828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 112161460944936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1130504671606538262) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 8560036930209727168534) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 13690847308) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 1130534364192292972) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 140753461166112) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338640532) (lf 900827140072210486) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 135249057988616) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 127556637229126) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338833174537) (lf 123155503644696) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1071934784021987342) (lf 15906676933) (lf 15906676933)) (node (lf 3473717) (lf 8707908146763358076998) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p34839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18bc22a4b85802e04f2420cb851081436e32b86baa1b318bc20550d78c5a07ca86ac1a503e9434e076813ca1a313342d950cf8b1640d2866c38b0765432e09090c98222008208dc10d02360082863c5d30e49431611a827a876716441d950c38b1a141a860c62b21730f3c20750ab972216aa84dc3cf0c5e103a81bc1a50c5e07d280fc381077d3b462c384cd0915308e1c183be907b229c41e47cb90f61f2a43cc88b10f1307e37c8722982f1d943c24bf1912a206a5f7c62f03e51ebe3d7884097ab226c3f44b91a09a21725c1c59510430e040c847d9904221643ec4b5186fe424a59dc81b112a213a594c595206d269e2cb89a694af206c44a8870935b18dc7cc49a7871e06423d5c70f06f21dc2065c0cb09a213342c3909b0f2e1eac81b838121320ee417f90c10702308c5a882ff17220e044d38bd5038a2fbc0d6833114ae026403c8d548f57161c26684d10196426c3cb8ed10f560df41dc90a120860ca43289037094a063c84c8191056e048c04c8481165226b460f8b4d182e19ac31b870d203d26b63548b8316762d4a3dac38107711eae3da8587099a1344065909b0f2e0e041dc832f0662194481b84a52132064404c8481165226b43358f970c6e1eaa4d6c9ad17ae2d4c0e28beb8c6e06b478a4b29965228645c9c63700f235da5c1c66b208a034c6bc47b5a1360e04065909b0f6a0bfc1dc4b3b97e21cdc85c47ab969a2d4c5948b3b0d521c3c1bc866b0f561dba3dac587099a426c3cb8ed1094a2afc3da873715a11ed681b87b517d62e0c5f886a9214e19ac5c6d0ab0da51ed60c780fb206e0a0c3da8c1f171a1c3c1bc866b053e1dbc452c7fd112222723dac2830736429c85788a511561ed43d687f910060b5c3ad818f01f60a7c1bb815717254306821832f17dd42fe3b386fb0aed309e31286ba97df30746138bd517de16840c7870f06f20e6c39b828301f61e3414f90bd914a229c3fc50bb846a09da85bc61f0c953b4684d8797019613442668ed1208642dc76090bb1d8e1d44764861f0c9617143af8745065e3ae285dc5f70e4a173432550b78eb61d543b08ec71d923ae437c832f0e4a42562e087449da3321c84d879709a213342d68587094a1944760875b0eaa1d847638ec91d721be41db8ed1184606440c7872708ee13f42bb4ed18ca23b043ad8ec7212a1d8475c818f056e42da611c18f022e048c52b854d1845194e3ad875f1da1194632885c10ca542e631b90ae9dab3b543b08ef8a16f1aa476290b3216a1c9476387510eb642ba85ac5cd0ba61aea859c5c10b861aea82ec5a120b942c63128744a15f1aa485390ad8daa42ae45288a710fd226636988838f5e220a3d5c8990f56220436a863714f942a68248896a14f16843548788a14b0dfc1dc50a386760ee2850c3372081426e26884cd0b0e426c5708afb206e06545798a9520da1684354839706e60c6440a878ea1371344266858715c22bec81b909aa13f0dcc81e509ba1362bca84ec2fd06ce09fa84dd03d06e62a5284cc0b70321425e0d381a906d9424684883aca12b30745a686371d8217dc3295093846a0972848d0390f1d40f6354903ca11f117c2bb508d86ba09da845c765071a1a5c3c350898c6e1b52843c0650189421683783ac8f8b41bc1d547b18f621f12841c3411d7142060dc838504ad41fe14f907d901e1fee44d87faa0f70f441e98576a0f30a0c14f504fa09e1b5a83bc66b049d41d61439073846a0e141b6507186321c3c1d5876f20df4134407504586f619ac369887f11021ed43d5883d11321dcc2ab904494730c9418c8a38a0db27d455f906b870e045c0c75069832206341c38124a0cf0ccc0c1505f823a061282dc5f70c95292630183f08fb71f4c361c8930fb5032e26884cd1492032c1c88afb0d860e8c5798ad10d5216841868bc90f1d411e3c68bc9a0720ec2361c0c917921b0636085cb0d852f265558af301821ab46ff40cb95c20e840648aab15e603046fa40c98192003c0654a498b0e133426884a5208e0e441ac8a4907462b8457d8aab15e6065435685a113ea1e3c81b818f022e229454a8abf0f6a0dcc18c880d0755292626684d114922bea40ac8b107561ece3d98814949313345248ad08fef1ecc3fb4a49899a1344252904707222924570830d075620343da88a515e61aa45e44bfb8d562f2639b878a90cf1aa42d087370f111e9e3d388670b7d29262c384cd14912e1644288ac94930d640c78b8506e60ddc5e48117024629242a68bfa970b40dc5c2819506e2416a823c5870f2e0ed41d0905f208d2e4e81b905b06f22e4a832c78f20c709a4830c8ad0feb22143fa505f95fa0dec81b8a94a08f0e441b1835915f62aac5798afd01821ab42d0878f114a22b482387b50f5e199433587c110fe1fd454a86d504d609743198637039e02a453e80e300e608aa82ec6a90f1d416e81b818f1432045c5bd505987421e7282bc26910fe1fce45387f2a0ab03b4010505389ba1422828c6d30ee6413e440904d91362262825c05d0189412645388a4a08f229445687b50f5e225c4208773208b15642515043866a41061be83b8a07f0e1412c503d872e16843c7903b875e40e645288a7101940de05d903587160642819c59b0b5540c62e985c3071e165c0c783b30f0e045c39443b38232063a1d8c3b306920ec2817c45d0911) (ReplayFast.packedGroup 6 0x139405e8485031e03b407785290ade0db23a5c3b9065e410c1e6836b034e027401080bd0b760f8c23c8485031e03b407885770e96169429691a30e5e1bbc3ca86a5233a065c8d0c54513f5467654f8b2515b62b2458b837b0e1e16043b8839b21521e2a3a5c18f01e203b42dd836b20861b1c3a5879b0f0e42d4394474ba33a14b488c916d23261be439447478e8e17343a5519da33a46828bad17522d645128d0c9ff0a862c728cec4c9232f3e347c786c91f15447e34b879aa1e7226c45445bb822245da241d197223e0dfc2dd844b08920f34042808b011a2ca48c3848321e602bc8d0919d23461bbc2ff83f3228a16440c781110042176c0d285d10e8a0cbc11251a39402065c591448396520f340c581910a02120c1f9860704bd4686045911f06fe2ca48c385bb08961124057919f233b0214895919d018507d631681f4a32f447c2dd844b089202140458b29232d467e8c9916ca33b0e84852821504ed45d68ba872323371be488651978b721e641bf90cf230e45ac8cb916ca3330e848625197a3262c1c58884ad231d464e8c4918f9f221d6c7c5518981ae1b3470a516d9f1e035c70c511f871611248c785bb08960f34042808b011a46542b1856f0322063c5949187015e465c84b918922da00842ff836d021e1e1c11a86ef23262af45718aef15522b945768379095a1acc88f51978116021422485bb231e46542b1819121e62ca48c3916b08960d8c12c85ff231206941128279074a0b8c8a25193832a280c4f68a0113ee0dd48c951958b1616ca8c9c6ab2323130c88f518f811a45fa8c6c36304b143261c582588b770f34042808b0b76175c2e18b2907160fcc2c88191031e02bc8645189879a443c594838b219e02bc0c790c907e5443e1e685850b0e0fca879c0af21e516ee22483cd010a022c046910f231218948c6837f013216ec10d832f04b2095c3a28487015e176c37c84e7004146362dc917ea313112488785b9011a46242dd917ea31311242dc808d22fe1124225808501160dfc04c83bf04360e8412c8257090e02bc8c391888b770d741b183be8b7316ec2b185b8901322c41ab88171011462e45588039122200a8c4c0c72289406e39b901a89cf0f342e284e707e616440888508a30f0f3430183f30b22140c0c751858e4a45128c0c729228943ce30383cd16520fcc87991778b22063a887d10f010a022c8bb8b290716063c0c880af230243cc12c51838b821af2879c3cd0c0e43cc08883f2a3030e2c0c78b29079a08dc11a811107e61704362517fa2fa45fc0cc89f2a2ff27fc8bec197032a2baa8bbd10f22ed45ee3a2874305e214a28bcc2e90a5145de04583cd0b222ca41f986070b92180c2e085c50aca112c22480850716096412f8367046e08d40c480f922ee45e41748744a2f344ac8a2d14501ae386c70a874f1c3945de11281f505e244328bac3350e5945ce1d086bca2df033c6e9514f89be1c12887c6db0bfe112c22483cd010a022c04682a916520fcc34c877b0efa443c10a821b0d7617448a787970b6615ac3608509046a095c8b582750746048c1a0516b813603128a7c77d0ef61b6c8b5914f22dd45168a28f8aa2e3035c06e8dc2a2df1d9412b836d22db02bc0c780ef0041443e613910da21a443a11bc1a7046e00828b5c3b50f4545a630e86baa2cf0b340ec516587420ee28b1c0130bb9458630d83fd878e0ff27ecc75b0ec23f628afc6270d7545761e3805b07fd456e143836ca2b3069431485dca2af1b0c3db5155842a18a403081f0a2a722543dc51518d8621ba423d13d108d209641288930f6d453e11a86c0a29b005c062514b997645263a78cbea28f08d413a51459f221d3c7c951438e9e3bca8a0c5dd0ece1bfc2bb488f8c3a19323d6c7ad111d44fe1ba876e87b70f141ed43f9878e0fe289ec893104944ee7568ec103fa3aca89cc19b036544de02f8090a26b036406f8dd2a267057c0a9816b1c991afe13a86bea25b0de43b750598c3a192a154c6db0bfa1ddc34d86990f3a1e6c1bf8587225a16cc129856f0d8242d482c90a50e4a0aa41b65131878a179421483daa25f058c2798a6ca25b1e741bf86c1216a416485282350e4a0ad412b512b846a028406151298e421e0a893c58d07c2122a87dc39521f5449638e87170bb9448e39a8788a2430dec338877288e716ac1d7886110c6204a237c46f0ab211ca88fc5830cd2414288ec5930f09406625986a920310f0e3b287830f0a1be42fe85dc8783068c01c8605056a086c0e5409987860d641e040978132001404b511b808a0fb288cc0170022031288bc65d08c5445604f84770179103e036840ea22716ac3c79111a092216a207c3cf0a4a18ac20751098a4a4422887cf610eb23e72886c7610eaa3da2885c5f907d513fe0d282e5042e07ca27cc4f909fe15da884c2f121d5441e2fb864ca20b18ac881c6f922030ba43a450ff851e0db287ec28705e943ee1ba83aea1f303b40a150f7a1ee38f43b08e2aa1ef1d643aa8e26a1eb1d5476450f3879a068c0238020a1e313742bb44838bfe120c1f950ef846a095a3e4c8950f9143b6303804707dd1f5644a87d4a1d71be43a450e986022812873c62121c14396077836c90a321ec42850e381460312204c3cf081143861e7840aa1bf189c3178276a1bb069486e50d9879e436286ec1f30c46)) (q (ReplayFast.packedGroup 6 0x202c4365221879e01b4292840c912b1634284487d8c42102e1e78063081521de44a88768d6b1ad43f1880b10f92016453880506ad477e31091de820b03ac0a884f30062041290fc38505894876164921b8df21d1290cc3cf0c4211142055217834a2fba287c037011d142e28585650a1d459e02d9166a42b04942c88820a42717dc36f888e87e30f341f852118b220632907c5f7241b187c326520b8ae215b429352098702062a903c36704e948161ae8274a4070e7c179835b0771479e22591e6912700c427980eb07ba04b440c87cd91261f32900c2e9028547ee1e6804123f547fe174814085630ac4153836ca2cf47448e5819d22cd47f616d836c8f7b0f1c16987bd23a6472e8e5882ca3f7121c1f751f9890a11e42bb51df8bf2477a8fbc51b0aed47d609b8182a3e701448e851f18dfa0db28f7c7770f3947b617582ef06d921a644a88690b7d47ae0d281f2a3d3188421e91e78bf2193a8f2c503056e1ca28f1c19d009e459e30c9166a3c3195c34e51df887a192a8eec2e703e543e60ba90f8a387470c34c51db8df21ddc39151d98a4615da8a9c23d06d9206e8a9881aa3af00a429751d58df21d0a8e9c19d0c36076227fc62309fd47461e386170a260ffa8e7c5110e8d47365f88826a39721643f051c98ada12228e3c5d30d7947162e986c4a387174c391452f878a17bc27883dc8a5b14b42b5852ea1b301bc86c51c189ba14aa8dfc4f307b929261e68a488f7b185c28c83fe85f721643de42f985f20d8417d51bd806a469a8ddc5f70c9d46e60ce87dea36f0024002813c90f7001409f47df8c22015c0ec4407879e101a3e8c7df10f61f42163c06908150b0e163835b058546d62c291b38b4616ca5f7c06f17dd46c608c91af8b2214228d6c4cd0e592e0622385f90c952de65c08bcf06f62de25c0c37506e20dcc5c04145806a023c00780bc828305140088140a357068c01f81c4a3530c6c1818315147d37661938323146d37566ea8dd30d9a3762396c5850b651c9e39685c50e4d1a8e00b80b120d11a7e35185c30d3d466e26685870925463e2c180ad224219c4127916f913e1fb644287ec98171c3c3898c0aa2db063407690688fe31e742dc41f5902e1fc20d9c1f5011a06cc1c0917ea29b181c0e6514585e20ba4112504589f615da71dc4b72089120e37c8724836707d42258449010a16e42418797076e0df488681b31c2f1be43018724836706cc8b5916e890707d42258449010a022c0468483071e0e1c70b914523361c9270bce171c7545162c5860307ce385c3a5914d20d1385e8b581b2890707d4241844b08920214045808d042a385c71dc74b0b160634062801720d2140c8b74e1786ba0d648b582751c2e464c1c78387231e180c392872d0b9a174c1f086a10d8a1bba70bc6c7231e16e43bc879c83eb120c21f844b08920214045808d03ea385c10a8e3b228a1b1c8d48603221e06448b5818f230e140c15b84870e5242d48b651a98d8e16e48c7916b032246962c4879ca28b16e41e6914507c20f8c2c3819122d646748c9818f01621e4c010810f0e5a463e8c780d71c361d6c70a51458b1606448c385b3017a45ac2b785a3013a45143a3918585c60b741b64e3b9c2e0cbc19a91950b721e643cb83b50ac615bc2d190970e8e38ec8c280c5002e02841b68277216a0a4a8c2c74704fa42cc85a91849c7716e43cb80c9031e451430185030e59385e70b83b9073e162c2d985a30e8e443270bc58b0b6606442d1916b031e43cc71d91931c2e121c8c381b2a327464c500519f8cd641428cec8b3032a23da8c9c19515d946261d182f29c77162c0c781910b720f343c981b30c06461c281872d01621c8c08785db004106ce0d980d71c4f38ec71350f381da04fa714c5c10b861af2713ce270eb638a271dc7610ebe38ea41fc833113620fa808c9ed032e2ad26edc4b70992130c61547e9a1e61fa20d9cddb20221d7c7e5402b833600ac12381b29bb71d843ad8fce83eb112c224808b03ea376c0c88595230e463a6edc1910b2a376a8c0c6f92161376e06e8dd5230e376a8b8c0ed024945be8c780dd1baa376e3ad8dda8e9745c48b78e1283eb120c2258449010a022c04681f50e95385e8c080d71c2a1b3c70b51819ebe3df4742816f0a2a27f28b6d16d2312465a0fad17f073e0e843c2919303ea00640d185db034a17242e880bd044a1d141f083352301464e1e68591090a0fcc8c385c50b821d148a247858136030a0fac18f06ca0f348c980bd00420f841f18487021e07340fa872d0e521e1437c83b5221907d61d0839f228a07d411283b50dea468c360919ea327063c1d0839f06ca0d8400b80b1230e45148ce83e7024607340fa8225076a1e0c8d285cb0c4a1a843779192a34b45143a285d30d421b1437a9193a2da464c8d1519d879a0fcc0928607066a0afa3a5c483087e112c22483cd010a022c046874b0bfe121c1f980bd230e164404d809d031e048c8bf83b9065e46748d251a7813602f23a5c74b077e45fa3a5c74b22fd45d63b2879e8e97410c1dc832f0e9646748ba80bd230e026c8d2c747228945d61dc832f20860f841f18485031e0494077836d0eca1d1c8ba519da33a46948d38125031e15942b48527212e0db43808292a34f137409e8528a34b15ac2b1856f031e425c1b690d305261c04296519d802e) (q (ReplayFast.packedGroup 6 0x4c86315840a9017202c450531f8c0a071a98ec39f203d4c6e2318576a633227c41b8470a62f17f439293158ba61a62989c39f20830ca482041c580860712988c1dd04e94c3e2c58820a61b162c0c8530b80da1022984c39f06620ef2983c3a3248609fa412c04f0846186c03f882507fd4c160b990f2a60717ec980c039039106260c48576a5ff1fd4134505580ca415291cc7290e460a1c91c52fd81de0a4a40dc069248914be40d852ea4df13dc937427380ce09ca97dc7f9053d4be62e98728a38f17348e352f7807e072296ec60725b94bd63708b80a5af010c96b52f38bf6223a978c6fd05254bbe01e83cd0a06008405883f2a54b181c02392a4a5db01ac17291eaa5d7010c30282bb03954ba602083eca5cf148c85c52e58c0e011c1f952e3813e445a970c02900fd4b7e2e985c30e5148c61079230a5bb011c1f852db8876218296cc5f9088e2182928c04524a121860208860a54f084c95352d7843a17ec96ac2b3039517c614c85f0a5a701b487352d18be60f6a964c621259117c62f881b4a59f117433152cd8c420b1a965c1f70ca14b2622082c6a58f18bc0f852c580c2023a961c05705960762960c60503954afe2b1852aa57b0e1484952bb823a414a95cc13101f1025602f817701294ade2fd81c8a56b0e8482152b38566062a958c5850a0e4abe2b585b2a55b13cc1ee51d98a3a4762955c51508360ffa930c61d24c14aa62f991390fb20f72953c6230bf64a968f581f1039609c40e452a38c0e072a950c37f07720d8c12e529f80761124049529d8c0e072294dc05f02ee023a94cc03903894a5e3ea81b4a52b018c2228092a433018c90c52358076112c0495233822e0e1c449c595031d124e0278203246912362468567092509ce13988928cb70164919425386620ee2120c36d04a6196c1205293873e0eea948c6cd1e314a3e14382bca51b18b40f8528b847a17723bcc7790e4d4a2628183f2a50f172c34c4241813a0902942c75b1e354a0e859888ea50318742fa86d90c9949fe2ca9264a263119c898527d8bea193293dc3a1077949e631390b8a4ef161428352758b0e1222939c5910a0d044e08980f8a4e31be4920526f8bde0f72936c5171e3949ae1ac82fca4d317e41f752678442025a92fd25f1e26035c75652658702063a92fd25f1e25498e279918ea4c31b7c325525f912237ca92ec61f23a9226e44d8f0ca4b716540c65259a39a0ffa92bc5070ae2122a92ac56d0b652076425881ca4a73c9c3b08f20a4a3140c524524f80c61022926c45f014d42761d1909ca37f0d9c17e518fa2521794018887117e20f728bdc60f07f944a62f2863aa247472c8e950998bfe0fba794c6df0ca138161d087b4914f229c702849b1e5141668599058a0ef42d4920503191223c4a76ac7990131381e2c5818c914f126424b8e0691373c541008f02912718a40f846b58caa1ad2448c0d71c051036310840c9117054444948858c5a45ea436c37b231d139e00484e68553195c154486b8ed240c2431c37b20ed194e3298ed490c30f3492647bd80b61ef242cc7652251215e2cf912290ab165484c41b1833606c20dbc19b036d06d60cd81b487af0f141eb43d9878a0f621efc3c507bd076e0ce81da83a706740e943ff878e0ffa0ebc19d03ad07560ce81d487f70f1c1fd4817885a46fa3e3c8170f8d201e43188069087218c430483990c6210a405c86310711efe40587be80072164001482d90b220b241bc885106d1f0e44287c28ffb22443fe47a991361ea21abc89b06ad20ce44d88328ac3229c2b04801914e2002425c88b109516fe43685be90a721ac2df456190a61582403c8570ac11ea642a856086af201c1ab40038f52000a8e9c05b23a547ce21191f2858f0f3c163514d834645328aac1a522a9453e3b3914e805717b4015516180b6458288bc3d1222d44763b2911ca2370f3488d50a587424292885c3cd22151c163b387048483069c12041f1834a07c20f7c1a503dd118e1e88462839b068c0e641cb8346072a0e3c1a3038d07260d181c883db06940f643ed879a0fb21f9c3cd07e5198e3b486628f071d943c147818eca1e023bfc7650efd10361e7840c852706a414944e987a613a20e2c1a303891e1e3b2878687df0f341f743eb879a0faa86bc06b21ad4886315922089ff01ac27f503780de40da876c3cd21d9422e2c9908aa49b11fc1f7524b86ce0d8c17a524984e61b02923c4dd0a4d441610a923084bf1494882425b84b60d7412f5225887e43823efc06321711f4602b819d244a1f443ef51bf806246fa922c62721c147ee32b8698a0eb17fc8fd4271874641d20f9c21500c206948aa862904da09c40f951dd80c208548ee47e390161f8a0f9c1f324870b641b652418c4a1d0a8a8d1510c75444e2ce9112a47f023c00380c6a1af069417890d6a47b0694173862d03dd1a8e2ca86a2a3bb06948ee51bf878a17948df5233878e48ca84dc62d05ce43aa822c06f213514062809044a477067413281d687bb0f141ee41d9833a076291cc38906d948de1748746a3b717f48ed5231834a48c291ac02502ce01fa919c51507fd2fbe0d282e717dd48c61728beea45f01a485c522d8df2479630191e4a3bb18b48ee522b8c5a1d0a914c6590aed489e3bb86989037206c03f522581d6054409651f78a4247da911c7e30b7e) (ReplayFast.packedGroup 6 0x1c5454a838319560ddc55f8597266a41b4994833515ea02643cb8546a69b1e5404c53298e2a2a546558377157e165c47e8ae10706063c9948afb0f2a1e0c15b8098a6531c5454a8cab06ee2afc2cb88fd15c20e0c0c7933515ea41b436393290a8f151c57c532987061e5c3c182b724f64f72655c8fd15c24d342c993cd0f2e2be40cb906d269a23f457093cd0f2e2be40cb89f50b260e0c38a8a9527be0cec1dc825307220e845688aab26520a0c1838231115232ac1ab53df852a1e5457d8383152a29f4328831d0c6e06b49ef8f23038e4f8630286010f0d4f7e1988f1515a2071c39b85c50b821d147ce53db866e02629e6d34d11fa2b841c1911d0d1a164c3c18707279a2aac9ed934711fa2b849ee809911fa2b8417f833b066a0cbc4fa8abf15a21cdc141878b11521fec0b1829ea7bb2bec55593db14fa194431b86c120414f369a28ae0a69b23f4578934d11524f3457c8ae10f2e0e0c9d88ad107361cdc1df83a115561e2c9edc6b315e54f369e6854515e94f3647e8ae107060ecc9ddc55113e94ca62ce9328a69b1c5454a93bb11fa2b84419934d0f2e1e5457c8afb0af619b425f93cca7b308c4127534d91fa2b841c1934d0b2e1e0a9a6c59711fa2b841c1934ca77702a44d3534d8e0e1fec47e8ae101320bfc0c780fb056e2afc14f8283277523f638a934d0292066457c858b20da0c6447e47758ce2160c3ba53d5871e305a9e9c4b70cd64e2a9e4c58322414f0e3d9883a91fb2a549ec858b06e623f433293d527a62bc49e18afd071e4f2460b53c386e619ac57d84d1072e0eac406880f2092413499b87ab15ea155c8da93c2a7ab4f640548247134e381c57e80fb02320a8c57a87fd113a4cda47ed3d50152269c47e53d98e1e1c4c57e8af527af0e3c1d953d58b160d3c07d818f071e23f657e88fd22594f4e2c593d315fa0e3c0c783b301f62bd49ea8713069d4f56332866d182e1e4c57d434f86e60d3a9e9c5830f5619c447e434fa76a203c1d58351069e4f46127829f279f1ff43f553b597aa1fec9da53cd88e2116c57953cb88b611c29e4c79327914f1e2d185b6a76b093c1aa829ea7170e5c354934b8b424d4a47ec373113a227c45187fd0fda1ecc1d58351069e093c054930d1c0e0e1c07d8abf0e1e0a7a38ad34b269a4d2c0a488fd03322be41c58b29219a162c5788af5031e41b42bf80fb27162bf438a837105fe4f1c9da538b86e20bfc9c593c9872e2bec1d593bd901a41249de48fda7922bf41c6934b27962bec0a4890111fa066457c90cd0b164e6c57a906d031e0dc418c871301f60e5c1d5880d101e41243f987fb053e0d54140828315a204cc4298aab0d56099c3c581cf0e5e0be2429c1e52311000e0018852a7974f2c9e48afca7974d2c1c6938b03322be29e4c14926960dd40cc8af907162ca4866858b15e22bd4836818f0b061c3418c87ab01f64f1e45193810f660d3c1d5467f8d1619fc2ee53c5872e4e262cf9388a7871e3439a8af6a7831cd49dfc3970f194ef682e8af284a70e7c12953bb95a24ec61cf83bea6972b849d8934b0b1616444fa8af90a8e2bd29dcd313276f4cac56853b586f21c543b8534ba76227d45948af106fe065c57c934b26e62aac1df8af3073e030425685a108b61acc56884a30f5e22b4995534fa6a61b4c2ae934f11014d2e1bf819101522ca457887970f322bf457d934b0b064ed43b687ab0e1a2afc99a8af4a76b130c2c1837f112e227c8248837110611c42ae932b15a20e7c9bf8a7d27670cbc1dc53b19652433457a93b115fa4ed41bf879727164d829d8c8fd12024ec455f8b2915e2433457a857f06fe0de438a8771113a1ff49d982ff06622b44141829f01f6063c2c593b58a8a2be29d9cb2915e2433457a857f11fa24049d88abf0e2a0dfc9d980fb07720e7c5688283060e4e029d9d0cd15ea0dfc48088fd030a063c0c5817f006a162c057805f15f20084098853315ed4ec61bf8337022e06140c5817f006a02bc02f8093004206e414482bca75f41249d6c59d26554eae1c6938aa7530c541d553a783720af29d2c6ab0f1d4e8e2ff83f0a7431f143b8539fa0de1dca9cec80b08d94e6e2c590cf031e00f4057810900414e66141938186f24e029c5c58927154e5e30183eea72b18a40f753938b16063a998c7370f1a4cc43b153918192386a9c7c4e101f14e360fd8f3ca7171e4c9ad53898e6a1e329c3c8970f554e1612b93838c02072a9c0c29f0ffa22743b8537f8c6e1b5a9bec33b0102060a9bdd04f0ed94de608b82c0a6ef06e49ba877704b14dd60dc82bea6e70dfc997537189ba14a29b7c1d105a94db6141873703a20b5440188ab26554dae39a873717d94da622d84a2a6cf18dc3b1536580ce00829b1c6ab26a54c562e29314a6c3135c2dc535f8e1a1c3c5e8535d8192387a9adc68f182d4d662c087aaa6af0adc393535580da434a9a9cb8d0f1d4d46631815319054d3e4198470a69b06544fa534b95f64d263348af0a68f0e74555534587064cba9a1c62b080d4d06420849ea67f168422d9338a67b1acc3c7533b915241343d553398f1e2104251518da31a0ee299bc5810e1a1dc299ac123031d4cce8548770a6631eb4455532f87420efa996c58b24c94cae1cd93298e6e1e32993c56b0a094c962d185b4a6470cec04c48458c4607ba3fbc7f71089)))) (q (q (ReplayFast.packedGroup 6 0x1ae42ee5363873a4d8a998c39b26614bbe30192eea4b3105c92c54518c225142a1bc04f286d1a8e00386a2a81f180ca0753a5873a4e92a47c4dd27fd50662549418a0cb1684832424b863a092a9bac38526e9124e21c8492a557016495552a980664aa2956c03125594b4601992d0a3af10bc8eb526f806249ba973c62725cd151e0ba8546a60b017c98253358b224cd2838c37520e13f663aa8fd8a8e30e041d952f18c0251c2156c2ad25e14a263019288a53b011c94e48fd870623f298cc59726314c0e10f9302a29b011c8a653cda79a0922a46d0ed20ea095aa45c191284a02f2a44c18f0322026c865548783c6017411341218242064a8c4c1dd231152162cf83970e6a4faca3c54838b0e520626885b0a8ff0dcc1d4540f87d61654a07539b87164e6aa3ec05d04f151ee0f086b9217551e619283b085a341243c7878b0abe0b444025477870e0eca611c79518454446888878ca6230e8c988536584ee09ec04d9364a8eb0dd499b54738d2e4472a38c03f04aa073292cc0290bca183c92c807f0f721edc5f8913d07ba14dca1e52598c1e00a42f2854d0a8649641ee52f181de4bc2944c045251121f6225887ca8df00cc2f983dca8db017c0768173028551ae68b8e1504063822719c423087238caa34ce031c1207ec68b51c38bfa470aa33c00521c145468a881d6a4c710b49315163802a458aa32c1df04e9518e24084d6a8c317941ed50ab8876517a3b9d0ab0ee5517e23e90eca8af00fca2b545d8bea512aa2dc13702fd51660b9808ea8af180412a81c8a8ab099424e8aaea2731f6c89c5453806a024aa28c5e1040618ea963c06f258d513e0ad85151049513621680fea87317fc01d84492871512e372864ca893188c32654478c46511a863d0c70d35511e10b864ca83f010ca0f544584261932a21c5d30d41510631486baa87f189c86d543d80a20ffaa1dc3cd079e1152a1cc47d07dd50de0ff817100fd50d62e586a0a86711ac21883daa5eb187497a54318c4607c2a17c43f087a089a42cc58f07122162a16c62f00de4a92344c67d0d121772a15c3d3079e14a2a14c5ff0bfa1412a13c1a7034a09d2a12c9a7007a3cbaa11c4cf07ca1162a08c4cf0d1a164c26e83e1282214148179124a8431374283541f8576501aa0ec23b04f5506e1e683d1091150662bd93caa82f1a1c33d85dc8e331c6438f85dca82b01e407450658462030483254138b9a17043945065873a1acc83247c78f8e2192a08c63d0802113aa07c60324a20fc4a06c0b7032509462b8856d0a550936128834b0499478636e91e0a81717342e785d10e5216ec01053f383ba09e28abd15703b14c661c787828eeb160c98c8774a7ab165c9ea4f2f8b2e4fca785c37327b135766ae8f2f04063c2aa04c89d0ffa0a8aa03c60503994fd62cb93f484fb077c111427984fa0d8c13c54058232484283cc38720f14fee11593fb0445500e0ee82f8a8031d7c7bb53ff8232141a925d24b04ed4ff609a8182a7f717ec0e653f98cda12ac9c553f78b1641aa9fac11727e70e3c0c753f181520a6a9f7c38f134e120488e53ed8d6609a2125c70f06f619ac3b7889d113e1ff43f6824aa7d740e43c653e98f3a16d2612c70f0e26309247ec58911f9418e35990630f214f9e35281cf074209da9f2c62d03dd4f8e2be87aaa7bf08c443640f98212139407c50a38742428a9e7c3830f2e4c229dcc383182d4de61c18797077d4d1e2c585b4a6530e0412952f980ce07b2810c637204145de3cd8098a2433d8c3bb8f6685470ddc0d6831d054541e608b818a8fef09a43fb84a2a0db0e848504cab8bfa4be434e48fd8f2e305a452c5830ee5202639b828310121e3238ac1df03ca0d0a2a3c2e500d6434a14dc37705060c0c0d6829b279e09420e3c601038d03fe47e8ae101fe2bec45282ff0a8e45dc4fa4547914a0bfc07f8afb11fa2b8483c88a50e2a2a542a38afd06f623f4570857d05fe16746558abf06fa4ee485088a906c241343b8870726f132ae17f87ab060e0c7444b8ad114fa41241cf825306b60d74890878d0f124d1c35292fe914b03fc57d8715152a151c57e88fd15c232ac4fa932915f222942ce906d112e41249958ad127bb0e7c3da51218e5e1cd417b813715ed41b607f8afb11fa2b8438a8a950a8e2bf4655932915f215f41bd87ab22424cdc5788af50b1a41b2452c57d06f60cdc19d8331157e29f45688283035a1c3c3d588a505394ca64fa8a9506f61e6476a833706760cc455f8a7d15a20a0c0d6870f053a1fe43fe9049113a1dd457884d10b0e16dc2cc932aa2ef065c83cced515f132ae47e8ae101fe2bec2a885430a9a2be457b8af50f321eb62c2932481ff1c5454a854715fa0dec47e8ae10d8e19ac65582ff01fe2afc19b8329066a4ca44fa8ad114fa194457c87370c6e41e43d693670e1a150c57a8af70b0a46d499280cb0d3e3e5a83cc8ab113a4cac2ab877281ff0bfc335837b0e1e1dbc44e889f0ffa1fb41258a7d06760cbc4fa8ad120f203ec07f8af5070245da125c1ad04964f361aa829ca65323f45708cab066e065c4fa4cab91fa2b8499483b9074232aa994c8fd07022b8297fc1dd04ed44b6387912c99571c5454a8aab0462151c57e866b06f61aac9a38cab0aae1dcc828889701ae1fcc1344cab8d561e3c9a988ad01ae4bfa2a3c8fd15c2) (ReplayFast.packedGroup 6 0x1a3c38f931883632ca40d894de8faf0c9446b471f935a1e8a0d8c6b70e3e1c846fe868f1bb602d41f981b08ceb12b42dec0c101c906c66fe81b90d6e1a3c9ea86c703ee1dac12182951d863ab475d85ed03621f5c43c85bd0cea119c32a8ebf0dc63b12a7fc2b71e5d4d3e261839d0d564d3a6fec6b71bfa1a3ca6fc9ad0cf137f66fe86b7070a534e2cb8f2f056e1e1a9c6c7371d914be697c8f15271a35da97cd2f90406082478154d18c7a1bba99fc4ad267d4ce62d093389d6b54b475a8b48a98f01740308274a72b130ca6253778266214a6fec9ad1d7237f4959d50316920c9c5274dfdaa3a26b61c286b7135a0cd41dc8335070a0d841b19377013126b635b87651bfa26b41d09073054e3cba5fdc765297526b64d68a8697270e645fd49ad9bfa0ca419b92b329a24e540e781ef2986531c3118079135a2e4aa68cdfd0652537a5c9ca2f17262f029bacd811e8a07ec78f52f99aaa07f46b052b3a566308c35b52b39bfa0ed4765523f87e64b9402082569bfb42946fe41c1870a0704a9951778b9e175435d4eb586220c9c52249ad94de1aac4d64dfd8d6e2ad49a68b230d5637f45438ab505920744aa381ef272a530c3118d7b1eca082c7cc4dfda6262b6a6fbc7951be71a3c9ea4c3b8c3e48fc3a246b7a9fe1adc61d83a115d530eea8d86b7073e30ec19a8df325f2534a6f9cc3b066a1adc1cf94de987745dc35b839f1d6a40dc1b18361070a090c95981f703724dd412c82bd0d2217f494480990dca1ba41168061187643542e694d10e4637f46fc8df31bf637dc275841d25514ace35b839f1d6a530ca894eb58d6e0d8c1c291771d6a06e412c912b844a1b9404c4eb58d6e0e7c56d8eb5150d30ee02e912a8d6f53fc57595612ac60694aa18235070a555c35b85cf0c5254549b292b304ad1adeab09543046a54d419483352ac60694a7291eb29da005435b84d929ba30ec75f5515821e5454ab3c569292d559639a8bf4aac75584aa190bb070a0efc3cd82350db6321ca5d5561a14a550aaacc28705e5550eaa195592a36073c19b83350652531c543807913fd556676595590f3d557e2618470aabb0544693555b8dc21142aacd54306520cd4a6fcab5150e537c56d5557870a047c05a818aaaab023caa880370315554e7598df504ca3b12aa8c035011d370e68b8dc301b6384aaa7cc53195a082c65a5513839e07bc97c8623150e5344a89554d9a2e34440688d74aa971c8c15f55139a2e544c1058e14aa93017c09e554786223cd2aa1d4ff2a85551601a8090aa870e141dc8aeaaa83187c3a24eb59d6a2ad2a9fc4c72a7b18d436a553ba36e017c047523f8b8a193275ac1d11d69418602e923e84d71acc2d0826b20c21e42a9cc05f028554de1898a4ea51b018494654f780c247aa35bc1c30d6e1ae4a7b94909d6b0c4475a54f78ece53daa7fc3a729fd527ea4f88a2aa6b0e143f780bb0566095a0e1c68b038554ce05a825684d71acc13554ffaa3a53fc538854d266a3132a7fc375072e0ebc407904d29fd52de2c894b6a9ff4cd4a7f5531a7ca40dc0f6806b0a5909ae060826aaa5f0e4c18583acaa5b54b4190830b168d54b65228309141d54ae1ba8770aa531e7c76b5527817e4fcaa8ec1171e5e5472a8bc55f0f1919e63d18eca8cef5344a8b45bd8cf216f433b426384c61e2aa8ed51d16491d36312874c9bb706e412d4c3b9bb630ec2568c44aa4b15fc4078833295d548e1c49376aa4341ec1e141bf837e0af288ec68d2239547e2b28528a67b168499e551d8ed6546e3cf8eca820f1e7c37a4103826a100c2964001820e0004081551986460ec2a7cc1a929f108e63b4823906d90b461688266a9eb017404947ef817653d23d8c7b10fdd545e0648df486ab13748d8426386aa098c16a5515851241caa58d3c9101652c2a06c11f2819544e70692f91e6954463c28005234d543e17b806b03e1543639182c0aa17043c08f8020aa130c941868a44aa0f1634a5e54b38c9252caa82c3e10919540e1918325141d52c62c186712961540600d80c4a9ff51d458b54fd87c61f7a945c36706ba4a2aa7dc28b0e0953e61448020a9ef0e14839909705161772a3ec06128f953d62ca8192a9e7043c01054f18fbe001401d90b908ad53be3d88812a9db09dca72827aa9d7063ca718190a517425c945836ca9d30e4c56d54e780d21152a72c06723d5538e01e80bca9c306440c7803d234d537e0e88eb2a9bb371c75f80d11be944ae89587852101536e06d8dc6a9b30a2c1b654d7879a0f3c22754d58b8a17043a454bb870a52eaa69cdf529a32ad40608b0ea99f01041f94ef78b2a3bdc2408190a99b1bfc2ee54cb89021362a64c5950322120475f54c79a86530c75954c589b23afa3efc4590fbe113aa61c06103d930ee05d8c3aa98313646ed8f94a97f0d5413354bd87c21222a5dc259054b0a941b654b98cd63b0aa5bc123032552d606084ad01cd52262c89488a9670774046822aa96302b4a57c4ad279552b626f8504a95708e496754a987264212a53c6490ddd52961c580bb04b9528e1c580bb212552861ba93c910da228c1a8949f8f660eba99ac3872669413e33484c3209e229633488a4a93b0c841d8549b83560932a4cc117070e064aa4bc387031d070e1c281c2a92b12b4a0a41c38386524e11a8258a82b02b4a0a54918d6e)) (q (ReplayFast.packedGroup 6 0x4c245fc8b9d27aa3cbc4d3866501f64fc2431d613270d0b4659282d110c62c8a168c2d116462bac1cb8a9f0cd6580a8c4c595022a587282bc12f2311218e59494c086972f5443142d1964a026476582d126e62c8cb1495bb16522ad458286ab0986160c334934f23221b4c067834b20ad58a61948ab50d562ca4582919106f22b22b13c33101310b465918ecb153e2c9404c82d1150e589c56d8a9f164a19ac1cd9602ac4f0ca41258ac885a302641bd8381065e2b6c168932f15690b46355866b04620b443f3887f27b203743695625826a01740c1536d86060e749b647ef87161fbab11c2031e8904862c8838b016a0482a8ed31f038e46ac8a681c52a392f7e3868bdeac4306b4756560b8cd6582ab0fc2651e8908ce1b8829e815708cc055824eac3b02dc0c6561b86e20dcc5bf56198c2a18643c55223833a488c0ea5617934e5094a4591a72839585602091a6ac270de4131d04904c6157c9955611a4361be475a51418c564502b07c33b269958362c187aaac171c3c3b756098d225292b03c6b3094547162e691c4971b1aac5828b9309862e32b02c0fb053d580eaba8b0eac030c1414f55ff800e005c09255fd9e5e509409255fba16647eaa39c38d28e557e61078256a84f00640099426abef0e341b655f5837a096aaf9c6030e5157c612b86572bdf180434c55ed8032004c06155eb802e004406355e980e605f2af3c30505ad430e8618e170a11579626f8748989b1c4c62655e38dfa1c92af0c70309ca0a4aaefc38d0d2e1c6484555bfabbe56fc5e655df86320c1c5f455dd85060a72aedc1dd2bb30e8c85d5091872e4242aebc4430121411e186904685231d9c148836cabab0dc4adb55d38d8238629d9c39f27651e462cf879084c70a0c13155d186f22292ae7c1a3034a0892251c45b095a128a5dcc6a917715736334934eab970dfc1df42638e6e098aadbc3972b6d572640690492711571e25b849eab8b0c64575471187424eca385c1e704fd0eee1cf832f077516fe38587110b7d570e389829eab8318842ee55bf861a2f1aadec6f928261d12addc39d07362e9a84ec1dd213956e605f8274ab6f0c641d65189851a4622863c5fd218d56d611a909304b200fc2fd81caab6708247b055ada1524e22ab2c5f70c9a17343925505899e5412a72c62329c94ace1c983aca28b0a0c45488ab0ff6200c14f815105ad3ad62e087249843011c95149918bee1c923ebc0090022023a38cc25d04b200fc9604677888614a20d8c1b10cee30843b283891d6a0a1c1d185971e5e0db411d948b0e320bfc19482b72a0656ca38cc1b118420e242cb86771d6a0e8c143876506da08eca458f2f021e454c84b9425256646240ee931305ea1f5c38c95030f451c661d1828703ba0bd48c4941f0f461ddc8a287190dd6506a3ebcf2f021e50949fa859707124c64a0f956513221f5c76b55658786008430f805f04514ace6108eb527ea4c4c959550987a60f3428254c98e6e559275acc21134e5324ad68c212a123ad4ad9c7a32b6353fc76b4eb5ab5a5324a848c211d6a19dc0d894251e5e165c1c48eb929fe0adc3c395030db61ba48d382791d7e37d410a959181aa350a75ad5ad29920d1475a54c98cee3084ad783a107121d940d895910b2e3cbc15b82a70f0e0db411d948b1646532425b8b0eab5f0e8461155ada7ea3082ad5c14702f956a61cb905ca883195ca2055a786e6093a823c3930e6e16848234853a2d601a402e84528e330a1c01087190c4a214aad2c6cb1ec9568e1cd9574ab4309ec13b959f80ce45aaacec00f000a02f2acdc3890e42163c3c355978c6e4cc2a9bc737215d54762c684910ae2143260dc4c718355426a849596a5ef0e1c97b52b3a5663ae2610cc212a354bde08b92f720f13086989951d2a35295652a85530a9a308252aca6d0a922952a8ed51d066e4cd44ff854d162d3ad675a8eb8aa135424a9b559988de202c9e455298b9a1932a8ed51d2b222b6c57589ff061654a2acbd50917d15656869818eab270df48b2551daa3a56461c391650ced0386074849b01c1563e2008456a7d716849f5558d872e16841d690392655412e13b82790476412aac5c1291639562605f8278ab0f1374ac2c3e12185560e60294b1180156060358278aaff069c0d2827690a70794429806504f145be1bd866b10c645bc3b75427818a509aabec2bd2a5a0722abdc05d22d555e60f082788f231cf43c851538ed2454aabbc1f5111155d635484b7269555ce26e95718b1a0f84282556f91ae09e2a6cc76729b155b613d82752ad718a48f550f18b1a43c2ab4c005018d5536003808ea9ff53fc98c481d903a132a6e1d54d1b86033406a8dd2a81b16541c3940caac71be484a8722837f0e1c08f81beaac30dcc1d755478afe4d3aa79d335070e165491988550d4653caaa1c5c30e4553cea799496a5ef54b497b82bcaa6b4f248b79512aa5b0af430282c08fef0e7406086b30b4212b422d87f6aa2b03ec79750638b42418aa89c0ad0ce20932a81c5930d1a1e1a168c39d0fe60b42a6fc397075d4fb6032813c84c70e64824880104c62012968c231049137f602e808e9ad30e7406093ec9ac7119c96842698d5609a26a9c58d091126b6315874491af18b43a24879840e3cf238fcd631aa6081c6b446b78ae615a428341b18d6e0e142cb81b10f0e) (q (ReplayFast.packedGroup 6 0x33cc3ab8cc6ad47218412e56a18436087c65a969f8ec232b2b4ec5c10e855a6e3b4876703460f3430385dc8bd317a4278846707ad5a663b096978eaa333ab4ac5e50bc6336a6b1d2dd099a4b9240ecd6308ce2072b36c3832cd959be2c2966ead27180ca1442ab85564bf28a8c61122a15a4635591128ee70dec3358772a5670c34959568f868e0bdab46c0290bd60f72ac5d58b150d084610895508a4314849a1568b82e205a4693568989ea2cf2b43cf89082a3deab42c1f91e895a0e16486c323a55a0602e8090a2bb186c8ae567f8c261e9a7f5c2991fd559f60ab8d2e836f00cc0db567b80c20bcab3cc5850a0959de2b885670a0959d69b884dd0ac61412b39c5a326e159c61028f16a223167488847d98b1a14121efc0330be21f641ef4b318cda2cc2b37c5050ad616d23c0c3830f0159b63cb8782acd7162c0c954298b0a414a914d4290d321da4914566987061e5488e566786020eaab32c621080d595618c88148d031a04967557f8d261c743c3556780ce50c2a6ed655086210947b6474b8e9653729ffc59127fd52ce19994b2a4b3014492c50578666415a99ec39d2679511e2fb9446a5cf01b4973550b804e3c4aa05c5c128154d96abf9364a79b0ddc9e653b586ee4ed2404c39b1011222e1e2888a8ee715f43b942a58566559c15254f9870e542ca7c82c4acc70afc92882bca5730d6417b410b82164ae2b30cd7503f63ceab1fc5f92c7d597e30183f2acbb0e941b6565b8c5e1772299cb210a662c6ab2cd59d032159462cb8f2f05765942791c4871e45595e86b8526847f08fc33156559ee210647bf56539aee35c420b8d72aca30e243c35111a22216aab27c59d277d59361b08359057d11ce2ce839708e5592e00b8009017958f60d1963c918b066446256498b2e1e1ab23c203193559161cb9112a96f0e1ca5b411389c2044a38dcd431d82080c759428b85161c6ab21c3d30bb2173c3a28526ac83542c0c7563f80820fc2b1ec1a704b1537e1ba94deac77180435052b989ca4ae2b1cc597134e026ca4556379aea07fc79d56358bee17ec15f5135a26a0fb2b19c5f907e1534e1c494d2ac630dd41b98aa2ac5f40e49df562d872e527ab15c39f074240dab14c53b2c3b151458a56138af615e44da54db832e27a289ac387023e01040c54bf9a9b62fe489a80dd1a21581e2c98488a8871714a215605870e53e416082bf0346542aac8c5950911533e0d194ce82270a2408954358b92175c35052b985124ae28a7c5c128691c6e38d914ea99f06941114f498bfe0faa791c5ff299d2b3e5678323061a29e2784c0630072024a782d037044d0abe6fa95911d7d0a9615782a49ab7281c1868a088e3f356c7848f0503fa082438f4f099ab6082c100871e9e0b355c1018f049ab7356c78481f9040a1c7a784cf4903f636226adcf231e1207fc6ad56038c061c8aa6dcebf29b6350a79ed6031e6a3cf41058d60ac07580c6bb82011add580e10181ff1ec1302629d8545181158062be857b161157b62e685c10e45552e0d181a92a9557162a891a0ab77151458d549f86ea527ca95554b8bb61724aa55085a8ea0dd48425597a09a4f22ac5c19914f52b3e53d8311159d23a648288e92792249aab4d3df152530de2be857b0af230daaa6c545160154b62d3917eaa1b0b0437c952d2a19396e6b781671cb51dd6338837b0ee923160cb88c4902b0e5c40a9388aa8f17642e387288fd34f643f493a4838f4a740e391ab091954ce2c791250f0553369d290a9114953063839604a97f04cc0f282f8a91f1c9c5ef8fb0a7e346ac0e2818aa70f0db416c8274a6df04640c94c4d87661ca2622cc4515b52f96302872497bf2f7c6268be497bf1c3c5ef531f8b22523a8e3c591032138b6716875f1c8d462e19783350525030eaf680c30bb9458e032813ea03b14547084c45ab1627fa0ddc1bb2a650bb605a8115031503ce17680f297f344d46ba4be380ba55340624bc19b8e350c0668df4973b001cab44b8d800e00140624b738fae54e25b4c039011d2d1e83d94cd0aed030e8b1801b01851fae149836c8eff0894111808d0c950ef698f81c70efd03ce07982d18e020a4a135c2d104d651cca608b22869f1684060960684d70b444d380a9077a3cbc07d93d50cca4c6438393f50fd609ac54f8ac92b8a0d3a3c8c39b0e7a1e448c5936e8fd709ac57543bd9d9645fc135c2d1070609ac3f59309077a51cc9b9932326324f54a3894251e5e269c9fa85fd0cca026496081790152504c0f7864d25f22cd45ad954716d111ee0e88311297e4dba1dececb05a20e0c3f5930904d6165c98c93d528e2509479789a727ea1c1c2fe9407055a2dcc1d090a322a60ef434e94130e520bfc0bc8a9f090e120423d921b0c9a116485f80ff0b32131c7898b47178e565c59f4b47835a407439b8b4696e70b4498c83830fd64c2479793d5284a4fd4a0385fd28e209ac04c833b02f2504c39481ef0c9a471c97c8fad0d562cd242bd04910ad1fae13582d107061faca39937327aa19941df8ab5073e2e3456d47eb85a20e0c99789a701523cbc07d93d50cca4c64383809929fe0e0c55a8a9f15921fac9d88ada8fd70a0c1bb93d90fd627fc3fe960084d70b441c18ecb23464c245fc839b01320cec19b8b730e6e2e749b98bc103a209ac6224b9d97c62dcc76583832346) (ReplayFast.packedGroup 6 0x41485587bd0ed21d9c3b287cb19de180434c86c716b233b4307918f09d613dc442c72319e11f2e62b81db01f61adc08283f50f7a084c3e58633089e13cc5a747cb83b603ec35b810521562214109846916ae13dc68087cb250233ea63accf724ba3e920edc2130ad215cc63a92eb0a0a076a62cc60f0d9e44a25a9c765169e1c345a941db83b631460828cb298972d7c3868b5697a300b46284b598dca33d20edc1db08ce11a44424b558dca31b2442c21318d2515c65b41db820a42ac10981db16ad1f2e682849716a9076e1098105215624c43de8b4b07ea1da43b3856f0ae6068c22785fb0bba187c293853716b1041662b926f19ce15cc2b4850524de041462c83f50f7a084c92c81db0f962d3c22a80392b821d6c3078c7b102e206489e865b2536320a3e5c4f109e6318cae08c7a83b733a4937410598b21f2c66a83f5020a11543de85690eca15cc62b850519f630943af84f10ea22f446648cfd0566076a3e5c10507ea1d9c2b785730eb61d5462b8c631a16080c4428ca4820b315c62c85690ae6141466d8cd519f604143af8cc8820b13c42f783f50f7a15bc3b285732b8231e4956881f0f965a342948c810a2a04143878c4aad1b00e4109929a99b715cc2b4850500721ef4109860f2d2a1d6c66d968d0cb6320c94d8ce8ad1b1ef44138bf1255a31ecae08ccd8ec23332ae0c2132b81596e41e834ea4df316465a516181fe321a0edccd518f249bc40c86c3227a596c305862d0c4a328c67c805b22ba458428881db0e8d596e3b387430e8a1444173915d1945076e16486b303b5570601c82b302f251563eb812498af181462b52d58eca1e6a661c04325a931964ed86a913913166661875118b2330c39785fb18ae1d648f9882717e21ef466d8ccd18ca4b5c2798c7a98cb00a4b4683d918ca11948f1543d8ea232eaa15cc7525d632ea661c5fb18ae084c3b487670ade068c65f861f0e8a1d0c2ee864d28561bac1748cbb0ebe3daa632cd010ea23e9262ccc59089a31943758cc098cb084c3284c598bf6084cae08c5918c6193430f875118c931662fd8c5784261d9c3b292eb0d6e1c8a3dec4110f7a315c66190ed18b1478e3b487650dce1a62891c6eb0f3942ae10985750ad2122ca2b848898b7108c20d8c5a99872ca462b87bd04264a7462c4c578f7a32c42108c5698bb0b2c1008a7898af315c1b2805d00c20dac13a8c5d196a187465c8c6f28aa326a62ecc57002a1da43b381a30bba17ec65a4c578072104410980928f7b10443de912318ad1ef621c87bc8eaf1d5c3a78cc30fc2336a62bd1e318ae104415d8c5d0866316c109929d0c0e0dac1af90ab2d45478e3de84310822314c891c2131e111ef665a82bb834617eca19421384260aec65842138f7a083c10981a317ca181465a8ce9995a1d7465d4ccf8ed21b1c36486bb197132863ad8ccc989f00a48984be58ed21d9c1e7965a8ea7330c66a875d19b50aee3a996a11942315c89187bd04263174307820f18aa07dc3b3876519d21d746318c6717ca1c8c15d8ccf09d6313c363918e99d31ef410996a10ea631741078c550c0a33a2650c7bd04265a843a98c5d041e3154b4d862d1941448e3de82132d421d4c2108c5c8ea7108c3de8213041e448c66487530c0a472e3af8cfa8ea71ef4109820f2246332402883f50ece15bc2b991cb19aa478c67d8753110a33f28f1c0290f7a084c1078cc903ee1da43b3876517ca1c8c0dc82bb09d631e40b2807f0f722fc4b4683d919ee119435051cb8f7a084c1078cc92d3618b43ac8cfca2471d843de91232d3618b41079696a24707dc92c8cae9a1f1d9c9154ca7879e1da42ba856f0ad2068c3aa8ca7228218143ad8ca4935b1d9c4d64ce78eb6336a654c75b19cd20b63ad8cba8fc31d9c3b2882c8f7b1f843de8c9f8ece1d943ad882d1975321606f8c8697db1edc89e91cf22b920b615a8be48fc31ef410e8cb48f7b1ef4b50822a8f7b5aa42b7836506d215cc0d185fb28661ef431f861f0c820bd43f08527199e20b45f687351a1d20b639b8d0e8fc3068c2fd9433084632c23dec1a30bf650ccb548cad0f7a5a843b487672d36177465887e1083220b465f836906ca0bd40fb9167190a192439b897e990b333c654482d8fc210640fb876706be0d943b287430e8a144409b82c9105a05c44638649190a32a2416d12322b91f860fb8767193e186c3f08cdd0e861d1428882c918b2474c8e5943c8fc3327c30d81f723c61f8441680510e6a337c1ff8ccf083e1bac66956a9ad42314aae0c6eb18cd50ce3b48767079e5702970c7670eca1c8a674c75d18c532863ab8c6498ff1884115402380461784a194c5188d60f6a5d2c76922bd269621892e08f7b0da41b282f32d4208acaa087bd0c7e26946678d0e934b1d6465649858e6a2e923dec1a306d20d9417996a1045617ecaa087690ece5a6c2ee822b0ade15cc1e7853106d20d9417987bd134a31444c28c6519d2106466e4985930a0b341698c7e98a331446508419193d1ef61e7836906ca0bcc0fb84110c921ef46678ca90ade15cc1e785311a1e0b344c2c7351309333e1af83650eca32161dc879c8f7b327463f8cc50f7a333a4d2c56f0ae60f3c298836906ca0bcc4bf89a50e7a333c65382cb1909316662c8c570846334262cc415085e3162aa0c7672a815a9e2948746ad4b))))) (q (q (q (ReplayFast.packedGroup 6 0x50b4082c10503b600b4b4d821318420aec66382b519e21d6c3a8820285771d643b0820399e6187c67641db842600b4303929d06d60d7c0ed802d0576084c61082b525d65a6c3de8449088e10ec101802d088e1d8465a420398ee332462a8cc52d3218b464e8493040613da17dc0cb0b690aee109802d0576181c66185690ae614246b192dd088e4b942678cb50eca1d6c3cd8d0c857700b415d844705f6328466442fb805a0aec22391cb0eba333215dc213005a0d7c303929d06d6076ea2f96a2820b0414b4f81da820b0aec17d802d0c0e084c2b485730782041235bc43f249d199e67285131a0d0b066588513197d0aee016860703b61d9c3b287231059076e17d802d03b6112c65a41db85f6076c15d802d2d36084c610929d21da4b7433382c1023a025a160c35f0ade0da42b982c1196a187c32885270d2231d43ac8cca8ccf00b496e90ed05f6084c30385730782330c44a42fb85f6314a27bc7b72d062fb217dc213057632dca2b80db18d10aee6428c53042600b494e866506d60d7c12e957b18de035c64341db842600b421f8f08820b330c284405580ca45aa016c849057632d40d18849020a2f943028213242e076c15d802d00e6015425290ab0f7a0bec2338cbb09ee553c173914889ef11645a542fb834621240828be50c0a0aec3a98849020a084c90b82e709ed0416657805503b61ef40168849057632d43678c4f17e221c4442402d805a041415d8cb0820b212417d8cb5079e015425290ab0ece068c62b875b0eaa340468586b7020a18ac33f42fb879e015425290ab0ed21d9c2b4857303460bec3338cd519f2119c31385dd0c0a33ec28284f1094a15bc2b48c8d0b6616a46194667879e1da43b381a31972189c2ee860510590bee6298055094a42ac33386050d961a9433284a50ad215cc65786ef1976119c17d46678072015436586a50cca1294855821306ca068c5f281c9195e1bbc85d846717661acc61642fb8a0a13c461a405590920aec65a8055005a0bec3338cd119b22e943718cde8ccf0bec02a873b0ccd1d5e02f94588ccf00b43ab86670ec23312333c7690ccd1d5e3b487570ccf199c63086270d761b8c63347578fc200b4654473b90920bec0ed85e10e761f843ab875b1a091d5e3b486270d8a1aec13086c70eae591c3de8ca7009e454239dc3cf05f61da43b381a30e76182c2ee860519d11cee31980732a9e076c2f087bd0e762fc4438863b199e18ac886473b879e1da43b381a31972189c8eb85dd0c0a32ea17dc05503b6178431987bd0d9218343e58849193e32bc6298cad2a9e00a4497863b17e221d417d875b102e50dc65d821303461814975873a925f183436485e10f7a068c438863b28a2082c64e8be50c0a3282442d451193521260168cb08f9700b465886678426199a3abc2130ade15cc317921700de48c4173852b21711cee5f28c7283b700b465882bb03b632d2333c4431e11076e1e787690aea15bc2b481a3196e18048a08755197d01560168ce1057633b402a802d19c20aec67683cf0ed215d42b78569034618148a087e12d4904163b487652c7501563ad8cf0805b31443b4802d00aa187435d86df198101560168caf00aa119c23481050426076ca2b86db18d9076e657805508ce32da082c10521561adc67b81db0401015665a81052156015435b802d07ea1ef4109836b06be08040ed80a904ba199c01c90b30391199e65b84530d9e3052100c76906d60d9435d86c10c5209d202accb5005a0804657810521561ef410987650bca076c637849900aa30bc4138bf128c20f5c018870d2855076e109827318d2326c01f81db020a0fd4109820318a601743334201805a32bc0ed873b01a21ef41098767196e32d463785eb17a209cc40c8c9b227a080c100915d18a632b428883c12482452a39dc02d0db63302016ccb9020a42ac6578497005a1cec65b86b78ed21d94af7402d820a42ac65786b70d8e1d5c3798caf0426515c016846918d100b66578497042604148558601196a17941fa87bd1822114c016803907b6072c5f887ca805b084ca2b802d18d11f2e24b86130f7a084c1b28765104e21241fe84cb0092169c5b490a10f3d1d5e08290ab195e1bbc35bc5fb092e1da43b286b70d3232dc39dc4670d9630b235bc5fb0f7a1da43b381a30d8e1adc2338469196e084ca2b8b548d6f30b460889b10c7a1772333c44f0125076e0ed8cae80ab015424c917a89ef1d5c66e41db820a42ac1e387bd04261da43b387650346076c01887cb0bd61cec2fd84f708ce2d2c5af8931125e0f6c2ee88190c16187430f863d16ba1b2c3338d070e621e9a27bc73b0bf61f2c0ed80fb020a42ac3de8213034613dc35b92e089ef03ec3b487670ad21d942b9850d19e22d4c27b8c4b16da24dc33485dd0c7a2daa39dc7cb03b600c407d810521561ef410985690eca15cc39d86050a1a22143078a5719e213dc5b68b570cd2463a52bd13114ae3162442cced19f6119c27b8b568e771f2c2f581db0062041485583c70f7a084c3b487670eca068c4428b4f19da119c5af8931125e0f6c5ae86670bba2064365860b0d8633e43d391590c4a328c67e873b23a52d3e44287cb020a42ac1098c5108ce1b3c5ae48858f9617ac0ed8031020a1ef43b387650d8e32d4307863b231e21c427584f717e244c444247cb83b6) (ReplayFast.packedGroup 6 0xa1c194839f05e521d61e78eed16b2105c77d48398e1e25c239cc4b513991a9e2ca80bb0921128e26085aa836f1b1c26c402d8b1600b44bf84d30b721e4c44287990c9216cc2d18927122a23ec471837506462052016c02d0eca06dc46384cd17661624006801b0946269c05e838d26321a9c39c88b720d64334aa34739832a23ea353c02d263216242da85a3036e1d942e3801f002a17641df8c35073e53fc0a3872928e21ce2251c02d174a06da1fec5cf0b8e19320dbc5d50b9e00b435d85890eca22142e383cf07a20f341e985b90f2e192c326845103ee088410c808d0aee168c52b81b723260ff20dbc90b16ae0f3c0db84b70d523fe480b91671ea50ff64ed8995290a236a0dbc4b70d523f32016c9210baa173c35d88850c662d5c43a84a5120a00b44d789cf138a11342d086a907fa128c0db8b5d13ad128e6308bb287fb3bfc6de81b781a61b542518839110d00b62ea85c7120a1a6443a85cf0d7622143198b57005a267c4d8844d0cd206dc5d98fa6836f19a41e783cd020a317c67f8ce319ae326402886a707fa17cc827882706f20dec3ea81b6805b006c5ab88850baa173c35d8875120a171c34c802d0b16005407f80c5089a1aa44da85ad1342263c83d49b59b7a034c721498f820a0dac3548cff04b226e2482c8750b9e22142e384cd0c9521d643a8905139e1aa42ea85cf0d76171c34c89c5095626d480a49058baa173c35d85c717a221d434c890b079e1aa44c786691209263e80a9009093238fa43ac5d50b8e21d4594869a92db023432648c796aa221244cc5a30a4d22165ab8901118e22142ea85c7079e0f3422a844f099a226434c892112da262c4cc8669131e17542e786bb0d5240a467f8bb292db1334252896d139e274c9c5496d872e0dd40168195186626c446788a527ee0234451896d12661ecc9d44c3386ea1aa48c889049133231c490890b0d5222625d2c76517663b2a44cc3cd079e113c2c48765094a22141e883d30aee2ecc2cc88fb072e1e3c9ea88ad0cca22624ebcbb31dfd25fe5ab8900918f25fc3c988c7079e0f34269844e918f2d5c463497f8b72134c5ab80ff17492216442897f0131274e4f389b5138926e64dc89bf0ce225524dcc6690cd6252a4dac669124d25fe3cb888512fe26841dc8365176526861af8bb292ff2d5c1e783cd089e231a442cb57079e0f34442844f0b721e5c463c9af01fe00b2442c3cf003e005400683cd110a115426984cd118e023c19787390f96168cb21473992fe1d1c48a88f50e723a2409488b6918f0cec19b817702f230ccaa3820312fe238caa388c70a6e17542e3869912e626e43898fa292ff0f3c1e9892d8b4614a2463c5d50b8e1a644da89d313ae18dc3348f96910b2d5c2e785c7002a0034442833b066e0cc449681cb23d603fc89d488596ae173c2ec88c7189e31444968079110a4c4c4bf87450e6e35fa442cc5116ae231c2e385d9068615341cf89a126f21c944424c518b9e171c00a85d9066a0cbc987858b0702063c4ef872511fa4de497883a121aa089a627c015001a0242625cf811e22091c6e84c35976602625f6c3a1228d2d5e625841b17da2d5c1e68f6e96af312c2108bed079a3dc42088b571869312e1e68bed079e3db25f6cc35082a10b42138411079e3df47bf8cb10dd62fb261ac3cf079a5a1a619c3cd07a649da617c589278d2d5e2e785c716ad11ae123846a982b18549614bed9766136a235c46b1295277e00f800d079a0f4c4ef812497cb10542108d9493bf1644282497b93ae1c4c4bd49b99372276c33489de89271dac3cd402d8b1600b42498be50baa173c2d986bb0b46295c60a8bed1d9130561e78ebc97db2fb428989c897db126424b8bd11bfd2f962ea85cf079e3b8c2d986bb0b463bc452b8ef50a2631925e8c0152a01124e01685b9005a321c24948758b0e506a249c3cf079a124c5d2844f0dbe3b12249c3cf1d7a0f441e683d3092621d424b858b0aee168c52b89c90e6a3b7a249c4931d7e0f441e68497133e2f4433284672b2226c25e8c3cf07a20f341e9858b0aee168c2278a5713921b9439a8fa4805b00b45d2c49312012d762ea85cf16b900b62ea85cf099a134c01689bf13622e945aec6bb0d523242016c76b099a17542e384d30d322d741e686710cd225544e6838b174a0dac0168258974b134c2ea85cf0d760f3c00a801b17663bb477f849d018a38025aecefd191e2eca249cb5d09260f3c645841708262d646464493974a2d745d983cf084e2d642494bb387a20f4c2d685af0aed2e965ae83cf082a3bb25aec875079e0f3420d8ed896b33b2c20885cf0b8e192c3758ebe96af1bac3254b558b9e171c3254b53884e10546cf4b4fa0924cf25a5c58d2a1121d65a58875079a16b42d78c8920f52d2e1e68eda94af173c2ec8742926f0df41df4931926226c425f89cc926312a425989be925f12d4485489589822412442c3cd07a659e243ac3cd1dc1058626794d68003058400042df85be490a424c5c10b961a72416c64f2ab6223a3f0d0dd074650c23e5c1772a711ef61c0932e8ebb5374b2947538bfa1ddc241473b8c7218d454446578cae39ac28b8eea8caf14542898e7089ef141c9cb85088927124c77784211dc5124e219841b1dc90f0604c83b907061e6a15dc65723061a62109c03307b9080e2c4966c83b7)) (q (ReplayFast.packedGroup 6 0x16442e385d9266a007c4d087252a11007e00a8895001a007c04783d107fa50ec43c401f87022254016891b003e315c99780c2803f16441e8816120f61694267801e8b4b16440b0907b0b4a2254006801501220f3c1e6875d120116961e886eb003f2254016801f073e0cbc1e0401f8b9e17643a283cf003e005409e852d0b49226e9d688f490f300b426d478191361e040fc8878912b00b448d872ba8e217562a289108187173c2ea85d90b8e030c28683cf1dfe3bb44748e00882f05dc29643d187a225fc4b3897f07a220e4016891b082e59a42e3800d079a0f4c2ca93ff20d60734994892f1e261cac4954839879e0f34324808d08a51cae2e785d90e8a171c3958839203511ae0168c5712350f4620b83d1079a11ac376c595091511ae4bf846b12420f3c00a83cd089e114432495508d431a844b98ef1093b12746fd46a18a1a25cc24b84991bfd11ae23584170d8e00b448d850d0baa171c1e883cd2b221a6c4678c5516961ddc80c446b805a154448d4417805a246c44a8989082e3e342ea85c70d421a7220bc9310cca14348cb8931112a1434332846b0dda22ec016891b082e26fa376c7950dd911ae498846b12b124c633288950a1a24c4378879516ae26ba49ec32f27b924c644a8b549177251c4cd866d135522562ea85c7112a24c434e88bb1f1a250c49e8f8a928714347c7493d801a006c05e86c9137e25540568dd2917724c444a802d12360f341e7845126063c4c2ea85c70d3a003400d8943017a374c45d82471f1924e633693629177154445d49319262003400d80bd17f124c6006801b017a00b41c0891b112a0f3c00a846b0c924c0c0478f1304a653ac83c85632c8614ec49c4895805a225448d46a193421a82235c50d0baa171c37986ef0f2a1a820b0c5d50b8e1d940b086a1196e00b448d893d08d60586016891b127a24c45ab836506be15a41e683d1091205844cf84b5196505860b086e5077d24c62b487650baa171c34d941b126124f649e802d06be0d943b289b4927b2f441b583650a1a09ec4e784a516ae1d944e286e9196e25840b0894f127a258c8328964927b252c49e845b13bf0e7435980c12671258e338906512c525864a3899f20ca25824e2c3cf0a1a2d5c4e2899f18e233ac24e8d08938b14344e787650baa171c0b086a1138a31c46848d03093a253a4e7c765139e00b43cd8cc0935f266c4a38671135d273e1af83650dd60efa4e2c3cf196126c6016892f123511ae006801b017a04143b283cd129e12d47898cd308d631aa4a7c9cf136219c44a749318baa1d942e386a10ad224c44ac8cee93330dac633498b873e4de24bdc3311da925ce28683cf1dc637e424d8ee891d3127448548d3acc23c4a465d0a9279123163c9911d29d514362868875805a246a3c0cf3503fa3d82286c78110ea1434462857b189e232c4c548c58f021434352899911891436469850d02323cbc5d948d38f02266443a86a52c26316446947818f0245dcad7897a8f0345dc4bd83a112e626642ce878110ea005400d89c50dbe0314474838112a208d4851956c938b1ef44bd497393321e0462b8ebe918b231446948e9989e0f3c1e688e9089e25ca0f9c37f03e5232e8bb89a1133221d43528551119615ec462964492e716ac5ab80fe92a30cc48524939927225cc0d68950933321d444a4989898213144cd44b986c2428220bc3cf079a12e47c58f6f082e3df23c0c78118b21e0443a91770dc61b744c484a50d4a234eb2288fa8f031e041be88d2931f0df44c747818d4a21d4252899922ee1b8c3c086dd1312444c1c8901e933323ec352917710ea129437186dd0f0259144c4d3d5189d1e063c088c50702234e8bb86e30baa173c99786c48f0345dc36e86e10dc6234c4c487812772163caa349898b8e1764392809906622624a3888389313173c2ec874512d740943aa902c91a745dc36e86e10dc621d435285c70bb24f546278725033225ac4cc859d0f561c3c44b902520921d543c4450d879a0f4c08c850c917f22fc1bc83cd115241349ac877111a61c1c4ef850a92f717542e786c490eb24bc8bb83d1079a21d4ac886db1f2921d68bb892f0baa173c37184cf0d8a21d43de8c5890eb45dc37185cf0baa1b143de91770dc61b749ea86a512f615f4889839710ea26224dccd9d1372369a4bdc875135d20e641c897a9373105c6db49599372279c4ac866d138931ce0e6822698db2ca426c4c67820a09620f9cbed03e64292632c349114923a642e904d11d13186082836b06be09624b3c3cf079a259a62cc19911f525b677185151cd9259e22889438b9e171c1e783cd12da113a498c3d1079a129424489309257259c49581ad12851ce6264873898af065c45b4875879a21d47704c558aa215144694c518d1a4f52627c57d0af6271261ac59b121530ce9ea838f09923bda4d0c9a1134d2ece2e385d90e4a4cd43914ba58e6e3e925acc597071e4f5488e8b5896bb0e349ad4b598d1e522a353c3d1079a1a443534a5789564f2a4edc6ab1d89275e3ca89d38d1e4ee24e6c68f292526d63cd83be924f0e5c49349a1801a006cb3487951be602f24cac38f0325263e19492928a1b164428649718e1a231a493c3712b9256da482c7a304d5238e39b8fae91b70d841dc48c786ea4e823e2c3790f8a4d6241cc70d1071221e1ba952e910b) (q (ReplayFast.packedGroup 6 0x199a45cc337266a22e24a4c1a5034632d464b81fd193524d64bc895712a619a44a448b9926a153445c49c18016004c04749bb8ba21724326497992f2278c33689c092f319c433589ba92df25e4387896e96e33c6c7a081fb1af92d5e0d18f1e93c33c346b781fb1e6925d64ba870f13c1228e44f88a30fda1eccad3835107552d562eb85c916520e2c34c963c931b55d44c64b53801600649d5911d01792d2e26685b8939f1d944e748938016006444980bc927f24fc387895691bb22f438788dc940b281447288eb20ca241a502c3a3284d279e76189d5848e3ab24e7c38f212d25e64bc871313a927261ac82f292df1c344b749c5873e26fe1c090969117069475981a31d5a069489d81f70016004c0fd8d432536024c0479295246a399c20881791d7a3aec02b85151ca217cc44549b18506579a4d7c4ab26d126b639092ba9357188491749a38eb21d447eb49a1899212d4588499fa9ba2d4c5f28d90933304141b5899904ae1b6c4974681847a1a020f4c1e904f12676076818e93370dc4b2a47a9832a51e23c4c5f7183d125624a84970f5222a43c4498986ea4e7c1d7497f8d2e528a4bed4ef01d1211e01381fb009e44e40ec42cf859e0b2c7a142cd9d120b3473e40898112020c010441d883a132c423917a92e7026c01e800c92cf0d1c75c42138be613cc109496580d210224b1c3e5016e122a443c375266e41bc44349618b46491a4afcf2f16e12566375865092ab010479183f30c061e1a006c00d20a9253e006964092970034b024947801a53e24a1c00d2a6524ee00694f2926700349454931801a5222497c00d26c924ae006939a8cff003433f4929801a524208dc00d02352486006941692370034a084689801a1a2248ac00d219508de0068236922300348ac490b801a44921e1c00d0785177600685dc804300340104901878e59fa47dd0e10b96118a47ac79b04d523a60319224917f00ec1f642c185825a7c45f48dfa64214a2467c56f0ae626b4b5348c18e4e385c28348bf996a3304160836506be0ee42b785690eca1e748ba86eb0b6521ee2fa887a9177041464b8c69048e32da45bcb0906f62a5a44ac623043253da43dc6e50d350b06160887b18a6321c21c80fe90f74584210875519624c8465f4879aa8a0642160c2c1196921d6acb880e8d7f00d4206c06301210b060068cc10582188c10b945d0ca21bac2b485750ece1da40d285dd0bf2122436f90d9196632e46588875196e32bc24b846718210b06660876906d60d9416086210d7e10343758b810ca208846578c8718a610bc07f46bf8c42206c36f86be881b18842ba85690ae610348f4945d237614142448cb3196e32bc65d8467084e13c4609440d820a1da41b5835f0ade15a43b2887b044207dc0828c9b1966325c65c8c53196e185402784350caa17b406a8c6f00d2103443c9221197e225439b819d03b225f43ee873110d122563b3876506562644a1e4879820a325c013804f0ade15cc2958c7d2a82056c164915700fd20e60828c968ccf041464d8c9703f6314a160ccc10ed221e4660883919622254110856f06d632e41b282770ae6149c33382c11137226c35986a9177d226e5db86ab1885199e00685730ade149c3b487670dd618fc3228c5b0bba268c4ce895f0d66199a44ac6510dbe1bac2b9856f0a4e0b046598cb90836125c60c487b8bea1b943cd869b0d32095c24085b290f31b7c8b448398ade15ccaa09179107121d66578413196520e63b387398c3e1d0a395cc2526be2f5a353c359031d1a8625a90328bb3137428245c78326141c28480410c0611e41f7450d808e4a7495e92a287a706b412643cf879e39a46a2814d1ca50f3e8998d23029634ba1e6c3cd14120c6450243cd863e0c9459c402d9e4657cc3c3401b801221ea00ac117274d00364bf83cd0bb20f3c41c85c7005a246c61a800d002a27241e990392781005600d8015018a1a8428645c7879a17641e78839005a246c0068c350d42005400d80c50e724efc45887b30a1a0f4e00686a12a3224ca1e7c3cd005a246c0068c350d4217641e784a5099e21d42d5885b2092593c397872b001a00b448d86a72c9d0f362e3802d123615e42ec83cd07a64ffc4884875805a246c2ec83cd07a64ffcb0947398bb20f3c397872b8a5a04dc39b88f48b8f00b448d800d186a1a8439584a50b56216c82485c68e57259c2ec46a78e6a2452001c19b0be600cc00146a1805a246c0cc800c8a1b143435045d990ea154445b449d9de21274771400d801a23ea2eac58f0f49173e1b883170759171e1cb890b20ba248200fc6a92041003644a802d1236315c286801f00360054062802d1236003439c83cf165213646fd8ef111d23b8a2d2c32921f9128e2ce93a488d70e74b4843fd9c3e587c7d643d1874242ea006c02d12361cac00641f19e8609947d541618b3a128a006c9a1005a246c4d8859d08d600540068161003e0dfc1cf83b9065e023c98985c70396572c28685cf00361a9c62785ab10ba41341e880c5233207c446986eb22750f4649d87ab125105864d0802d123605842a888de82c32684016891b003e1a9c6278161032e23049d688bf266a31520b0c02d1236268400f86a7189e16744d885ab10b64124016889b1235007e016891b003e1752061cf632ce235e200fc01f0b220e0400d94ea803f) (ReplayFast.packedGroup 6 0x7c435e879d11c2006445981a3034a089cae785c90bae253435e869b03e2174400989e31f4e24d444380ff059e43840bc87f12d0e11fc70348b38ba2172432585c90bae253435e869b11c207c400c8fa7126a221e2eb85d113c6133435d8f95123a1b2c7d640198d7a23840f888b9122e4cd400c832b12a623dc459888711e522e62e485db0e4a248c45c8ec692971c3c4b448dd8b1646ca0f8c5c902961af42ed894d190a0cd4392832f067625744a58fb111ba25bc0f88c88929717242ed872502961e641da894b19762374644c19712e932160a5837f2c7a06940d1912a92bb052c1bf963d190e3b2c4ae89be9907045cabe4c819aba32047aa81fb1b65320610481fd1ad52d3e5a7880c92970e2c84b40198b92002c00985db00321c8c4a54c7d872a1c3ca4f4c7b8afa1a8263cc4c90ee527062e485db1126045c39189c092e30c8c4b849538ba2176c3a289531d9131de39a8ec898eb51d444b90492789224e1c38117112641e248bc387122d31c618c88c6932b0e1c4ca4c6f834a068c4f041bd837a524a635d2172cad31a62c9878698cf1d447644c5b8c4201b485c4c598ba61a7260cc06f1831315e0bc808e98ab181c6614c4f8ce25662626c4cd1aa5310e1c79648986b0cc43a342b5856a4b02612c7b900fd14be014842f0a5d308e0048005028525e62c6897892c716544b14be588462f922f4c4270bd108460308210983304149534bc98b0a4f1a3abc0370ead16961cf85a48bb316142ec4bbf8bea478a5b3c5932afd2d5e2fb848292670d8c49946858d0a52aa5aac307228928163b2952088f70e8c9c34399873211ea4a7c387129d276e1bb960a93a70e7483149cfad364a924e6d335226924ce1b5893293970e7c6114705851e1c124e2c38f1dee4f524c9c4b509922d9a4c6c4e10a0d260611a960892bb1b941da95ce929b1af45aa49418eca57da48bc3391329241e0d28b571e8a07f47cf48e58d5640aa462c7a327a91af646286bd11ed231635e88c513c62392119c301050608ca472c8c5122e2394483838f0b2e00644a094eb0d1e58f24a0cb29140a25344ae894120ca26024a6c30d17924eb2472c907139e0e440d188eb0746239447989d52ac1241e4e7890706e623144a684b5131a23924a6c8c513962534264898d96525312483c391120e0eba475c38d13991af600c86bd0f2a59a41c1859713a653aa35ec9cf07421af43b289c512ba23ac2e885db0e8a4e3235ec8eb139e175c2e883a10d7a276c48e48eb918a273c48b83a10722165c1c185c90bb6065c475891d1166167435584c907664fd49a98665131916f625a85bc931b1ca43c348c5803216241c7898d27562312483c80d2092264c483498d931a0e9c5df919d139e0e444598325123a0ec4406904920ba241a609c1951d712f4638988e2977f4fdc477838f177e2f442eb85d10d7a0ecc48e88eb121a1aac3898fa897a3273c1d193f7071e0ecc4778bd112192f5eb1783a897a3176c1c78bbf0ba21d1438988e311e526364c6879711ed279e15b8340931b4c641c787650b92176c4d389e7131a2714996814b01322efc59494ff23ca0d0c9b0872903ee1044275814b0486068c78f92a91ef526361c789a713ce4f5433289cf072226325dfc5c90bb64fdc6264bb787460bf25d9c6dd04f1264ead4891c931b26344c94b538c6a54da4f3c79316a5278e47b8199122d2526b1e945d129127569d7880c938306a40d1921e932b06a40d182bd023a552a4c3c3590e860bd20f8c1a51e8a1744009801d0bb61eb40a187491d163ecc85c82d303e23e224c1c72d0b0a4c9a4bbc9e71b9227546e3495b8afa54aa4abc5a30a5522ee82693e2910f221c48646678b3a1e3a28cc4510442113a167c5d10b9206940058013034602443258226859b15f4a4f42bf8b2e26520f8c5191305052e2ed8667073e17443a281f102960e8415f833511c21cdc0d28f4303a223aa15fc5db0cce0e7c2e8874503e2052c1ac81a50352068c15f82bd1176533c4ab895b059e0b3474042cf85a60b3c79a495b9ed20b3c7444957802600740b9813c917717442e4910d013219343ca88ba83e307c433348bb8b92176c091872284d306940d18f1f2d0a3daa0f8c39f11e5052e0a5876b03e2199c1cf88f30ba217242ed87451175052e0f8866707420e7c009801d11ca248c47788f311d608c41bb895711c209a409e88b3073e23cc1828283072217442ed87450e6e32f47648e89100a052c97d4269867617442e481a5034609a24abc1a5034607440d68f02927f382470e82d31bd522ee39288e284d34d343bf41f191ca22ec2ed8667073e17443a2870726320e7c1d087070406245c1c885d70ba21e541da917311e61cdc9d688ad0fea24fc0d2895b12ee08c40f88268927f1cdc1838f689177248c45cc70f11dd199e2e4800b0bb600644df87650ad20d7c2ba86670e4a22e449f83bf0f360b0465d896f12ae22ec4bc80bc92af199c4df87650b92176c392835f077e24fc3cd8cbb12de0b042ba85690ae650d43748957224d25e626794bc92af50d42438504927f26fc1af83bf1172199c2e485db137e1d9439285750ad2175c3cc82c10d36104465b8979019612241f0896f197522e633385c90bb626fc3b28725127e32ea333d043137e0d7c1dc83370cce22e24a9c737130d199e4df81a51382)))) (q (q (ReplayFast.packedGroup 6 0x129e4039405219a02a4492834d078a23fc4738c4f094e242241fc553116912ee2c484ba900f243c2b0c34d0a9223fa25dc7930b69127e01d840c87970d341e283c911fe12ec24f83cb1249127e1c7834d11fe11b62a98549116a0ecc48743cb86ea160c236434d8796134c484891f093e0d321e5c34d07962494484849f1292247a24fc39720ba210441f446d8cd24e7445243cb88da0f2c1a6876b074e22d43f890cd0d36242447394b1120511b646e89130a6e243a1e5c3cb069a06541cb8375064a57241d643cb92260d340ca839707960d341929085121d0f2e1e585831286240a1e5c34d032a0e5c1ba8325075a203c82687710e0e50a43d5812311e10d36236849f11f224941a685830b02240c48785b90f3224c21a6c90907960f242d0834d0ac2201c44b88af11da0d244a743538f32572a1a6c353069a23b444b9049129f162c8d99389122523b63d5933711e24cd4487483f8b420f1c1e486a92b8d127e47c8909093e4eacb3488e71206222cad788ec893f242448f84b7123e23f433283c707921684354849f107a21fc369446d894a1334269846d0b1223e447e8665120624242d083c5078e0f24410891f01521aa441f846e88db242448183c5078e0f24492891f0b0619a435485a108da20fe41f849e929b1aa425b9338929756a4354934092931e4c2dc494789a646ca4a2c1232851250e26688dc9277160c3348988926b1c34a4f4931965224ac2b684cd266a0f84a8390c7130524ae2c390d0925304644e84923956e0304588492185a6211a48ec23506b60a3412c9093007e0062212c4251fe610648034425886210947f14559917a15644ef469b87c2163408c93ff0d36495c27084df034e02c4044863d08b1246e1c785972c2d245e1868313060e28da48ac375295254aa486c5890f0d242e02d841523a24734a3749078dce42da47bc47d1e9123ce1b983aa91df15f499d93ac91c30e5c1ba857d075a1d643af93332c9d230e2ce85aa917b0e7425a88b98d66444a0b0c57b02c122ce1c7963891270dcc239488b84621fda04acc230129221e28b85131d191af60d88bd28d4f05b46c546898032049405791c68cff417425b90ac8cb73a342898e948017002c4b9408980160222006c00b0019177600594328bb7002c4a745d78016251a2e8c00b168d172600589428b53002c49d450b801628121e1c00b12610bd6005867e84d3002c494411b8016046a112c00b124106a6005891a834f002c34441a5801624520d1c00b1255052e00592ee828f002c485402180160f0a00ec00b0bb900660058020802747c43c1400b8032051c005826900260b248ce888a8027002c1348147003207dc1a2400b834a00640d18781003a17440fb85c90c9a1b940a381a700160c8c18e8327117a052c461400b828e002c009801903ee023c637414ba07e052a0a3c1a50032068c0a3878103ee002c00985db0d7a0bd44c881a918de3c3479a8f67252a48d404982251eb6104430d84f128de206489e865b1d0205cc285896e835306a419180188353069400c81a3028e1e042ed85d70d7a265c0d4838b070e1a9c4a241a9828e00640fb800b035216a464181a50032068c0a387810bae1af44cb85a9128a176c353c969132206b44a58f1a8b53069400c81a3028e1e042d4963c8baf069400c81a3028e1e0400e814b06fe2534372963c8b53007400c81f70ba21724a254147828e0bd644993f5219a27020a3c14704d3007400c81f70ba2052c1bf894905e9051e00e85c90bb6051c3928269003207dc2e881a70346265c4b485a928ba252c78d81ad219225122d4c269028e265c2e485db0e4a252c00c81a503463c6c7a081fd1f350bd600e83b5137d051e7978269003a00640fb85d1034a068c0bc92f905ea26eca2e86eb11a616a4353801d003217240d285db03461c945b889750f32051a134c01d003207dc2e885c9034a176c0d1826925f251742eb86a70e4a2dc408c896e8d4f17242ed81190e52310a34dc9790ae256122ebc1a3034a09a400c801d03ee4be44dd86eb11a617242ed82f51e5e1c945b8896f0b2246c42b585a90b6625d217ac019034a068c7568eb303f6350a134c269074e007400c81f7067e1e740bb8179074e007400c81f70ba2069400985db03521e7c2c5818d031e0d6417e87432366134ca29426982f23cba00ec01903ee06940058013034609a49ba8c5700390b3e26985b8844b00640d281a31e223ce40fc8f5c842705440b38d2c803b397400c81a503464dd413489071e8a3c7c0fb85d10b92004c00e864f23ce10442228f7b1f12084c02d861b103244f432d83ff23a23a2c2888fb302ee48020f8c57b06e211ca0a3c94b132d006647081f10b92176c00c82250bae1af448b872505ea278c16785d1034a176c0d483b30f5a261c0a342f591c200640f889e311c2006411285d70666172435e85db122e1c940a382cf92de3ec2112c2cf003223840f88887233a06940d182250dd6088c0f885d10bb606a435e89950f3e162c8d987430d360be417a93050d4d1a6e2e485db0e4a051c34d488791c207c400c85c90bb6175c35e833906661e7c3928887028f162c2e48013003a501408c83550a12142c0a3856b02fa16cc0468860910f175c35e833306721a6e2ed85c90e4a17442ed874511e623bc5e8890c8baf07c48ce42cf91c2) (ReplayFast.packedGroup 6 0x2df62bc857b186107c65ca81f116f927164e28b1c973702d400c49c5938a2e460cc8ae8938b2c7c16687a318661324a6249038f462712270c4e112052dbe056866d049d2d8e37f80f509d12c8634a86830039277619d8ed493830e8c97f49af8e6e2fda4d4c7371689261e60184d891c72e4435042cd859a2c82430c5870b5a13341e447eba62e1c623e2c0c90d822f4c44d8e18859b0b344ee87c510c21faca3893f707024c3c99689091652261c85180a901f6238c5f08c4917362dbc1bc9409266d238e4c38a9d06f619ac8b7876f06a22274aba87fd17b60a8c5b147eb859a1f1443089dd074251c42c593f707024c3c9968909130e1c9c08488e322d65384033823512a20f4465d90b50fd5238ea38898711c651c439390a5177a386c0bc80d31af9218616689dd0f8a51c49fb872727ee51c44c380c917a6391c3cc86c1113639023e2cae913ba0b34430839727ee0dd45868ac70b420c643e283ab162a20341d9940520920d641ae878f0d4a5682471cb0d160652c454e486193520b344ee93f710c243344e04861872e30a42c08b14859b26bc16683a710c20e844ee947107020ee499490a1186a2fd45ef872711c526be4d782cc930f1c3c3868bdc859b2c74574839703320dd416683af1026261c421933518f61c3461f49878afa203c409904d108631ec4c342ed87160bb2614c95b158d21864d489af10c1308e05b8b8297570cec11449af93ba51c4b1449a9975626bc4d48baa980708d437186e929da09642e081ca977b51c45de4bff8afa16ac5c893c897e703247008bd3956603045864bd197be2ef63938ec69733257476449858e6e26125c4c11702fd2d3e08a80b52411277659089fd169e27741a58975072e2a745c48b1f06ea0654ab0880f209a4cdc5ea8b0d162a411c56c8b990cca154c57b89790ada15825ccc375266e2c5489f90710e0e2b1c1c38123296e0a1c054949b05892e260ca83972ac2278e406904913c52d3e4ee834b032a2a74a508b02968f41243c785a11619277659489dc940b168484849e58ece43fa4f1d5a91619277e02181ca93bb0d2c4ee8397032a2c0c2c189890cca2c34630904712b62b641388ac693bb0d2c5598195161a0d365a790fa80070d3400149d9869a488a2dfc34d0b7d21a61a688688f4f0d343d349d18e6e2fca4e3c3a106fe08d48fe90a493872acc33a8b0c937719a4aaf434b92ea2ba41a5890913762ca44e0cab3161a419454e49bb96062acc1a78b0c869725d44dd8b29261e02a458f8a9d0cd62c3425b86a92aea1b4c1a8834b110126fe2238504937b056c73949bb92ea4c3c0548b1f16062c344dbc6690b0652bc41888372092227c632905c8c63160cae641eb8c7a07ac31849b5889e18ac3ef49b3a5d2446c70349af9712419460149a996522ffc1a78c02932f1ab40608e3a90c32ef44cb8b29187231041a7c861069d265e5cc90651881265625a84c11851261e3d58bda8ab312d42ac497592de2c724b9c3a1136925be2a889fc92d3065c4fe495d8e6e2b624adc70f18e1254e797800b134d247617a891c929f53fc04c494ba66e42a49d64949a09a276a498c2352bb64c4435280bf135d24a61a382f8924b0e5c1b9903b267912a625486b32c891dce2d588650f665752259c4b30ee5247e4068897075a1d7c4ad491984d25682489c375265640e4959490fa7e23ab2484c7990f79240e088958491ff1e5c9b948f98c060faa478c621087a101a476c3830b911bd632186f48cb3196460b436f8ea21dc21a6c36f069923662cf90908b8f171c2bb48d1a0fa08ca1b7c36f11a1235645a864c915f11fc1e2483f871e22bca07883f057d233609a89a7016f02c405b8018916b17dc2fa8c4286df0dbc49293d711692286020918686df0dbc29d89128d37133c34d436f916a15f4468947107660d541b787070ee2228442188f9119a2422468c545121d23360cc8c7a916b154445a48c98b22414a457c04524a24e8c62148618f5e22b499e434d869a246241fcf2318851f462cb84dd0e42048c28447a1834a48422dbc7a104d50f161c7859712aa0afc022928907e617fc621434d878a244c1a6853f11fd0f1e2d1879929010f161e383c48ac3161c26885b2878f162c2d193470b661e641e38465069a135a169c2d30fa10f1e2d183c712050f161e288f888db16243cb85b4878f0bec1e288f9070211b21e2c8cd0a920f1446685610b6e0f1c4e345b7878a233436383a727ae1e743d6853f1225158646683c5107e22ba1e2c8c9119a15842a4876b078a0d3429f88d10b6e13444d989b706aa4c7ca02860310c116de1d3879d0b6e2742468c58b2366244a464c8cd0a920f1441f88c911b2234426891b50a7e235241fc83f119916de3d689d88ac3233447685b713ca3cbc2b089290aa623622dbc58b119a13442db87930a7e46cc4ee45b789a2162c46685b70b46314429f89dc91db23341e289bd138614fc4db88e78b4612ea466c34d11fd0bee2c382fb0b6522be46683c7895e0f1a1e4c2c10aed0f1e2d083c70792252a41fc149107d210620384090b8200141f7480787de1762253c06d21c10f2e88d92e92cd50f1640383cb069a0f1425389a90a7e46d44ec44a7878a252425343c58796247c25388070f264eac1e283c711ce02b498c871d1f123dec96d8ddc894f0d34253883f11fd)) (q (ReplayFast.packedGroup 6 0x307625a84c509923072618cf951c3e03546c04b7d8e521bec29340b396fa02cc00c4c2d88ae11442fc83f2985301948694c118716063a605c68325be310a5fbc65d179f028c231491797ee245c5e749758d4225d25fbc91717ed300e09d813900312fde192831914692f3e51f831f17892f2e6058bcf0e1a2f2a5fac31316852fce1c5836d047208d43624be58a5a2f740348be195d240d25decbbd263d2f762b292be97b7508470b88c8977b4e5c1aa4bb78b82187c1f9845497370a1c17e4b7d96fa00625ccc4c9096a13046164b95880219042274b919d2e056c6c747c78f8e03a24dcc8fb0aed109621289b896fb08dc9264b47898a12d42608c10837708d40dd4b45806e0afa581c125003202bc15f4a3b802e139498d41bb871606ea13ec0af0971070611a908104fa070451d427d867206e4040827c897304d425c4af78ab22c2a574c0af17352b663479092958f04d4294806302f92ace2a8854514c12a761468940947702bc00c49e3871615942729035031e02d4092410180c6575a017c02f02f604044d0d3352b8922f62ac89f8820322f4594855113ee27bc2bd8100917b15444f947cf88c6174c2e5874482c34c64621868f0f4504ae2bd88bc82030dc42608472805f05ec17681491652169c288816113424fd408b810b20f21e7c72b80af0032012409a8e7301d604ac3e787c90202009401780311aa23ac4770808321d926861c583b30a8a2b120b0c38b07662ca44eb95d51026210c2a2816116011bc625a84c115fd0e6639b8398892704d49be417b82f61bc4a9690a526e60e8411a8b290716169c0cb89f7098226842498a030eca3cbc4d39425128203bc1588689125e531c38a84d9216a42cc8c581cb11a6536a249c5a709252686594819713ee15ec85282ff26e60e8411a838b1bee280c2a289fb0b224cd42dd812124ca27bc4cc80fb0e1e0db414093808de328ec1c583b302f62ca44f1906d13421bc454e8b1a8de3254483683a105da08d479789a7128204243784a9d8b4e2c9c3938acd09921c4c26c8f909343169c3b58727134213647c8870d0e1e2b1251dc38b02f60ecc4f1906d12a237dcadd838b0766151456288ef15ad278e0cc89d787160ecc49fc54515cd12e60988018894704c4084817e82f724fc0cb84a3266a4684aab9335071641ac9fa8117066e042c83c85650ac602bc00c813502f6018c29884b92a19128e0cb8b29094626564f6896f13ed128e49f8b2928e22d3c4ca89a71bee02bcaa68f2f0212006409a94710982151458c8ab10d56128c45688830daa18dc9be8a82932b24fca3895bb127e2ca44ca8ac111de4ca45694995927e51c44ca89c38a8a2ac24cac93f28e20d3c4bac545161525be1a789f892d3006404493fc92bb100c294493f9652066457188ed95520d3c57248e594be230e1a78a688f63289c1a78a4c8e4301a400c40158716005215ed3212381051616680030b2e1ec40a295af2cd2275c4598bd31c3d051616687b12632000c2cb93b9028a51c48358721057a20ee4b78caa857b000c3d882bc906b0a3c39c47b1859a000c3cb81450e4351c439042ada9d602741b682ad25fa310c2e28c588e43587458e46f1925e11be85a92fc828b0b34001838308de1e549d882cd0b2e000c23789d71e5e1e5498c941f104259a4ace90f3116656bc3a386f1028a07b45e99469127e2d12378c2cd08de000cb34859713ae0e0c4108795263250948c393b90cf65674b2588b32b5e4d34a7f95fd11da18fc3788b1d0b722f4c269954508122fcc07f8be51c66346a378c7470e4111be1668003070611bc3d886f08f8b4ec41a147b1859a000c237838307764cbc3608747163e25744728ab28e4325a45cc46f1877e02641cf94ff068511be16680030f2e25d215ed3730f89093616f89e504d209da0fac26904f107c60088005024905360a68e6081fb00dca2a40e184760692055c23505624292001c00303e20b3479789a701f602a405580e10f262d6462893d52632026c04e86650e0e2ba40ca8a9d161a2c0c4fe93f727ae2b1c58a857f295e20d441d87fd03ea08cc78583d315b22acc9888a8481c302ac00181f115d2065458f8a9d13fa4fdc5638319072e278c47940ab80060b340f893ab15d2065458f89fd27ee2b1c1b88319072e278c1d5407584d21bc2001c2cd03e21ec400180138f263142001c2cd03e21ec43c993ab0b121d941c793d526321994343867b15d2000c9fb93d7134e53aca098729013a00840098ec9153a0af41d1895c80071c1c39088c3132a17244fe860b072e2a74a3f880d101e204482487c3168e0dcc5ea80ab10662c0c5868ac7015a12b42d086af01c24ed4126846f277e01d407e873100051c8639089c313f927160f38bb693872c0c5868a9d162a02b4a929478932b27f41cb8b03161a2a745638b15015a116c25683170afe11c49e1947e92df4fbc2dc495f899a0f8422847b18f622c7a461c325063228ea3d8cae9059a1ec44fe93f5161a40f41b88ac68f632ba44f1947883e32c745c881f0857b2c0c55980ad13861ec478541f183e227144b78545162a1a6c2a78af683e32ba44b782bd059a26541c793f5076607c45be8892857b2ba44b78995057a15ec58142bd859a0e343b588c308e6216c432837120921eccb2783b105fe2b1c4ae811706460a1c15e81b912bd) (q (ReplayFast.packedGroup 6 0x11ac55b8cc11de111ae2358c6495b30e744f64a538cc20db2513c5510a9e15145294a17808a32da4e3c23718dd07ae20281ea9377160c4dd409582ee02524ccc38b1959166e19b8b88802b0ce400a44b38b3612ca466c1311199241e2fa890693270f846264987871a2b624bac02f0289127e21f849e92830174aa84921846a4c4248ec3350e4d04ee852823507420dfc09d44958b42125248cc365133120b630e882c91470dcc451481b98c252ea347c38d0d1e1e1a254c81b15fe12d4254481b898212a625487c78aa227b2254c551095117262e481470db6310a254c81b0f8e27dc2bd84a913f122e62bd84a88ceb02b433a481b949a289c52587c70af60e7445c47c7833200bc0cb8a4b144e285c4458a4c8ef71aac603423f88c208fa206c71b081900fe0e68043007e0afa38dc035168900e611a8038838708d40e194ec8de31884293420984123c7a314ccaf1962023a2c9d0ed291a0962148c8b50c95097630c892082f751ec11a820f03be43bca498ae905220bd20a6c14d1d2d00be017817b1d95084665f852c83e7332c32641cb9c0638540fe8e0882733cec0fe8f8a81730e7c4f240b3867608aa017cb29005d00e60f280b306d900be01c8139005e254405c4139805e00e405c906d074208d41bf817b0b4e428c09c8b8d2232323cad085930526171485a81c383961b6c12c413986fe428c8368235074246645f6956d0c5253dc0028987055d02e60178039074208d41bf817b0b4e070c12e8b5118c2096405c90a526260cbcad095df2b6a30843cd86e303e6214c09c40b9838600bc01c85a704ba08d41bf8259074205ec85280b9054a56bc38d84b5103507ce5f68211055d02e612e8b51046a0e84ad080b906fe09643cd90b317f6072c1078bed22321dec4a041c3805e00e41d0823506fe05ec2d381c3214a4c4c19781f305b22e3488c8999191e461412695a11d921a2c37186df04b21c646108853168e328a16cd19917da0b642c941f3838600bc01c90a5074208d41bf817b0b4e1e6c26c8765128207cc8c289c7051a2f920e1c02f00720e8411a837f02f6169c85286f10f8e206c15294d903862464877481ba14a0e841bf83431036083c1e886e31d7d206e11a90ef29261b6cad047c7a14a0e8411a879b09b21d944a081f322321dec1588f2e8ef70e8411a837f06860a4c85a83d12b4257e238dcac3162623bc56a46918ef61a0c98d4593874208d44a085930d721e6a2c9c3a1046a0dfc8a9836d0d761b6c63041f3a33207cc157425d8d22447a09cd0a5046a0dfc8c289c708f60b7c296881b07a102ce14781e7123900e6017837f02f6097464d8cc5094a04e401c87950dd21bac26782532a6202cc89d871b00e6110c63692a1015251c461b87c712e902ce1bf854507662a0a01cc02f0272032464d8cc504ba0dfc0bd85a709b21e6c4c9908b0b26094ca98913b0e3600e49608083021602ca12dc0c1150104e664d8cc502721bac017825d06fe05ec12d839f26260ee45e092c7247a0b942964bc1998e1c6c89d8449088600e4960929b2cea571212dc25d2a6205ec12e8cc50272326c66386eb0e3644ec221953b007214b44d08c1c8273032409c413b854a095a09cccc50b4e136412e802f06fe05ec63d839f26260ee4360879b13261a1434b908b2bbe0d9c09c813b258e48f4296413b85fa1cfc3a0920f003a181489d4139827604e405c8bc116d2096a63dc02f198a169c26c825d18f61e6a666c6a9145531ee34b837f18f60ee41b18c352bbd31ee1a18c35ab3657124c9cc7b1325164e2c9908b0d2e1104223920f0206482c2968491026230d2665c4010c3e14b2664c563239131ee5948cc89327264c63d4cc98af629fa663c55113d1223e22b84510bf2223a636c039066e105c60ec1cb1733171484a4653841635d212ec02f06fe2e641dc8363183a31b43248cc50dd2133c12e8653011a0214ae28cad8b762ba2329c22b005e0dfc1dc962b02f6169c65688a10ca533160bd8b290de23afa636c17b0b4e31b40648b290d821bc46fd8ef112461aac660c6a9155d30760178b9902f60dfc1dc8363183a169c6628cc11d7d33165948b4699831ba4a5284d4983b169c26d8c1c997f138c3a24cbd89ba32c46578090996f42649288786996300ec01b8506995f017c0319370917b154445e4ca789c6329a656c45509a931fe86c8c7e9953436499082f898ff31fc6194ca78e7e1c12619c22b1866088a652c22b044617ec9304ca3a2863bba60ecc1d1d7d32863d58b1a993f12d457f48c19182142264ec52d09c642c25ccc02f06fe05ec5948b991936192464e85910b7606445748403010a11544508ec10eb63b1a64ec02f0676571264dcb290b4e13540bd8b471d7d2e66594817b0b4e2e64a624c99ac6e3d7a168c36d18e20b442954c978076597a644d68b1912363a648c06700ba08aa647c23506fe4e145a84c8d9cb605c40b48d20991717049434c8982ce3982642c0c11615320e06089f898f729d42358a88973b57ac5ce812493c713744f14c718ae657841b64c6f80322ba40534c658ab22c4262cc439085a364a4d6c58f1359315e57280c11551313e227803b08ad04e609d813901653126315861f08ad310626e852700da470261fcb0b28ea2c4a32cc6210a59142e32c850a9873153c5794c35817202ca619c5fb0c95) (ReplayFast.packedGroup 6 0x1ffa450d20705f900fe1c7859727c200fa431d07d054520f6196839888e307cc3284399850e4bda1a5d3c308e10aee2cb906b27ae4f54655931883430c8c59f419f833e06844024233857627fc119834b0b460e643cc934687330e644fb4425860e218a1ccd30f01520d2c1cc879713f2280c4db8a008733168c9a3434b93ee0e643cc834b1212051499a80c9084a20f41a9839f10161d1c39a8e48907b2b6441e480b990627b2212c399122a0e64484930f2b3a10944618a22884b0e04987879911fa1094101434b93ee0e6445083a70696242429b880a9143280c1cc930f0f324eacb2595fd29fe3b521ccc9f714020e64501930f015226dc4fc43158d560c521ccc7970b7222849b993790d820e7c1cc48a1840623f42fe879707064784997898b073328043a38c0720561cd41cc483dab5a2292119c23313e512864659388846708cc4ff82bb094227da405ca2d069e2982250c80b266a27e422d83970b422284501858313de1eac44b9049107a4e2499e93bf0f1e000c4f6872f0d4a46d44b084a509a60fd486c9589094122863c993ab071e269c9ea93190f5a5674212c8a10b72134caa286e701fe102421248a58b064f243d58a12901727ec4528a031016134c2a480fe914b14dc47380029017162c63a91b300050e6639b8a42846727fc15d839913e627dc8c989f908b6130c2c5838b031e03ec86780a91016280c1cb834f2aea56a4354933913da1994454867f017e24343fd86370e0e27a4a4989212ca227c411989ee90170dd44dd880b11491fde2618cb6873327dc50089f313d64fe44fc4315915a1fd4455880307310aee15d89ff062a1fdc4ca879926e51fde18a89ff057624244fb89eb0fee27b2461ca33111629a23d8c79926390c564ff82bb143a1ec44f988c313ed0c2618a830921d10c5650383151469230e46189150b060e5c1ba8c9b210a58b44ad88151225230e48a8935118627c249ac397046a576c98886a5017e4cfc4fc4915a756280a489c707186d230e2c1839712260c3448a859f210a1c1c3878c368f6327fc15d8a1d27561ec452f8a5914520d3452547b18f6227fc15d8a1d13da230c2c190fb101a41241cb962d0e0e256c49a9389186f000c4f7894513f5230e9d588c294df09541134a1d93fe0aec50e89f694cf0d7411d94ea943b28744f94a5d971a5a0250eca2114ba288c2c18397126a256c50e4a5d94420e5cab0880f209a4f245014a5b872e5724ab04a31989a101a510c7931d951fde11887f713f128765099335143925be8cc95a1171a323a05cc23507062a7405c81e703ca2ba45908b5085770aec52d939514dd1fa6056866d195a1fa21e9d37f2aee0f4a15dc2bb12de280451088ff186d28866628cbf1462288452e888b14cd331665f8c378f2e30da65fc797268925be4b78ca3140132de9b18cad8aae4d3a651c9f313d6427c4fc4c9b864627a24b7c9f7193625bc4f64c9b9402326c4f9839713d25464406904920ba27e264dca0113ee27cc1cb8c9b124202fc4fc894d88b6253264dc9f9208e27c2643cec90ea21d5477c4c7b8a5214b427190b12add31be1c686950bee1e1a636cfe5085e36a2632c34715460d12626c96517fd2a7611a83a3153930de3608c071dfd30766bb842f1ee12ffe31390d904f1286e22c862108a10f361e6831d1bb120ce1a08f6a85770aec50d879a8577286c52d8a7114de19a441987bd145e1aac15d4a1b9066280c5ff869f183a2974a5c8a1a983b20cc5008a0317fe1a7c3348ec297ff27dc5008a030cd2160c5ff930f01524d3c4f642bb9dfa0aec77f4c078d5633325ffca030cd2160c85282ff265a03ec2618bff13de5744387889f2732220c4f8937f127a27a25ffc3a10f6a08d464382b09067280c41989f297f72ba4867483394020dd4419839712752f96b25959d027d0ea61b9839507512f06195955897470ca494749d58a8a2a6a48fc20f2705238611d8aa28b9307741c7931104f22e2411e85c891774394092453d906214f40a2485da84a45c47974833a07a2962418c12b0aa227da1b7c375072e238448f880f209241341b7964e8da3275495944c191762172095c551025627cc2bd802f2a5a27ac25fc4c1112504ae0958551005e27ac05686d1140219b425f46d18da256bc50146d1a96227e225fc9f9097e1aa4a0c88311066412444090a70eaa1b42021c043044d2e2635c9578968f2a843388b26955f07741144aa38746456a379c6b90de5284687286888fff07748df93108073041401c4775879a0c6c6ec44a98e1e1dd2095c12b09522d1c0cb8a28895312a4095819713d912a62ce8aa3095204ac01789eb0ffe24e62d391a28fff12fc49c44a989522d1c50889a701523cbc07d879526321c1c9ea86651bee2a3480f8099073e0bfca7f8aa7154a0ddc141829f0ffe20dca0c8aae94232d1c095802f032e28cc50894b114552d1e551802f13d62d1683289f89547065c095c12b155a04ac2ac8afe82571304095446b8aa2151450e412b825600bc235859d151a2ffc2a88a32825711ac017812b15324f7c5894a538aa227e245ec54f2775217e529846290b719a43368aa28de718f4379446b898212a41c1857b005e11ac9ea86650b3a16ac42d885d10be412441987c3117a4eb454680ad283228ac5d19415077629d2235c57b0952169c3ca86c109b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305c98c930916b217f404f8729217e16641cc8ac4825f012c1c085450256099c5628bb916322c6c1bb84c90cd6092c828812f0d5a2c2a133c04b1e5e04244d3812b007e15145628b1906ee13241e98ab104622c64264859d073a4e9435587e9115a2c043fa8883016e099c36a88b70102073c3198baa87a72c6456289a701520e0413090a3025e0f4c3328c430a9f504c46a8bea898b0e5466044bf8662060a259c679030911ce9d68ad687332a0c558936d15ad04be55890a31505012e097804b15250e4e2fe8724809704bc1cc8aef00960e4c5714399825e4f5c49f4393a9622b92097c12f00962a5c0cc812b151e0dc42bd8472825f04bc0cc857b097d0afe09b9066825f012c097960107320e4a097c765025e0dcc025812b15820e6418c83b1101e2f543fd954d02320d5498f82bf0e0e010405480bd234e4f3404f81ad09f229fc2cc89250da2424456986a527e50e4e64f8892835f23441c99666825f000c0cc8a5a8097012c549812f00961514573869b0a9e2b820cfc333155d04be025859d025e169c5768c7915de1e8c9ea85450a762b9c52f80028097067c08c804b025e04ac54789270006561c2a78a94833f04bc025819f153615e4641419f809604bc43287b302565754547404b896604bc025812b0a8a067c0d7869b098a15f42a78afc898b04ac09784b30096067c18c83b1101e204c82688430f561a8458941af97722c2c4718ca0833f1514556404b89661514262812b025e12cc2a2859d007e0dcc0a48aad0ee6156c57b81190d360afc0548397075e20344089049033e1f0cb27866701ca03a40258c390a76000c98f847f1e26542c0d781ad0e62153c3578c2495ef0dcc57b86d115622b5c2a78af5099e52cc78981ad15052ab6562869b0a9e2afa262c4b5098a2c2c34d8af2896704bc0958aad0966151418c853b0762000c407904d27c62c6c2a781192b0e2bf2556c12f06e6169c2a2853b00061e8c9ea8a5f161640f458c4a5f82324c7c24382be89672b2c56184b3159904be0978199152504be0cc812f14be2b9c34d854f01fd297e2758a5e825f0664576812f15de13242be8c370d522b92097d3d714bd0436097810c88e72a6425a8472898313042d54925955a2bfc4928a96998f145c7424cad8f2a32b2662c62b245d32fe74285151ef91e4675185151ff50c0e1818790996f1aa436949358b8224d2656c383261132ae199940290af215c44b4c9b866e4592530c9330cc50e660cc8ae2825704ac530839898b3065c4f8412b8256268261bc37b233d04ae99a8c59052a04ac3b585a7186d316699a93f52b7530de19b8c3701310e6662c8295073204ae09585112c5131b6a388a9298b351dc4d04399934251dc1cc41bf870e0ce40df8105251d0e66b148cab074e31641cc89a10672326c63641bf86720e1c143905711c24ddc0df801899572684836893e9937042c08b8387281a16540c980b1016e060625c80810301320e3508a98873326849fa89a107320cdc919933518db5534add893f2942275262cd3f5134131360209396987f485c8f5862308ad30deac9879e9727485c5c991ea959f0194ac043999342564c1cc93f50b4e1e7c5678ed687330e644d0422983be08a2329c6531f151e1e3c186e90f0d30d674585171f6514f6418853b0a79309e90b94f7172718b429649fda05e1aea4e1d573056e561a4d6d11922c51a8e2ca86a30bb5252e75285151ff91bd686f922e84133e7c1048d808de73604b118f9e829f09e413a861d126505360a6814e80eb133c37981a70dea01d245cc91b0f3d07a635c81e88c831904323801c84230844294436f84764932124c9f313f631d4501412b828a0dbc4e1812b049122de2a28b1921122a0a095c465025651c49fa802f2b764f7c4ea424986de270c4d0802f066e0df49198a9704624fd4a38811720f22c2445b8b0101524cdc44f87ed049206ac4a5928f15a519e60058182872b1acc3558b1086df000c4d68199072a270c4d688b90cf258041b748b9833219e458488b9162526b61ca8ae3138626b4577802f2ad126b641889ad127d19e69fa88308b7b026c00c43958cf2270c0018b93266a48cc2ca8387184e27f401783950322203c40880a9209a1f0c2de8c3e984f4cd449f49fda7ea1a3461a453d8a7a27f25dcc57d0af22c6a5c9d2332a590e561ca956107620c944f546798cf2298699a8a5f833224fa33cc5a70cf1270e55287c728ee270a52cc5cd1d691c0e381829282cb005cafe414d829a05940ac8e4e8f031e0494c8f3c829f34fc6c7814f1a4d24d632194fc83a3074449a46f5899e1bd23bdc6b30ef526be118873d13a526163a389851d911ac639a89ae8d5f1abc358886894970d6c9354a43a51205f251aca3518b231b251ac427086610d46ca4a2d9a9a059c72a4a299b5210846cf4a1d808a0fba503c06d027d230e54f88c31591084e1098e4b02b6348238ec62500391a5634a871d188527de1b887372bba42f49df49c980d6060a18ac3151725265636f827893172ffc870495b86b62722086c28d021a4e3a49acf4527ca3eca48ac61f28b905ae424927c82ab24540b581551a7524566c581531d250ca619482872c6a1934a24861f0b49244e5aa878c91cf1aac5dc48cb88ba051a11ec23d184d230e0d68a8683430c640d048a5862e41fc2e747ff8746) (ReplayFast.packedGroup 6 0x51c866853c83332b8c57294b11525051e0a39471003e13040cc87270702428c484851126521d1c0e2870f0e6a3eba0e2cb2716362a2c56f859f0e2618dc18e9330833351c4484879711fa080c9b9883a828f266c0a381990a6e2b9c13f853f038909fe8668ae518da52c4571410d8232162c08640398716433c0578038821b1584086856b2185051e39a84c10a22051c3a38ec904fe1dac3ce858b0e1e40b43938119219a50143f885b50ad614fc28380ff08fe1124b25959d2b55051e4cd801f0982051c1d1858b27ae04641d994050f3a0d742da856b0a0e46c43018725216a568213fc99b0331067e00f851120ae0ccc13f80b701024ddca5f8835033d09fe00f81dd20ae3cbc1c787650746162c28894e114ce53ac1e282bb04fe279404f924109d215dc65592e70b5a4c14859845124c2067a260c2ad098215622cec02f153d15f696a879b02663cba2bcc02f153e2c14a588b0e8ab3266c15145518ce202b445193c886071e94095426b96ba09aa00fc01f06064fdc552855106064fdc00f8a8f20ca2b0a2a8c303003e2ca49fb8ac1069e2b0a29ec537158914ee1a78b0e8a671e7c7d94303803e14dc01782ad070e0ecc58b41b1805e06c2156c02f1591098e183826283df00bc482407f882201fa099c9a7071e165c156401f933604cc299838106061e6498480c928e2007c3b582950a221c9c3a385370d5a1c3c39a8e4482672aa40f78a9320ca2b92086d4050766046408680b7026605f40308a4a8a670a8c14a801f005e51c43b5851117be1c9c99487471f5e132601794c886070c0c55494710a6e2ac2181c30328e214cc2649471003e167c9d285371152252454d44c9a8e21324299c53716311326594801f28e20de42cf94cd0a6e2c02181c01f15da07bc549899715c907be8668146803f266c0cc801f03de2ae40cc801f03de0e0414d879926122b7c58986b306062774545429b805e2c920f7c381134e3cbc3ca960f1bee02a407d93d5261219940f78aa714ea0a6c54644b5805e2cd45bb829b174d07be1c087952612269c9ea960f1bee1994054947103de0ddc118824f0fce1fcc6b48537161507be54c8a91096a29ca00fc1990992007ca3885371635007ea3882950f2e080c9e780c90d82504c99188d503de0ff43608537176a2eec00f8b3289930664260d471005e14dc58b446b81921b042358c571c310ebe39a823113a50a8e0178aea83332bbc9eb8146832f4bf4b2e41478a6e2b9a095c02f04d5012e602802f828e0664481802f028e012c0cb84c1165204ac4f784c10b2a499407d8b290afa1dac0a387e9075e23bc387889d18b224f43fe82a329b513063b588310a760b32025c903009512d63598302805f12d40a38197005e280c260802f805e1324b34853c899300bc025d52d028d00be02590cd1bee00bc60444b5896a051c0cb84c111260e042648a330b4e25ca264c147032e13245948a2320ca29a2264c147032e2392260c04b219a00bc29944b5896a13040a38939032e1fd43f4812b13de0ddc26489a712ea02c42a8803f284a0e0c4b789f92b8a2d9c2ac89f105064eb41839537115218d43fd81eb01fd15660a381970fd204ac4f7893918061c444f4847117d515463fa8147032e27b45a287e8898351c4025802f2c5112d60a3952d13ae012a235c77b0f8d0ebe3d58a0286af2c64ad48b0a848b29f403c86d4828f15440a341ebab0e5304ab941a9835a355a0a3c903134227bc4818147035212d44fc41a98afa167426041479206280c2ce8903134215641ab897512fe051c12281eb101a41249df8735028a0ebc0d488bc875f26840f5881310860ebc2ce85ab08d615e41b986d11481051e48189a106ae15644ba897f028e07aa1d7c4b5156507ae1cb83ae828f0e3c4ba82452a0624642ac8b670e2e09a434081470d1a0d5c2ce8903101a41249df872f117a54140f584e1016d0ebeab08925075d0d5e12289752cd2240c4f94245848a240c500424591c625d448189a113de15642648903134225fc01f89f10fd227e41cd873705064eb41bb86a92aea444476288a90ab642d48588357048a3c72471c903134227bc4ba88e3120626842ac897f007e24f43f4962113d1238e4ba84c911c525d6418896f8a76051249fc117065a4a3c0828aa2924f14dc56b42f5846a0e8c4f28269007308d41d189e52176079c01c82f504b124961b88a128f8f2ebc3548ba88ab3156448187c68ab315644818a5292335714481c7f50095238e2d3890291a32c84a4948b7861a2aea449c19714a121961ae924c906320c4017804a8feb14ec4ba47e9809627aa3c0c23512dd1dce55c80c116251cc60d384cf091d1c0e31182f88dab06b46a046af8b224dba356cc8515611a6e02f813e838b2b8434d8ae6831b46ac0e2818c8d5710f466440f9897203e400c46a386b64ae2262c92715dd0e561ca84c5156d1a8639a89a886070a0c181469183ee1e0233fc3a324950ca61be832888e715b423941bf822e06fa33cd3350d45199e0ca949c8af7289c52a40f781ee1c0a2a2c7650d2109361d1824c8a1716445ed417b871605ea239c5670a150f4e3158bb687331aa433f412f86be2462025c04b28e204ba133c9a31f4904be4ea812b025e012c2a28ac51772328444b9049265211ca097c12f00960e042a2812b0b2e269c3ca960f2b5e)) (q (ReplayFast.packedGroup 6 0x18d460e41a381f24f5c00f81450b46162c3b291b302c2269ca1291150aee138c39485b50eee1c1c797814b02ea0e3c07d803f097624ac35990b3116653ac8fb809d034213a41c881a3038a070c0d7cadd159606bc55041c595862b5454c81af86ee06ba0d1caed0346070e35483990eaa3eaa0d1cbfd170e2f9c3368ba483430ccc98382df25f211ac53f8a8915024fe4539414b81f2162c00f81450b4646cc25d81830da2233426b40f9803e05140d080f90206052c0e28355263e2d5c225887d082e1e1a0a5c1a101f21e7c081c01f028a3cbc4d388b527ae05cc08193190d5e14cc0f94103916a040c3728c430a6614f2081c8b503e6166207cc01f028a03e40a581030ba207120a5c1a1003e0514081814b023206140be812b026e192419f414b820603e40e241038f3e03e60d08161003e05142cb838f1e5e269c45a93d701f2040c98c93d528264b7c148864f0042314437386d911665674873814b02ea14b20a5c02f03864fccadf8f6a820706840818c430dca1e8a081d3d7034222d4a1280f907e2007c0a2877728261ca414884e30df21bac08188cd199214aa081c02f003e05149eb81a1116a1ca437c80f928260a4437586c70e0e50941f88f2f02c200fc4d388b32b3a439c296813702ea56fc0d140f99e5e04249eb81a102c2269c1c78597003e051407c931927aa504c96f8021020602dc8b582bb0dce30c207cc01f028a269c7978109284a068445a838f0eca1e8c37286df0c9218f44358c43003a1be437e810322d602dc07c814b013a0db43f0827902191a0606f8f908ba304641aa9405263e11ec626450b8ba203fc763447ba31205f492d80b1097106860d0801f028a11ec3bd81190a161a023f4c595016e006443281908f8f00bc2bc8b248f4b00bc5c59583181d1e1e2c8811909ba50146588bbd094605fc09a80b68ef711ec0d081c488f706843cf43aba1b24be20d0d3d7034200bc2d38549162d082675c8f61289a3d6a0d0cf2f01f6058401f83ab26321c1c0d0817905461dec10441a18756007c0a28161007e1b4404681a109923c921d5c01f028a3cbc08480fb284a4f5c0b089a7071e165c3b287a3075605e43598403016e006445983c5013a11643c3870705461dec19f847b02191dee1558333005e0ab40d78ada8dab43d476043ab8f46269c797810901f650940b0803f071e165c00f814512d2026c368808d03420a8c1cb83ab0f0e09f21d5c02f0556068438386d52b160ab41d58863153d1b562648eae8da3269ca128f2f021225a404f93d70b2e1d940c191d90d67115c45784548d5f4f5498c838f0b2e058400f814520ea4c7ca0992df05220084628852d2b3a4382340cfb30eaa3e7a104c20908dd17467cd84391af916ae23f92e88b4f00bc57c4599852242dc32c45599ade3d7c06d8dcc8a7b504c39486f9081614b2299c63d088a112c296931f24361cfc39441f3811a07ca274d64b017a027416844c9805e230a237c02f150d0aae017961a8387544461841a1805e06845e6831d1691068e7af8e0d034612647ae41a3805e44847868f5f1eb635bc215881c82c300e45a7801f028a0e2c0b082350742428c9949373191e02bc25c87810386068c36d90b118c209640f482ab06d9070e1d08c71216a070c858895683874b543cd836d08de3cba0d1c5c50b9a070a0b0c039169e2ca400f814504d6168c2c591b3034616d409a937d0f32058426b43cb87962db43878b3c87971c343898b4082c3007c0a281350022003c0818403010625a40648160846f0e2c11b8ae904ad0c0e01788f484fb38347af80d71d7107a6176838b031e062c13e8bdc82c348f403840398716007c0a281610b46162c8d981a307662ca417685b5026a0f2c11a803900d20174b12852d0a5215cc8c282112b7a170430f83d3247e1d7426b80ff0f261cac76340398796058400f81450b46162c2da81a3026a46cc181879d0dc607a401c827900de0842250c5b5128e1e721e5c01f028a05841c583b31652162c0c785a30b6a0c0c264894723661bac1e58727019213a417f817909420e5c299875b0a773b0460e80fe8a674e443b986ad0b02231a274c72709d21d6c3af8f6089d33e6c3b08f6689930584181858b003e05142d193e889831c4c3878b1a89431c9c5e58c571c350c0e00f814502c2068c1c5858b05da2ca41d990cf2366168c9d5895518161d94007801f028a135c23181030806020c1e98455116a17420b0c01f028a09ac0b0879f06062604250838b0e4e0484357931f177a02bc70b86030206578c07c44a186aa07120b0c02f04d625fc1c582a3120a058447589870356181405782f52b7e4f5c383859718161ca423190bf0b3200bc56489f715b509ae594810c838b00bca4741bf86e206ba0cfc02f04d504360178ab50a762c1200fc10d070e007c64d8147821a4fdc00f8511028e07140cf81bf107907160a3810d27ee0e1c00f8511046a24fc0cfc4c90e8e14ca0a3d3f5021b051c08694710a7904360a384c1038a2ca4274819f16f212845668c75158a205408688b689430714274819f028e2ca45658acd151e4f4c561419f89d213040e28b29028e4f5c4d38013007e2a3c1b98815061a0c8c55d819f14ed07160a381c509d215641cb8acd151e12845604559828e4f5c29e44e9828e2af213fcacd151e2b0ca588ac0838b) (q (ReplayFast.packedGroup 6 0x24324a4c56724a924fe5ee91b2823b0474a2d493b832a521249cc3a7051124961cb8bd6923313742728124920b168c23649038886102a47ac04124d123ce2dc91a50b6523be39a89d08f9f147c3e7857691cb16142da485ba9ee27248f54533aaea0a3a0b4c53302e205a468f45339a5e059c726450ba1b627f2265c85b152e19ac58444bb968e2c1a25ac12915b90ece3cc932e83db0e04b34879503da23bca3887c483db07b44e5834283db0e042cb8795182e19ec3c186652cd200fc1d98331134e3cbc45980a92b3a504c07d817903da1b1425a85330996142c44584ba896b51a415684b52aa6034c47248ef8702165c986964b2bfa239e00f85b50b460512472c4c91aa9238e38d92c4831b0acc0c6484990920bb4832886491b3055476948d5899e0c0a461c39b0e6e2d54853828e861b1e7c39388931e010bfe15182ff061a1e1a17fc2a311860bfc18c86d5119b45fc0d842ff81f20bfc463c01f022e516c0a248c3864a0c7c368917d036122f638786d4916f112c01d83f0915f085496248a3885a205c59d85548483310c1c78241134d00be01788e6846700bc11946bd805e1af220ec02f083922760178c44912700bc5ef4889805e53a243ec02f225d21ae01789fe90cb00bc50f4863805e2dda42bc02f156921260178a2e908700bc5e1483d805e30f241dc02f185515560178554906b00bc5e34831805e2fa240ec02f162d204e0178a6c8ffb00bc58e47f5805e30323f0c02f16091e1e0178ada8ef700bc591473b805e293a395c02f181d1bf60178c008db300bc5bf46d7805e2f6236ac02f14791b460178bcc8d6700bc52246af805e29c2345c02f173d17460178b968b6f00bc5c54599805e283a29ec02f167d14ce0178b348a1700bc59644e9805e2d22265c02f16b5131601784ca898300bc62344bb805e2d92250c02f176111ae0178bac85db00bc532428f805e2c3a0e0c01f028906f6af6905a829b0174a73405580aa576c0a6838b05d9053602a95db074651ec0a6826904120a3c5f9414d8d1657d202ac92101360e2c02a846b037a0bd202ac92100aa24f40a682cd0382576c35281dd07462f04250802f046606548c98aef09762af2250c02f127a053416681c10466576c35284a109820dc418b88d88983576c35284c515da12ee57188572ba1128655e839715962b3449d8ac084231e74996879a829b0e8c0ee81bb1242026c6018bc107160704aed89e30e221e740a682112bf6524a108c02f0376248404d8c03071608d4082916b00d232448c285310b4616da0a6c02f07161c441d181dd0376248404d8c031782070411982352bb60844630825906da087c10e828d029a04943d685b6890326f46a8446b8d160bd2176c2352be2424a144c58b20d6052a13fc93304f508462fa91fa84131d9c3b4801c83e717eca2241c5805e2f420c0c02f096e306a00ac161003e0ce400a8117028a0a2483c82ed015e060457441c182c2005414481c08387162ca4b41a380d249e20ccc3e12a0e1ddc282416b83322bba0a5c0f90b16007c0a285a302d6052c0e18561034613746588bbc8347040c07c801f028a168c0e1856102c2068c07c814b003e05142d181c30ac226cc08187270b1646cc2da86eb1d8e03fc7cd842d1eed070e00f814501f2040c2d1858b27d106be2608ac50e1a2b320d1c4c104fd06863ad8ec0832f35f470d80d31d8d05ae0b580f90b16007c0a291b30206168c89185b482d7040c00f814502961744393850b0e5613042a48ac48297040c07c801f028a168c2c584a0826706840d1410381f23cbc099817902064f5c1c789a70b16007c0a285a30eca46cc0b09425222a15dc271802d021212ec0a5892b090202dc4358c432c4a020403094130d221aec13c820908d60c6453b414b81f23cbc0998173071e269c2c5801f028a168c3b291b302c2509488a857709c612ec45994eb013a052c0cb816b09ad068e7ec8fd30eb2408a0d0c7070ea23f643af8fd482d7110c63d414b82c2007c0a280f90b4612ec797813302e605e445989a70eca0e3c2c591b3020653ac04e814b121a135c0b088490cca007c0a2858b23661294046844321b614b48f682790d2211ac1cb839515024d2c544414b82c2007c0a280f90b4612ec797813302e605e445989a70eca0e3c081858b29d602749eb941325be052c26b91b28297007c0a2858b2366058404684430d7614b48f682790d222a0453a906514e504ce00f814501f2168c2c58765236605844d39425222a15dc2718f2f09764f5c1c784a5029618cc45a8729121a199424088b302d621241488441057e04cc3a28211072205d40e181a1063222da0d0c1c515ba1cdc7648d8d01a638aa0a5c14b003e051407c85a309760e3c0d1890d134e162c00f814528c646ca0a5c0f9134e162c1c78161003e05148d981a3121a1204a75809d0b4612ec42488b30cca3cbc0a5817505fe1d94a12911501f600fc9eb84a50d66436c8fb81a109d20e440e181af0eb6071456e87371d9236d40698e3c838b55d436b88890f6623cc54c41af838a4e2c0d741c395ca55d457641a381f2052c9eb838f134e162c00f81450b461d948d98161284a44542bb84e3005a12eca0981a303e61d140e186d501fe152458c42bb8cda2b8a0f9c58b003e05148d985a309760ccc26b82fb0e7630720e1c6d501fe) (ReplayFast.packedGroup 6 0xab4264837701fe4b443f3904904c21e2a122c59d01fe0e0442b8711265256bc23784c927e221ac14d80791b9654d46aa87e1012e250426790308303419414740ff81522e0c3fa40f58aa600e2072c55701970e6c48940bf8b1202fa055c4991dd100e601c859503020e042d380ab01ca007c98493cf059a032c8d940e593ea02ac0c083810a9a2bd49d99335157e00e45948a9501fe025ca8e8244815700e42d380ff0f96168c17d403980722b840558af1069e2bca055c5a701560e041d98aaa81572bec2d38181261e02a407280f506962bc457e83a1265a0b042c184e927921db4ae8870d0aba4d7c0558b8e8abb4cd455f44e98b06130c98780a90702225c44f8837110626ec52b937f0aba41249958ad10e222d321a5caf10fee2aaa0d4c8e12bfd03d607a80e581ca1e5c0c0c03915c103d69a48afc81cb03fc76540bf8f2613449e34039817e00e41cb80ff152a2bcc9f59560817f00e41cb80ff152a2bccab085a1101a41249db839715e6168407280ff00722a54ab0880d20921e3c352834d15561cbc1d180bf01ea06040ee92ff06ce08ec84382fc83030e9c2d3828901ca03fc579834d15560e5c2d08039152a558440690490f1e1a9405f80f514ba528457889f514fa01e44fa8a7d0642169c2748afb09a200e454a80e5074e1cd42e38abf068e071c0d440f5874e169c14489f501ca4fcc53e809700f20c8468c83470e6a171a05fc39715e6168407280ff00722a54ab0880d20921e3c35285a709d22beca508af109a20d3455583a7051227d405f849b27e629f404b80791ae900e601c80e581ca2bf201cc181157e169c1d3803901ea171a0c0c5a7074e0a240728afd01fe0604555834d15e5060607f89f509d22bec1cb85cf101e41344c0960d15e1039607283a70b4e0a241b8837309d22bec07f85a727561e4c5bd8a19064a56c2072c4e915f6169c3c993ab10ea1624072838910b2305c3328af3072e03fc5788a9515ea116c25680ad2ac215fc1a540e58b4e4eac43a8af301fe0e5c1d385a7051228e41d688110f8608ccac68a0515a21a9407f8af1152a0604a4a84ad015a29f4a9380e490eb13a42d3801315f51af639a800289d31af45948a9501fe13a235ec39701fe1af411993bd28f11af649c85a681eb0dd407f80f513e9171e07f82950d7a03fc1cb8875210a162c1c382c1074e000c2d18af5024613742e34875864a27d2369c96b0eb61d44813453d8cda130c36944e9a13e2bca23dc21304650c3e1878bc4863715b42da41e983d20c8418d86d083d313a418b853c83032bcc5558af111162a5207cd2dd2cc503d62cf8735064a249201cd3f7007102560c080f502ea289c04a8f2f08f6237407c90d725da07a48a7418181ea289c04a84ff05ca01ac46e80f92ad630fc377877b0302465a07cc33b067203e207ac0f506be15a4172806b2b29148e1cb887481eb13fc51380f508ae025428e852308b226648fc82e500d6434c92d499989fe289c07a845905ca01ac51b91eb21aa083c172806b027a44646e1964b07162664791949281eb289c27f80f521b2268a2ebc3ef2d260fb207ad0d905ca01ac51b91eb041e02548db90d3027a03d400b85a7265a0d0490d85d6946f289c04a84ff05ca01acac7862f0c5a268c07ac13d01ea149c2d185a6944f08540bb809702ee441427f8c4f115d287e3938c86812b411404a47cb8e8e4dac764409585ca1d1c04a84ff0f96115c9b580ff1d911f2e1728177042a1f5c3e5409589fe0b9420889a3042a0252402c08f012e018c227480186fe56d494085f5143d1e2e147933d10ad166e5a78161003e41e40a280af0972166a0e8c73703a11cee39b839b060e0a0c824880104c620143c582d510ae08bc9f3430d86fa2e8a167c793185d07b63cc82ce837f1dec186829b03da08ccb3488cd046659a439d86d50d661a3462187072a2a06fa0f6c77b0536289c9fa816127ea052c3ca87bd03da0262519c0c91bea28be5178856944f0a6c513877a945f03041474a27ac1e272a4a7c72711263c6a186c30d129d0296052836c929f0524151878722fa0c2c0d8908288d716dc02586fd111611aa186c77b061a1e5414d430d85360c343bd47f5815a1f82186c94f1bee0e0c99796690b3a0ab43c387e110ae08c4056837727aa4c647978283060a199438380fb27a1051e2b18565061a052c4eb8147022e1fd40858a2714532b1c5744a278b2a1e92463c32d118d0c362c8873b22fa06c41864a2397fe102a50fd44907a1286e1108650942704a456a4a0f8b8a5a72501ca5923a908f613a823d04f127fe36f879a93fb3e5c3658f988ce319c44fe8b3116bd27f63358669165519c65838b2f0ce22dd2450c3a31141275e83c814a900f275c40349f78c2a48ea4eac7271d9e27547e749d78bb20114a1449d5832a2f2a4e9c9d31cee056c6ab49d382ba05c469549d193a23a340ad8d8493a305740b88d3281e725840799370906b0c2c18b883490eb0dcc43a83ac93974fd40a548a389e6228a4e4c70f1f4526f63268a1b0ca126a6747815b1b0d268e4d184350866106c6d049a3945210e42118ff69343353c0ad8e6e930f3b4c0b88d4e92eb05bc0ab8e9292e715949574971864a2fd2494cb9b12510b161628287068925be18491a9146d221e4438fc692d3144c28a8ea68b0316044b849558c06)))) (q (q (ReplayFast.packedGroup 6 0x22362d185b90b6a110ca8f48838b0a508243fc5a3253e10fc4b9852889ef161427b48359fe2105480148159f3a10847c345678b4625cc46f893e8637159c18d48099b8a14546e847cb8c7218d4544478f8a2a144c754478d9ee210547bf477588423db23b8c2890ec70cfc31dc331065a052a2bfc59f0e6a24921c2cf39082a3cda19fc385067e1556919845e867f15fc19f43858afe15540bc833f27ea0e140a3818e8aff0cdc2cd92990afe0cdc0bc94711e5e253a2bfc3370b3613222aac17902170e9c4eb857f003e41ac91980030aca158c22f810b14511046208863a898b10442aa43d788220f5a1eec41107b90f6620883d887b710441ed43ff88220ffa1fcc41107f10fee20883fa885f10442624039885e00e2218c431007110b6216803880fb01f401c407780ee00e225ec4bd007112c625880388a93152401c44c7898e00e2215c42b007110a62148038886b10d401c45418a8200e229fc53f007114d629a80388847108c01c4421884200e220fc41f0071106e20d80388833106401c4415882a00e2209c413007110e621c8038886f10dc01c4433886600e231cc639007119e64b486788e771f2c7b046b3a1be1aca1b9c37310291c5e47089a08e2708d4533470d899e24d217dd49905f503ce2d180f28b1f05243ba457f874e052a2adc58f0e2d154e226870c80a7014c4fb41f38c4607ca2a5c51f16c515162fc88b686e30dc445243178d2e1512185c321062e0c2c59b4309861225bc504453d8b16381c01b9068884f493cb328458860317e450e42d7a03a37aa16ac427007107ae41a830082072ca411940f78f1e26a2065c54b007102ce15687870196166c2ce83770abe02ca065c7a30f3e1b1c2bf40b38f0e0ab418382830ff2225c06580b30ab61eac14d8103071e165ca38818f103a03ecae140cb8b420a3a059c8970f0e0ab4183828307361cdc404878d045e22ac40182d5039e032c43580b30ed64cdc3cf9471103902ce117888d10fe1e1c15683070e6e06fc14d86c70eca1e8c1c1859b0b3a08c442b83a104ee1a941b6853d2a7e03dc3f0803903d64d9c3b1846f0c66023405941eb8e0e1c4cab8881c81971e1c39b839b060e0a0c3c688ab10060b540e782d70ff205242ab80cb113a06fc38986c70aa620743d1803903d61f84147810d129a0e84adc455f87361cdc82495170e75155e39b876b0e1e0de43cf80cb0aae157c3b8873b112d219e28a85131d11217e2268a1a8f63403474e852d0a2e000c10182cc8edb3a0c28b8f868e7b08d41bf83a106d919e674d85172009169642f8576895f11542ae84cd2511096e12d8a74878f1aa45b0407b80f600e21d7c233078e134450089f90d5208cc1e384cd007212941d78867115a220ca9e43c78b4a162c119876d078e0ebc01c89f9095e2d4a2d2c3af028a1cf416483c70e8e27e425b8f92878f0e041e3880b076628021e3c3af04662ca42c58a0113f227ac48483c713da26bc0a243af84662ca41d789ea8aa318dc1cc43af875e27e411985510cf21ec431b84b7073242bc56c89f10e5e07942d247b18aa20ebc4fc86a90d8e27a495a80c910161b0472187971c761ec22a8c9ef075e27e43548233165215444f4893d13e11ec649e8a468aa31b1c1c081f7035a4fc45f592831e310ebe4fc8a0104662ca42c58909078e202c0a287b1142a0ebc51244cb88ee43c225dc4cb0975117e2ce845f066e0f043f0829b2b264f7c42b445f822e525c1e0814705361f842ce82ff0aa10946653873f217e094422f8c0291d324e42d946cd9d22056c6c44485a32e1b344fe420fa21e46ca0edd0d9087618bc4748bf9008e076c489820f12e21214037809b0176176c8a64971846600548d346cda32e1b343678fa092d738546bb80d51f1524e6317806f0b4642e2107c1db041e011c31788e921b210ec13e8c1912721d846bb495584aa1a7249cc62f11d2436421d89391c26034c15749398c5e23a486c843b01be0aba489d0d90876076c107862f11d22554489893912d609f249cc91303b6083c31788e912e234bc0ab893892e3056c740496b80163232489d0d9087618bc474891302de0aba489c17112aa05bc4894955a1b210ec31788e917f1244e0ed820f0c5e23a4646815d122524e60ed820f0c5e23a46a24913801634a2487d55313090f3e0c28c8d046505a61e7815d02d11d7601c8527216e1d7223dc17d08f523860b681571a7518d631a80388e2f1c5ca5648db937a11623c7c1710f1d21d6111920d05f120de320822c88b328d422c80388f973d7c3668f648f1f057469a478ba13225541f7476d899a46ca390c10521da4b7423a90f0843f087c328470d84422562359d045245e09d21fbc3f70071171e2e384088b9f1b7c93c855c8b8f49e4a6890b88b4f1cd47b4457f8ed606fa188c57f064e0c8c1888a3e8aff25c46ad43018d660c0436a455d88ae268c01c445388a6267c01c44e98eba00e21e0c76b0aba06fc36393f503621d948bf8f2f09d20e841e082a720e60602274c1b11e5e1dac0df86c702561d94808857f076a0a9c274457f8712236c3b581bf0d8e04ac1e083630302548c23783150f0d15769fa81b1262645fa274c2b704810d2e051872085f720840a54181a66a20740c08857074242842a6886a830306042ce4245a62624f41c084c905f6091448742fb8b3a) (ReplayFast.packedGroup 6 0x3c4c30984b71e321b7c3bd42cf859e5122318c3f50c06109427584c5109a44f41ff860f0c26186c78a8f191e06111c1679212884b1be42128c1e8a9f05d47878f1d0eaa3c540cec447076505d61fa8149033a3c7428991f310561d644288f0d028a131429684f302ea39620cec3f500e60f5422a861f08a20674269802900a2052441c83d903ee191c297807f1e361edc3dd86f9227a214400e854f104a0ffc2628f030c2613ac78c87890e52197c1c491ed2301153e28885150e9239d419982f10efd0f661fa807307aa115430f920f0c9a3c6c27891d7103e21442a7419d87ea01cc1ea8455005201440a483d91032207c411913d10a21efc8f9807f1e3a07dc30f819d0c9a441c78d84f10a9f13143af85110a2a3c34a6a852385d239d20cec3f500e60f5422a913d23e63c7430f81f708a2014437086e71e323c5c30985eb0caa0ffc28885151cea435c781819d03fe240478686f722010f661fa807307aa11548eb8f1b08a205241ec81f706ae0f6a212c3c10e510f6e2fb864d241e173478e851323e620ac42884c509d6504c1e0872287b3475c78d83f500e60f5422a8451005201440a4807f0f6e44f48f98f1d084a136478f846507b60f642f584eb23b63c5a212c6e10dce3c6478b86130bd60ffc29b83dc874f00a42f289a504661ee423283a682bf057c7564353a3a63c0a0afc0d901a6057c0a98dcb06a6380a1dec4cd04650eee9488f19092e10721d9c3791e250e9e5f883da873b036c6e5437981be3ab21b9c00507e10d5e3758f1e86a739640058e7482ab055446c8d4f02b239ba1a6c65b0a2a221a18ecd4502b639a218acec902da055c69e43138f1e1ec2167c215042e1572125c4d3059d08be4028458841b01f403d859883db162c47340e38152038cb2d87c081cb07b454d81d115ce20740728b1b2756083458c40e583a22b9c0f68a9b103a02fc1bf93b315ae1cdc3b5822f07663b544ee8ab1066a27ec56281af06f20394212422f83da2a6c05f822f002a27ea117cb1903a22b9c0f68a9b017e0dfc9d98ad70626074457381ed1536207405f876b06fe4ecc56b932d04962ca407d8ab116024ad42c18ac5035e4e620f6c1ed045e2c6c18a8b19132e2c2a18ac22f03a22b9c05f881d0f323b5419a891d035e3ec2117c1d115ce207447e86650f2e0e0c05f831507762c644be8ad683db0744573881d15620e840f69379163507b60e88ae7156220740f68909163107b63b581d115ce2ac41d080bf103a4cb49878381007a02a43da9043214624740d78125197645bc11790e483a30c744fd81d1064a0c840f683b086430d4c190834d16010d4e40e83211602004c58d837503a20c744fd9479101a4124a428b15064a02fc5858a05208e16843528ad7277e0e8c0ee93f313821cbc5c683670476300c17e434d903a004c58d81d106990c8640e8397063a27ec192858b03a202fca3c9485101e204458a904d0f860c8458d85230b0626243d58a9b0cca2b146ed80a9128e01ec25e80e886430744510881c863b0e9c144881c83a30e9c40e8195051227ea05fc353063a2c0405f8b1b15060744573881d051227ec0ca80790642528454d838b06ae08d46298c651add0d5e40e81d115ce0a244fd8195017e2c6c1a6cab1069a2c2a1a9c1d1103a0a241ab8073017e2c6c18e8b010b06074457389fb032a537cb1681af10220e1c3e1955500c2017413c835286af074457380bf16360dd4541881d0d4a0a244fd8195064228145854353956252d4585431d863a0744573881d051227ec0ca9485162a168c2b040bf863a07445738a83103a4eac54d832306a62c0405f837316290d4e40e831d27562a6c0568a8303a22b9c191828913f6065403c9485116e2c5425282ce863b0744573881d051227ec541866703db0d5c40641d1950620740e88a9b03da2c6c1018797063a2c6499692eb013253fc2a78ac4863b0c5454d41ed83a22a6c0f68b19103a2c2c8328909156107b60e88a9b06f62a0c0f689fb00f2207431b904f16020c742a18b151286025c6bb431d8d8e07b44fd881d0ca2250c2a18b1483a32a0c40e81d1163218dc1068b1b063a2ac41d08235214a4cb45948b010b0619a4261937b035e206c1588cb3177e32d218ec1d11632083458d824b903a4c3c59480a90c622c02106c81d0b1223f43cb94730cca4dcc5808ab10fee02a441041d1903a1e641bf8a8306a60ecc1cf81d083db2a0c40e824b16321e640f69373129e074655881d115ad07b6541881d04962c640f6863900fa1e6454d831527b62c6c40e8ac5035a0c7410687e517aa1fec0d79513279a2c04054858705f50c56b3495af16022ac44458b0a8497207454186c70c6e0c5454d839d27b62b140d6824b1636162410188fd077a4f3ca0995bd15ae49f439b8f30873b20743cb8b1b04964fdc5624315950618dc363881d062a1e5c4008ab1073a15445854801a0da06bc39388011f350c565419373129e0c54558497dab462c2a18ac31515ad0d5e8248356895712ac65b49718bf249824b7c4cd224d25a62da86e30b651c7637c871c929f0dfc984494d909610ba49fc52d088624fa49ac5b911ca11242b59276924b110c21f92b092271e5c9b048e18ee205e4996876291bf2f7499248b792fa0ec2452c8a51dca105476e48a5884210b476c4897a64a15945ee93211259)) (q (ReplayFast.packedGroup 6 0x7c0248f1302ee3c4422781b701fa3c6424b83f9104e2fc415483b31e361d442f48f1d1e3e245478b43b385523c440bb8049089e06dc00f8f1301fa3c6424b83f910562144414884b1d5a3c3c2fb83b31e1a0bb41ff86c70d96441c78f8f170b9a172c3bb869913221c8c4e182cc87ff01247898177085e11a444889411b950ece2fb801f02ee05bc3ac84c51e3a3c7c27586f9241e1c8c3c9842485533c440bb8049089e06dc00f8f1301fa3c6424b83f910562144756808d0a32191c786816f0eb21d7c11984c51e3a3c6c27581451286109207ec1770092113c75680fd011a14643238f0d02de1d643af82331e3a3c6c78f86f90e3a0aa432e96072a0e1c8a07ecf1102ee012422781b71e1e007c78992811e2e03f478d875f0ea217a47868f1d1032477489e8f0300b60ffa07ec04902ee03f422741b78c2e184c30d8f1d1e323c0c10c91dd1e1a1d7c78d80fda4263c7a024c177089a3c5432f817705da01242668233036e396401b88af1e0603f427a81f70eae0eca07ec1b71cb205dc2268f1501fa1d6c3aa8f1f1e363c748c082b71e321d4c3648f16836f05dc1768049099a06dc11940fd82ee0bb402484cd046603f41d3ce59036f058c75640fd82ee110c78883a705920bb42268f150c1e00dc4578f0300b60ffc41787e30c6e474a024c17705da012411980fd03ee085478181b709eb05dc2218f1100b6113478a84491e1e1794307841124c621bc72c86c3227a474c1ff82c902521444a368e7481fb05dc17680490466113478a80fd0eaa3c7417483b39cea055c75640fd82ee0bb40248233089a3c543ad83431e3606c415b81631cb101260bb8465089a3c542248f0f08863c4402481f7042a3c0c00f85e50eaa3c7402d860f07fe209c4178bf10fc60f5c40b91d30eb613ac72c82c91e360adcade404988ca05dc2268f1508863c4430780fd103244f402483a707fe016402d8e7505ca3c0a1d3c5130a2a148c78e404982ee110c78880490a2214545b98e74809305dc2268f1508863c4430784491e1e05141ff80490a1e3964ac3887d1d5903f60bb844d1e2a112478785e507ae205c27584f11cb23c6c15b80fc82ef05dc78884211e2a106c789835702ee3c4420d8f1308423c5478f83a70aa63c321d3c1771e22108478a84151e1e17e485b87591e390d4e0b78eac85e3168c8784177881618843158f150eaa3c720a1c5c10815007e288853f0a86007c78a83a70eaa1d6c3b08f1d1e363c340a1817705db02344704177a1363c0c938823308ca1334789925f198a3c4402d83ba8287144400f8f150eaa3c743b08f0d074e150c29f853705e2204c11983e10b1a050c73a85151e2218ac22187de8287017c174814321f2263200fc5430a7e14dc2888177076611142258f110a26145478e8e750c3e007c40982330b1a196c786875f1e3649c417641778a7e144427a860d02ee39d428a8f11088a153c6aa41778c3e0d4c6aa808d02ee05cc225844d1e1a25cc2dc875f24ee3c6c3c48793220d13d628885e10a7e150c11984cd1e26144427a8e750a2a3c442228d5501aa26ac70144f58a2213d478d875f23fe3c3227ac51124b90ece1d385430a7e14dc28884f5102608cc1f0858d0c1a187c1d98e750cb63c343af925d1e350ece1d3853f1aaa145478884410765196e88182e92bca1412306c5110bc33c7493685131cea316c78844f5874e3554288854e874f35542a1853f0a6e144478a87550eb61d8478e8f1b1e1a426c781822725f2013c178823314160e9c1f08f0e873b2fbc97c42f185e239d428a8f110c563c54288875b1e3e1d8478d92711e1a43ac84d8f1905920ccc1968f030c1a23843a9805725f23c5c0ec85e10d921b0c437841085e33c541ce82f10c563c440ba8d55011a238432f439da442108478842f18a220bc2176c5151cea144417682f19e2a1d6c3b08f1b22063c32176c2331e32112c2268f13092e0bb45a5894924ea1b9430f851124fa0bc46aa8445089a497c0468f110a2a26b473a42f183ee187c28884f51e2214540ba8e7502be08cc1788f0f088e121c1ce8f1285e300a4028852f00fe3c6c3db86f90d860bc43a444f580e63c6430f843d0882411491790b9081e3c3c7898f030446380c13c80491cea126c27a826502b628aa2a7c1751e223ab42a788f11e1d153e0ba8f110072110432d44f5829207dc199852f21d63c6a1a9c175081e3c420bac4230a9e0d4c0fb81750a22145473a90d71e0607fc91b8f0c82eb0d4c0fb854f02ea3c3c1fa807309ea19a478a855d25f21d6c26690d714863c6a334c1750ccf0674787435382ea3c3c1a98f1b0766111c3ad8f148cb7037c789435382ea3c3c32d83530a9e01cc91681828cb757a41a9c54f02ea3c3c02883f500e605241d984471e2a196c3078353095e3964012807f0f6e1b0c89e82f1239e0ffa1a9c3b302ea3c3c22392851e290bc616482f106a5196e78a865b0cbf1d84786465b89ea145473a8511246e153a27ac54f02ea3c3c0288073029213d47868639088e1d8478a46399e3e0fd4789855d0bf20fec4158851098a1d7c27584251e350fee1ff83fb0c26186c24c8f191e06380c36f924889eb3c7c0a4805102ea3c3c2a786311e3618e427a8e591d5a037c06c80d31e26372c701847f2c2a166c08b814a8c7313143ad884d1e2a44f422383ff07f6) (q (ReplayFast.packedGroup 6 0x13749b8834b0aed00a61e0814720d50096011819b004a00a40fb8221042e014402c805b084600e47c3804d1e723db42fb861925b24bd47c48dd11f061bac82d85cb00fe3e0462585ed0056195442387d30e661e9a02dc0510a9235846b98d7f12161d446b88d811afa17e496c92f50dd6416c6888d7b0b96016c6bc807f88fa489a02dc61b00b6066c2f6802b0caa1f4c36189010e66076202cc0510046066c30f890700b235846b98d7900b6186c20a85ed1ae24b6497a8d111af600ac32a87d30d8624040ec86f705921d1202cc61f084600e47b68b810dd63e22028c0511aea108c7be4051883610d46b940298052238404b4029805210d42118f7d12b23e22014cd73083600a2026cf850ea23e1a012c621004a47a4205804d086a00e47b789591ef501366b882d5005335d44ac8d80804b188401181f70442085c0128d61005235c416a80330be635d49648d17009a192c2e185f50bee35e46be804f22be35ea027c19b0c2a014c32a87dd0fc616fc94b404d84421bac6c04029a3be1b1c0148d75009a41d46bc92cd1a2e013c6bd89711b01013e24d861500a6099435a404d805218841638dc28053477c96c92c925ea1b9c6888d171af635e401587db00a5009610b8435007200940148f371e761bac8ef402983ee009401c84350046066c0148f6f2592383c02680cd1b9d013631086eb20b63ddc3a88f790c9617d47b985c52592085c2a480f50a7e013402782330af629ac23b851b10c1013e70781f706720ccc8588f7504f2185402982650caa1f8c2df8ba0809b148431086eb0c96171482d82c12cee0134119833b06661d248fb85d90ba9013616084cb2cc900a601180270c42066c8ef85f912e21b1c37586e51f1e3e3430a86550bda00a402083ef08ca4b3470980530fba21dc3ea88690ce606d437b876b0e120a543928f908053374c06682c71c25009601c84351ef63e5496c92c91bba033470f402380b2355400f8439086a108c01c8f151e263c44787862106ae2e0200fc02300b235540af801e804701646aa804d009e014473a8f031e22008c78684ff1e2a1d5404a402380b235540278f0300a23c44317804d1cea1d7c3ac8f1b22123c7200fc0591aaa008c78a866700b23554014807f004a037c78e87511e363c7c3ac8f0d00463c5400f80591aaa11043758f11288e0f6c78181f71049009606f8f1d00463c5400f80591aaa009427584c5109a44f48f980ea804b008c78a802501d73c44220807f9e2601641bc8d54804b037c78e87511e363c7c0118f15003e01646aa83f502ea47cc119882f099a1efc789845107ca00940fb92131e32125c4a18a62804b037c78e87511e361d64786801f00b2355403f80251cb2051415b91710a59037e0118f15003e01646aa80df025a3c440ba823301fa192432184cf01d628342cc84511e1a092c1f0875f183e3c6a07ec0591aaa008c78a819d00b235540968f1102ea08cc06f80231e2a007c7878451005214bc1ec84cd00fe3c6c32384250f7613ac07e412d81be008c78a861f003e01646aa8839087a3c3c014852f00fe3c6c3dd85f70df2214400e84c509d613cc3c484250e5239642c48389056e497490d8525049647dc43a866123d9037e0118f150c3e01646aa883903ee03ac786875f03fe3c6c78f8f030bee1be4907801d025a10f490b92c701be0bbc17589330f26454c91c86b316ae0ae4441412d80463c540fb80eb1e1a3c7c3af8f1b241e1bac78992131e320c8c00f80591aaa3c4409681750c72125c3cc8a4c81d73c7c02c8d5501d63c440ba823308ca008c78a801f025a17e4223920d1e261b1c36f83fb1e3220a424b894c825b3c4402c8d551e1e114437583d881d7008c78a801f00b2355421e8f0f01d63c6c8eb84f1103e03f642884c481d7008c78a843d241e037c075878904964972075d20f0b0a4974a10824b056e2d5a06fc0231e2a187c37c85f7003a01646aa843d1e1e00a42208f13003e109427584c5109e2fc41ee85eb01be3c5c0d8867b16ad008e02c86330ec21d547868f1d02ee03f43ad8f1b0eaa3c743b08f0d02ee097c73a8f1f003e01646aa80eb08763c3c0db89a51cb21ee415b8bf10ea63ab478b80231b960514069840322d6380a075c75b1e361d5478e87611e1a05dc12f8e750c561be4319801f00b2355422c91e51cb20094075807f0f6e1f3490e812c82ef1d5478e875b1e361d8478686331e3e007c02c8d551e2211542ae8175077a18c207ec1f70739030627f83ce812b103c78e405980b20e9c04a81770182112c78a875b0eaa3c6c9168f1c812b01641a98f0c80b305dc060844b1e2a197c02c8e7502ee030421f8f1108963c540248f1305da02541198f0308ca016c1dd875b1e361d5478e82e9230101660bb80c1087e3c442258f150c1e00ec00f80491e26325402c92ab0eb63c7c4158f1b10a213143b0875509d63c3478e91db2cbe48b478b84651cb21b3c20e84ed09de1252060c01f00923c4c0bb8f0f01fa111478a8f1f0ec217943ad87551e1a3c6c78e82ed04be477473a8f030c22015c0db8e59006e0adc3a98f1708ce1b3c15481f7082221c4437887317e21b0c42583d703ae10bc275826101820494af58e02855305dc07e84451e2a1d6c78d87551e3a1d84786801f1e1e097c73a81b71cb20bb4031850e836f054445140fd9e1e) (ReplayFast.packedGroup 6 0x315c0aa80530fba1f541ab837f00920de418c81b5006650021bfc1cf0696191432385c118650d5e2058c7e82ab0d5c20592d303060552133c6450c8e099c26d43579f0610547ba42678c8e19141a581cf06ae03242fb820304cd05560aa880a84cf0d2c2fd85f90bea17dc32286470c661704111840b06e2248c3b9838107724ecc1b18391173209641cc82670cd62a62051c0a301361242027c5c10c8e013c16385f900ef3e2420a8f7a809f191c32290590bea17dc1a585fb0bf2177c0fb83891c5a013c6de8dbf1b7636741bf8d5e809f01dc0698f011dfe3bf40278eb0871341642fa85f70bf617e42ef80491c3e3e9c7bd8fb11f5a0dfe019804e86f70dec6cc84151b490dee21180391fc10de67ad84151eb90dc670784151c210dbe82c879d121a0d64846435787420ee482c908c86a71524072430f861e364c2118fda869717ec3238024869312ec6bc4339a3ee4d0a187cd7508323df2183c5af07910c166a584191dc50bb6322864705da0c1425e8b06860b17d42fc84a50c8a0bb43bd8587199216ca17acd47083e3b62176c647098d0bae24d84971bf10b1650e8501049f1704127800f21c10aee162834685570aec155842b0852362215dcfb71b0e10c47e542ab9b0610dc7dc42a981ca29ec5428c7515150a9673d8d3703f639fa151c2a3084210e46d142a39b66108c7ff42a18542365c2168db2854300e421c8fee853f2a4c15d8aec814b02942bb429d853a368c20a8d96853b00e42118fde850b3c4ca8580331b250a06338826684e30d0448b86a7130d093e2e183e908c507be0f78fed086a36720f7c2d5007236c20d5cee1007235420a8c5630aca05420bac4191b1d05468bc8526809b0f04621870727aa013442b81510f2a052c8bf82a31d860f0401f80230bda1dac36381bf05fe052c8bf896703ba3acc0fb8f2f01f60b2415583b1072e203482482ad10d60dc4b0c828513b219540ba415183de01343bd83c104e20ab2026cc43071e1dac02686c7037e269c0578857017323ac30282f4809b231442b877b046a2d449ea838f188602d405783c1009a05844bf8233055a1f8405c831f02a102e639787350e6e1ff43c3832f0172300c17c415190ae08d438383c1055a1d94363812b03de1cf4026825905020a3c0d585a1214e22a445588ad0ff6200c3d782a1053a24c40a8834913621e1a118d0db03a9045e1c083a10f0e4cbc08b886b0aae0ab499a8262822f428405940ff8b3a08c407f877b048a1e1c0df837b022e21b493f87e0822f03ec12782ad022e4cd4141c86b04c71534072424f8506098c387830725f503fe2ce823101fe0e040c082ad06ee09c4332824f0fce1fb444f829f0536269c025826327661e1a14fc181055a276c2ce42718b3a09c414f80ff1bae19ac4d3829a84e31674154829b0cd627242ce82a9053619ac1bb87070ede227c3f682a501524f6413842a597060a92154c59d07060a3c832916510ad0a962ce87e10fea19b43fb8270853f012c14a859d0d8e04ac1da832f0afa0cec435832f0f0e1b1c09583b706ee0a7c38388c2853f31a414d866b139109c670288568097167414a846f2356012a132c39b07820ab4182828306ee157c3fc829f0e0e310c332853284bf3dec7c484191b01095e99a89ee849713341f084e1089e1164031808b016e006489380a306dd07fe1d7886a83d7117443d41e98df257ca0ecc235074609c445d41d5874208d41bf919907a256845c6909304ae0a9448f41b7a66a0d020cec78d085a1dd20bbc359240904ee00a84d482170bfc75c404b835a008a00ac04b002a134c267810b0276166c1c093f10992008a09dc10b070204ec3e280988277042c3718795021a06743e3410b8d8e4c4c0df810d02ee04ea025c4d3099e0a8c02581950466052c08b810a8097005426981b1099e052c11981e912cd00a6014814a802b07ac00a84d3099e076412582ff03fe20cc26984cf002a07ac0ec82ff03fe1924025824b0466065412f826504c207dc36382c903ba0a6c1d881d5101e17440db86d883ab0ec47cf8f452942203c30881d50dae4134361912d10de19bc208426584ca0aa425094a110850aa61d488110f860aa441e867509810aa61d4880d0fe608c4a508d69107509962e886d90d16218c2c18c7c84bf0434363876b04be06fa025c4a50d8e16dc37e804b0da202b422d84a9037e1cac235825f87464f5436e891a8497117c0a541d983d6005426984cf0d8e0bfc0ec81bf0ed61e940ff814b04660d0460941ff88be23320ecc6e303d6005426784d303b20e8c45c41eb927a005426784d30d8e15e40df419ba42a482200ac01506fe07641d0819b0dc60efa0ecc4d3099e043200ac4d3002a076426781ff22fe07ac76586e32bb507fe269805883d708cc8bf81eb2105005600a88cc83d707ac41883050da107660648a2f00b2075e8bf8df4827704341d0857921764314acf813a836f4134b06419d87421e040cdc38107420f4411a95a102f62d44374927a82ef1b8c3de4175940a0a3a0afc3a3046a531a0a3c7910a2e144c74c412d825a145c2898dec825b38d428a8df081fb0c2407e8b43060a2ce207ed1a9061d03ae6db842d1b39037e6db84211b4d03366a484151a8d025687b95631c4d01fe5cc813280b757b40994059802a15540a5404d871a1ddc38c402b8b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x162c02593dd065e2a2c5408543059a251c4a18a89136e29fa0cfc09b018a002c4ae41558a86051207dc16d00e605c418e409983820cc48fa404d8a5a0a640a2404b870200bc3b583bf073e012c09586c7037d012e01781ed07020efc1d0839f013253fc02685970f063cbca0f89a708da16e42d193ef028a0504ace87470096102414c404d805e4f542cb819f1bee1a5c341930f02c223fc0aa809926f253fc1cf846d122616e42d181450282012e1a187470532110c2208f04805f00bc147804b046a1d9439e879704c2013434b83a10f2a3cbc4d387b501de2ba426c81d50462531c034861d0ab9012e3cb828f04c201341d082251e5e03ec1c089a70f2e0a3c3ca877b078221ac156859d00961c441328786851f032401740b3a65202ca00cc1bb03be0062017c7970f2a1dec1e08381005e09841d0804d0cca0bec01f802307720a3c26495a3065e1e1a17dd19928822fb2112c79707821e5499482250d26166c2be42258f2a1e5c2cb87b528e20bec19d8f2329961d8c46d402f8f2e1e543bd8a2f005e574a086c319021a1a340268261146504361c7876b0d8e06fc4d38597116653ac04e810d04c2013434383a313ca0894134870a8173269c2cb838f165202bc196868f01720432196c5970f46067a15fcb8324fe215405880ed22e2006409a81c084a71394496415182a2094c15f879d010204dc0c1893f011a4a3490142bf86621e72129c79b02a304ac2dc8081025604dc0a88441125a159499241518d8204ac0648081026e223446f8183057e0b9c37983fd14e9047621c84331ae9046e6bb84351f15020609b815106f2020408d84db0dd612fc18c8d4308723b0208dc137065a32a4040837902a20474653852d0e82094c26e93710ac614242829439065a135426d83e90dc6007411f92cf02360d9c1b1967a84a70204994828281030de40a8811d026e168c2d78253065a32a49b8892d27ee1394182814b05f625ec2d584d7066602dc04087cb035e20d21a5c3c716d50cce328833300920d2a1bcc3790f5a589c18c8eca86f307b4b13828286ab10e401c8ff282a305442dc811d06aa0a0c0a89626869706ac381864a82a3054409b834b0a5a0de42ae8741023a13749b885630a0a17e415f864e82a304dc1a5837903060cc40a891b305050dfe21a841b05aa36421bdcfbf0a8a3ed21bcc379073e0cb43da437986f2272c3cf4379826e159a1a5c13704a632a4196c33311c1094e09b863b030506ae3288049216d047608e8253279e0d2c0d54253851204720d5c11d27ee1c9a08ec13706ae06ac08e825305fe3ae4196817d0a060dc2129c35728e206aa08ec357035604dc18c833104a6480c1c186a321b204721abc1b126260c620d5c1ab0e4e4b7ca09877705061e543bd84db20b61aec242432d86661d8a0d5c137065a0d5c19883330ee20a0c18c817d0a0606aa1b8cd4300723aea1abc32d06ae04ac141839f126e32b43934357865a04dc1ab90d90a5a4dc439f87410ac604741b8838302170c640854357865a04dc4ad82f90e7e1d041ab93710ac60dc408ec73f023a385c4c8819c86e3305c112812a86af04dc6548182865b1eb41b8832d06ae1c9a1b8d1f5026e225a1b7ce9f0a2e403a1abc58926490d2e8da85a3026e0cc4b3991c1030618ac481431980b2052c8bf430b8f3e35420bacfc902ea3eea182c797051105869fb8160835b06b401142ed8b3e0e5c81d93be850701640a5828280b3233402c8028814b02942d241b986fa0cd482181b92c9a470c8c64181ab521aa485640bf80524fdc05f4029878206c499a818105da231c22f859b2b160a6c01488890b020742176c181017f4cd4119854d017d06060d8923322fe2ca40c041ad8b321b540d688648533219c3b64285802a136207ec30b01f9099e23a80450a0258ca0e7c16f02da35ba0aac60112a9033637084d680a71944325804985da17e4323804900a6086486c830e81470c1476d40538c8a42cc2fd82ed00923c4c1a585f90bee191c2e085df03ee033420582c725a60a140518155039e014c7128e37182a37ba0e7c0391acd014e02980391b5905567a68fe900a638ba051c7dd0faa06d405187dd0faa06d40aa80391b0d055614c8daf1c72034c77940cd85da17e432380c79ede10547be40a39fd63eda027c0f51015012605180490c8e191426b846509b60d2c2fd85f90bee17042ef804f0432102c1c2404f83ee031c02796650bb203346b28d6d09e20392066c0391c16034c75b404f819a013c70580d31ac9031e0fb90d9009e35c42118f6c8147170432382c70bf2028c7b686470bee17e42e082c701460d2c063837b08460c62063c0490bf2086479b40a38b82191c16380490c8a135c232834b0bf617e42fb85df03ee105402782191e8e1d7c7a8404f807205541bd40498c8a191c1a585f90bee17040fb804f04ce012416380a31f0a10547bb40a38bea17e426b84db0b0e028c0e785f706ae01741b780c686af170416384d70bf617e41ab803908461d7c7da43578b820b1c23285df02aa0c663af8d8282ab10542788d5907be3612066c0cd0072108c76c40498c8e0d2c2fc85f70b82012470d815508160dc20aac15500721d7c71041558ebe3462024c6450bee17d432384db009e012413381cf06dd012613386450c8e0d2c2fd85f90bee17042ef81f71c52) (ReplayFast.packedGroup 6 0x168c201805d022f302c51d8b0280ab00a40158161001a00641a0891712fe08cc3b2858b00aa168c201805d181628ecafe405d8052168c3b2858b0d2a13742ad94210aee007423081a480ab00a40b08141016500ae0148161001a00641a0891712fe4eac015805d0522015202ec029005605841a089172756188402ac4d7055500ae014838b078a04843c5400d8052015454e8161001a24844a995fd00522a740dd89212bb625fc1c593ab0eca08d41d189e500561acc83b82f9024e0f0c01493ab0716162c02e9487022e06440c784d704aa12bc6214127843a187446841178052114c22b878a801b0154a12802902c20034797805580520e2c2c58055031d043622a84e8821709dc0d18274821303ec059816f024d03ce867802880ab015401480f3016a433a083c235270a424a07fc95f005100ae01485a3005503ce0148161001b00641a3800c81670c7407d967c801b00a41c5858b032202bc11a83a313ca058413b8275001a0be41798369051a0764344806901e6490200cc029071608d499683a1121242945949379003224f405995d9216647ec6618258816700a4484838b07424de45948235003224f43f5930f016a02bc8528161075e4cb445781e505be151c0d280a9835e4d44649401980520e849bc930f016a02bc852932d02c20e2c11a8343015202cc457871500320694872891d035e318a059c02916524cb40b083af261e2fb41e88bf702aa00a40b0858b0b46278c2bb819f05810196011806513c10266645927c80cb07e41028d6080b3089c81b855c807f211481b94c30ab900a60148857005200fc13580fe8053016401f83a1005244645c6838122ca02640cd916b00ca017443580251a86055c6964099807e0094025947106760cc44498727067e35f202cc03f0f7a0e8401480b3021200fc3de83a100520e048b2805905b22fb40bd834280b3042401f804b0536091408b403f82120a0c0a58059063200fc04c810b0682041c02e810d0b92546a086c03f020e01740a5810c820f026401f810b042a052c02c83410506041c8b580e1021b28bc0eb40e18b2205dc98880e1031d041e084814b007e0a0c05c8091002a16444d390350e96438c14d91270af102e60038005006a1e8204cc14b0632016417f8966807f052c18c805910d60bfc01f83470132351201fc14b0632016443582ff007e01ec6a283410616042405c810c807f05b40a5805902121b1c00a864917f2063497881070ed600fc05c81be820f041c084418d845a089c1a081dd03c61e120b6c16d02960c64435810900f60054157416d8632350a0a5c0590295056621c8f7e82570e04a3882be8053410c0144109825604243d1415388b217d446d413b8252249a093cd2902ba0c72069c6c10d3e12ec1ca8cfe80e705cc33b40258152034c01281c1127a050403980a9044a21aa02acb2900a901ce0548025038221ac03c8073024e054c0ac889d08de0cbc18e410980961e6a069c025038221ac04cc07908dd009e03490e2804b00940548073004e02641198b2924fe16541cf8357127a1ed40c681ac804f009403c80a9127a11ba012c0a90096009401394710b36117c06988930e4e1a040e240d382761362013c073046601ec142802701a603249b990a503aa2fe48b5840313fe1572069c07b050a01cc0b682ae804f08cc03d8285046601cc5fc964b2b3a04f40cb4025815201cc025838116522e0c93f88550162009c08490d300d606c40dc834301a6501c11383030c9200920dcc38102122ca4013927f03620afc869806d00d621540548073009606e410683e111aa11420dcc07327f506c605481b100520cd40b681b88213009c59480a9039a042419a8028839b02a407d81b98f6a0e844244109804e0e0442a927f170602a40258108832f056c112410981622ca4039834301a61c9ca0381a50212100c0378025044d0426b08852c81a7246403980d3032e44640628069024a55cc3ec847f00a1034e449957300f622f43574027970602c41c0885524fe2ca42ca80a900e6012ca389233021212e4611818309260634449872700463a1c0cb802700ce01a45b88f41289e3e12054c07300960e04987932d0b1600f405483af02c207b49fb9471038204248d987990b5a1c9c04c81b9076a0cec05284cd08fe308c03e895906e20f2c27480d300d2386a052c727222a53ac34f84d7013a02920dcc0a9075e01cc0e0858b236607b404c85ad0f324c3c996803d02c251c49fb804b0702060c259813509720afc04e869f0e4e00f488a807309ae02941b283a103121b040cb84e30a961474331820907e600740e684550c46008c41b81b90795082603985c121aa443402492b70796008c0dcc20513c10296638857706d2041405285270882100421d8609041102a62c5807b0462250c4a385a3015201e40a4930f265a00f4025828f04ca03ec3da90d322e20e840b6959d0d8205c476981b90a9a0d2a147c14909ba48a40ad822521a6003c620959d18c21f3a132c07b0462162c2d185b5076a250c4a380a902924c3c996803d00e60e0413282b7054e029414791530e2656841b6915f0ae6149a147c0730192065c0b68c66814b2e641e982090e8a1bfc0524265a2e2049448c80ef0a56233c05242318152012c1668149028201cc3a38735062908960b68e66815301ec03c930f0152)) (q (ReplayFast.packedGroup 6 0xa36482802885134654014420f841e00a2142c97300510a0e4a4802884df2394014426b91e600a2132d3250051070e0e180288027004c0144259851200a212ac947005109164d980288487218401442378ac200a2118d347005108b64848028845711b40144227925600a2112c9930051088e5e48028843b260c014421592c200a2108cb4b005108362ec802884134cb40144203840600a20f1cd6300510786b37802883bf520c01441d7a7ee00a20ead1b30051073647e8028838b4eac01441bfa61a00a20ddd30f005106e63d6802883634d8401441ad8fe200a20d1ce070051067e8da8028833746b40144197a33600a20c8c72d00510636768802882f7168c01441758b0a00a20b8c793005105be3cc802882c71344014415d899a00a20a5c5b9005104be2da8028825316cc01441218b6200a208bc5ad005104262c58028820f162401441058b0e00a2080cee308663b9207ec41b08423bba077c439085a35c2069c73505d902d6917904504f102ce31090d9058e09e2057c0290b0e187428540a9913200a2035c1631459017601485730eca15a42b785750b6a2184183801500ba5384069802906ca15d42b9856f0ad216d418380150ed20dac3b3827504f642cc488405d805201ac2b4856f0aea15cc2da8307002a21843b280a900ba3184afd81d4815300a42b4856f0aea15cc2da8307002a1b041ca8cb880d70d943da805d80521d942b785690b6a15d42b98307002a1e72015c991137d0066014858b0716063c01480a900d60e2c11a8019074643945fd4019805200ac0b08019068e017407e8120815300a4015816100320d1c02e806b21e60e2caaa800d06d21d941b28d0f01660bdc05780bb016a47ac0d28233281602a2035c02902c20064015800d03ca03f419e806f024e0176014838b0b16063c014800d02c20174002806f00d62464496405d805201745fd40b3846a0db408290ee80bb00a4015800d003205841c5800900221f5c27280ef022203b405991eb07460764082968f05ce017487740b38052168c316862f0a6100ae014800d03be07740b0802b0166040446b810721a6138c0f0921b037624b40848237024a076c2ec4109805200340ee802b0166040446b87670ba6168c4c0858b1475041e01487670ba6168c4c0838b0b1659ac51d8ae8820300a4059800d03be07740dd81610716162c0c780290b46434c0b740b38052003401581dd02c205044c08233037600642c580b306820422059c02903ba077c457809109a623a4094405d8052058405d8109046500ae014800d03be07740dd801902c20e2c11a8917068200ac02e85710ae60db413789c709ca048202ec029001a0e2c0ee801903be01743a385a302c2162c05995950a5102ce014800d03ba1d1c2d18019029605841a0891703761494479802902c20404059405d805205841a089170716162caca802912ae0482015c02902c200340ef81bb071608d41b083691422045a006c02902c2040c0148161001a00641a0805d005632240ae90d302821eb40f8402b805205c40b0800d00320d0448b805d071600ac05991b7020e3234014800d02c205048db898100ba30a486980ed26aa2464097817a80570064015879c82e300a40b0800d00320d0402e802b045605c43248175042232220bac02902e2058400680190682017411580490376245c0158175088202cc223814122e2168c48c8527090617620bac02902c2003400c834100ba08ac0b8864900561fc20b8c02902c2003400c834100ba245c08b817102ea329413c8c29016505d66c784351fa105c6014801900ba00340b089170682045c1158049044606ec059814118524d542d1872112321d7413c86df02e905765c8817102ba34fa0b3c1672aba34fa0b3c16702b6393a0bdc02902c2162c038827902824b8c2d18576829b05348b5416f923214aa0b6ca310219052e0148161020503f607e830880bb00a402e838b0b160644abd8279027a052c594802b001a00640b0816d2926086c094416d805257ec5d986db0b71052e014838b00ba003400c8161067a55540318128827b018c93c4129922e049a02ec029001a01740b0858b0b46045c01b89190a5204048d9411780520e2c9c9405d805205841c5858b133a5522015c029001a0584015805d2a9203b4797405d805225fc094813d0b461c6c0b0805d081a5a0463d405d80521c6c04281172ce610fc200805c822f00a42d1876502c2162c08b413d80521c6c0b0953b011e018c4f1892c825300a40b080190682245c090c00300ab1d1c2d3402b805200ac0b0800d00320d0448b897f04660e2c3b2858b024e168c02a812118de06ec11181290296258426e861f0aee1d1490d84730ab6139c486813d001e0c5a0a5c0290b4605841c591712cd6095462195bd16f904a601485a304a605a49b88124824f000c0a087470699048601493ab02c2162c02a8c6f187611c44b0885c80ab00a42d1876502c2162c08683c512c259cc3e7800f170900ae0148161001a00641a0897f04664eac121858b005601541e291df07ce10ec1158c210e3e46cc1a08917000605043a386a102421b343088f4a80ab00a40158161001a00641a0891712fe08cc12180550c161704310862b080208ac0018141024305a44ef86cd13a61cd42f38e951b1a3d2c094884680bb00a43b281610b16) (q (ReplayFast.packedGroup 6 0x2c4426182c9960e12dc57f42c7898e2802161c4df0df246ba15ecc11017a068a15cc163072a3eb210cc21914ba09e2151c4b5163d0a860848209070207c443c429d9a6210b469b429b94f606544f440cb82de052c15780150a82032c3568179059901ceab29107066e01ca133c75116e109863609077114106e617a841308563522004c009006a0afa06cd633007301040dc4007800e0a8c003829d0072001c13080d908463b9a130d2d90846378a01cc007053a0a8c96c8c5f034600e408b8dba8073099c1804007800e0f54150800704c20b5401c8daa84c3098431086eb00a50986b32817b0461001e15e8f9704c2001c15e82c92cca439c002963305da11d40cf4261857a3fbc310800704c20af47f78621058e38c416180d51fcd001e15e82c90586001c7f7829b086a3f9a14dc4d70dd63fd2003c84102f60ae41568007000a438447d85c107d613e414d42c999ee335c2fc85dc85870af46cb8db30bf21884161946707dd0b0e31085f918be599487382c7000a34741f882ed08ea11e46d580d11a250af631984391b2e317c2198dab0eb636e49288d250592041423a82c321b23e946b582bd0a2205ec3908577190214741698d388593180c47c83ef000e001442088fb065d0b1629082c30c564d0c15c90e1000a0ab2161c10508ea0ce215ec1452616145c69c42b9858a446a14bc409080e17041b94295886610d46da426182c6014a089c14102260d02129c3a30479093e1a38b9b0689090e3ce959b068d08ae04492690ab9083e1078da7083636c2107c43508463ff20fccfa71f3e1b247d641d3820e00820acc1d3084605620e9cd73084235da0dcc045034506d6310805281d70d54075417f860e04ba0bcc17b0372137418341439e5e304434f4131982204445f040ef85560702067c01b226d024e077853a8113021c42082c109ba05ec0ba8577049e0fbc50e800505e1021e88583eb117e0fb42e094670ab9020e0bd817519790206082848d09161b942b6812080ff0dfc1874073a0be57b2019c00107ea05ec0828227005213746588303042a0b040194049811a020c024932917250126994800107ea0e84024904a80af023400083f502f6113414285290a4e04dc61d402980ae00a202dc33b11c100a600083f5066600a40ce40578262017c0b982ab034602dc26b4049993a0bea019c17b0972147c19f402980760fc45248545010200041fa8b99082e04ca000c17b0002021c04680810052012411b825900660cec2a283f1149201fa024c0290002023404383ef07da050c1294033833e06e426e84d708ea090a014c02905560004019804904b20234043817b06760c240bf84b90a3a0b0419f84d680930124046817b02f20964115805a809302340bd84dd24e605cc15e4033800200a4046819c80530004014830904b100a6000808d0092192c31081ab04423e1c3ac8f5c800300a400082aa806300741348a608053033c039808306a500060008037006a068a000c0cf11c214440a48093088611340148173006602247ee8ee51cc613cc01884c5109e2fc43e483dd0be6015c79392c1052a0002044c1490a22238406781730ec200ce7da8fbf1146397a014c093089a110c470817f00524bac01982c31f7d015e02b8fdd0bde400a02bc5e50bc63f82019c761036900a6049844d0886238492980cf012600cc01485c10632110c296801500e6238402b87611e8e07f43ad8fc523b63f0490d8f470c223a342ef82c9237242cc3618fc310de074a014c4430052022417d8573063214b4470817f002a05ec113844d00e6309c946823b23da07e4304877d0d3e25443ce41f985721de20e9c6c90821015e0498443089a3dfa019c4430052022417d84e30ae614b400a80cf089a01cc470820f052e3f747df8e9b0be600cc02b8f4f184e4a34177823b247206d63af900280af07e402b82cb036a4b0c0e9861504c21b0480041b58fba1f540da85f1052a1ca480142978632110c29680cf00e623843b0875b1f8a0c1460f420f88861134470925280e705ec0ba819f09ba32bc658927300e6024a067c17b019e067c657929e819f00ec067860703c6083a067c54506ae00ec47080cf1e4e3c8414b8081069a024c25c80611cf23174783429782f60d5c2a280cf1e4e089c64b875b1e55033e0bd835707aa238414b837b019e089c64b82c38eb63f12067c3d506ae23841bd8ecd007653d42198e231f7a16ac0678dde852f15141ab803b0ec20a5c040834d012612e40308e9b1e9e07e41658a78852f1d842a2817b06ae23840418449044e0c5c1428c9702e604dc63582c32006398c7a7829703f25a221abc03b00c610fc049434d800e003c049434b95ca12dc57643438bf2083a178c17505e2001c4dc433f820a423a19ec17b00a606ac378433380a606ac32c432f82f613e2196c27902f6243a063c0c708360b547b6405b88164c8402d4253860613740b982f08053094c0144305860a00a20b0c16100510c1e1838028863725a40144319911a00a218bc87f00510c4e4928028861724d401441ed83da00a2184c9dd00510c0eb3980288497092c01442ff862600a217dc92d00510bde4b7802885e313dc01442ed85e200a216fc93900510b664a18028857f14f401442af863600a2156c5d700510aae46e80288537201c0144291928a00a2147d3c70051) (ReplayFast.packedGroup 6 0x7dc1ab90d901ba01f46ba92f921b207dc1ab8f3d008e4b7415a8c5511924d0c98581010289037606e81f706ae436479e92db01c6078c02382b518aa1434464896526160514a35854102fa202a071c1f706ae0eaa06ed0d903ee0d5c30392f8819b331c7c940a5823a046a04ec09d004608141038d76813b008cad98d6e80ff114403f409981520b3434d8298812b00940fb84590ee2113c1fa8001136a4432046c2a50a2e36d47ab81fb1e6101ce012825880b7000c02bceed0a2a39ca024c37d01f100ce92780fc8057041409440298b8a54a2012c1c103ae00940dc802906660cf4142812b09ad00a6012828d005205d40eb819f09ba1104223802b01521be41064029804a06e402b803300520cc419b82d9051a05ec08481bb070203bc0f68161076a0292019c115041100a601281b900ae061408a80250092187c31181b9051a0b64014809900ae01cc0b092b7006501260b08025005206e432685fb0b8a015c0c1813710b60a3416c809900e61d14019c065050100a60dc82d9051a00a40b0869e8053058401281b905b2015c0c2802909c619040dd81b9007a02f40c3823f21461b02014c2ab004a06e402b8185019a05ec0dd803d222a0622012c28d004a03740dc8029004a0e040b08109037200cca7581bb013a5674104817329c2016c25181d7051a0374066817b011a01245c982d107421a4412d809480930a340dc8151026e012206ec00107ea05ec0ba81d709ba491c18181731181009606e828d03720584012869f0691037616c809301ba05f408281d502f60b6423a817f0a3a056206ec11901ba041413283b703aa0b6404985ab037d03760eb80dd03060614066828d02f61c9c0dd80ef02c2045488a81890a9604ca06ec0dd030604d40c280ed1845037698f8183026e061494481330a3e46c40228b9907e503362b4802703a9031639a889a8183284c586407b80f606e44fc407b80f600540dc80c105960e041df839f02821d1c477814514263aaa060c07b002a042414780a18a86000a045c015029501ee0dc89f900f60654045407b814205c40b781b900f50286050817116250286045839703720284842832513f102860458015033e0742045c16f15c901ee0a28ae513f20c942bf837516250176131807b01ea03ec02e84430606055203dc19f02a90176b3e831c809f0c040c5402786be017200ac04f045a013c00a80a100f64364045802704f1022e0b18015248a003c88b407b8142022c03d810d0dd60aba050c08b00f6028408686eb002a022c03d825f014302840278015021203042bb817b1461030600a82c08143030405080f10ad61594045807b009e00540dc812f06361bac08690d904f22e34034916b20d10306050808b00f6013c00a80c109ba13f40f086eb02d9030606080cd02ea0312066c00f02ea0284045807b002a15ac0bd81170a0a0334b32825e819b0434203812316b22962060c175011601ec00a80c1018a05ec08b840904bd031600a817e8183005426e8409053a0432050c04f00f6022c06680dd0372058c56780c1018a44649f680a1074609dc17283ce81830334027807b011603745678163002a09e44c580c10219037600a86e10d72129c08640cd80f6058c23d40cba18a09eca0e835d017a062a056c8c91c2e0852045c07b009e058c00a81b9007209144e683ef0032170c04584fb015a05ec0bc80cb222a06fa056c0ad0005032e1af835902c60424389831b0aee2f3c13d40ad802a06e40b185410465022e01c82ad03462f9423d407b80f606e400a8097009e058c066821880f7013c0dc801514ba288c0b1807b0076022c1f780910006180c507805f05fe20543a7867880f7013c0dc801514ba288c0ce404f809e06e40b182330096032c027816f26b9013e0b1804f15522b8c056807b11162a4a03dc0150372058c119804f15522b8c62b80ad00f6042425280e32069013e00a81b9009e058c00a81b9046601ec0ca84a501b902b600a81b902c608cc03d84a515ca065406e81b902c608cc572819515fe005403d84a528f252144088bd30f860a4407481c5015a2a6206ec0e70f862044a3c408b810622fa044c45901121572021c0150372068c02182330506449c0f895ff018a1d2a021c043032a0c7c55e4043934e03cc00a80430506449c0454043934e010c00a8727035e275406e8de080870b4c021408b832a05aa021c01517f206e41a38649002a029c37781bf06b20d6c0d180430682455498282fd238a4902021c0a703720d1c3248341002a0e8c0ee94a70d7206fc0d1835b06ba05dc37a8043135a446417e812523aa08740d9855c8087022c02140a783720d1c3248341002a06fc07989a706b60d641ae82fb0db6270418281910506449c064914f05ea029c16b87a1010a1572182c1b9068e06fc1ae83411382068c00a8b9d0e950bee00a814a85eb453ca21874285af0b7c85c806d05f903466e1843f197e202406882d68063069c018429d8dd6097a14ac29d08720a92080c435052a10cc28b8d3681fb03f408042f3971200c2178ccc902510b0e161873885df01fc47a855c837307b40b78258814706e405142d58e8e18943a1870105e50b4e084825485232b9457f8b13072e06541ba8583064a42141d68321101e41343d5952b15861c1c14842cb821205bc1474107820e0752164c2c9095a)))) (q (q (ReplayFast.packedGroup 6 0x43043598367138901f6982820880ef1b0485a83a3029d01d675081571de1019682282df0a5500ee00384430295001e003803b1f3e10b47bd4007800e486403b803b829607b4003803b2d02024404b8015036211fc0df835906ba519436082b8803f07dc00085c50c9d001e003820f03de007c0329013086a36da032c439086636c200fd66502f6088c09081052215001e00f800700ca037c21c8423200d019607582c10589001e07a801f01d63a2c032851700ea05ec29691c103c623dc2d5800721b201f43aa8db680fb10e47998de71eb217b4123825c80cb370421c9026803f01941fa825f00fa059c92880452c660c0c2a0801e80fb019400a8e8b0a2a0ccc03ac003004b00940ff4065802a06d419981ab06de0512026d1f72181011e0a58029052e493c075403f807a06a40ec94e2806301b4879402b819e05140ce81ab053100a601480030a6a0392014c003033a06c423e847f0a82040c001819d266a45344fc83f720163cb46f2824713d5007e0018203059900761fb807a8017002c97c81f700021574a11801c801700042e281f70052157446d83e500164be400ec10505be41141289216801700042e281f711b64a74014855d03b60f9479e82b521160372000c1f7000201cc015804d001600740ae80ff00fe15742fc888f0c9a512400f8c49068a00c494e8095019251a4405854d0d5900c61a295d9019202ec6e1401d80ea002e005800100560054028400b8056000400a855d0c7a01fc2fc807d08f200c400e81a707ca03fc03d804d00e604140fb81d502961d0c36f81710cc6011cb01836706c60d7401f82bb00ca093c469800b114e051407781fb01c501962ae84ff2ace024c0a2403f83ee0194a87803e809b030c026816f0421013603980d5018600ac000815d00fe0f9402680ff042207fc03f81f7005e223cb0180db03ee01fc2fc864d0b9651249068213062a030496b826681830c5438b802f05f2274407b80fb0d620314365849707a2030443d8d3881b707dc0a0832922e2082206ac2d9018701340fb80c302f619440b781de818701cc0ff80750a82039a03ad2cb009b00ac000855d02ba056200fc0f3009a03540ae802b03ee01d4074827304fa0814105801f03e625aa03ac07300ea00ac00081f701b6079c0f280c308a6273c04e40c383ee07cc93e80c300460814ad28f5e81b70e8c79e80650cfe09dc2fd861f12650356079815d005601cc36080db193201e406a80750192301c70c40db809a057403981f701b65124ab380f9079a09f207cc287070e58d206dc6c101e600ac000815d00e6114c04e80f900ea1cec6ea80db0ca503e60fb80bb253903ce015800102ba01cc07980f901fa1b040ae81f700e600ac000804d01e60f3407c80fd01d209cc1008287074609b41c3836c81fb35ec6ba84971ae503e61938323149903ce0158d6e81d307dc79e92f300c901d603c8a00809b07dc039831102ba00ac03981f71ade3d7c0268f6500f2156413e8a010e761b2ca728f6328ae0192026c15d000200ac0fb888e805707dc03980e9009a00ac04b807500c2418407387d70d36000407983e1012649043778487057d03ce03a81f700e603a404b80610002113a073c0032cd20b32030c0e9015e018203ac1f700e60134000807501ce1f5c04b80e9089e0f8436082bf01e3121c24240e780e600ac0fb87d70d3601344918075012e00040748c4f258a4184500844f03ee37ac70881cb054614546108885000501d60fb8073015e03a40738075009a07dc039802b0002250490680ed8fae051434d8093825a02362a1880a80eb07dc03980af01d204142fa82f080c318f43218092805705ec0fb807301d200aa01ac03707ca00d462789630e361fbc0f5848c809b0134030803b03ee000403980e9012e4b140478dfd07c609e402f8269011a000c14c82530e9901361d08061007607dc0008073012e4b140478dfd00ea017c11e804c80eb05bc03a406181da00040fb807301d2018422740ef9e72125c79f40ed83ee01cc04b406181d202bc03040e982ba025a057c44b012d018603080e9015e09e444a8623074609fa057c10512821234376856d044e0484372865080c304142fa8cc9091a2504aa8806104f202bc7948120815f190c05740e984d202ba073c2830dd9038e6b985131afd025613c83a304ee0d9c11d90871389000600081f706ae038a046c10503a901f6082801d08ba1cc2000c00100fa06340ae828280fb0004046807d012a07dc0ae843f006a01cc11740e3811a01f40008095844e0b7c97c4093820a024a046c001087a18840ae810503ee0234049c01d205e19f4326408d887a05742fa8cc9044d01f60fb808d0002024c04a807c81bb1e74379409583ee4a7462a87ee811b07dc000809302ba0234202845900e62da2046c1f7000205740468105003a1804178408d820a0232049c15d020a188421e85fb003a023622e902f28ae1bb203ec00102ba07dc03e8063087e02545b4407d8002057422c81db1e79011e00e86850391000600081f71e1201f402380928003011c03e808d21b20fd40fb92f90002025a046d0d9249e4d0c98580dd011a000a06ec02501ea07fa046c295011a145c21684391b3501f60fb86210c9e17ec03e801500a501f690c90d911a606d4258807a808f07dc8f481f706ae011c23e80a4808f) (ReplayFast.packedGroup 6 0xc40028117000e001408b803100890016002801d0062116400783e104660c540bd86bc801f05ec29f8002800b0074018817b0ade15b42b1856b0e8e283c17382e305ba00a42ae8459009a4d0c3158cc5001e00141f091d5046646bc0288001065600042b7805317e631ca029c07b00021c5c029804329c629bc377405380a6126c6f4815b1a2901460bd855d0c56475483b805080a739b40ad8d4a80a315740bd856f035a02d4120402982f6158c2b58029268618ac21d91d50a0900a60bd8015022e00740188029008b05740378232803b00c40bd85630ad6007400a8051008a497430f8b810a09014600a84410369011608b817b00d6000a00ec1b702f600744d58003006201140a3807f0bf2032402882cf059203fc0299059012901461d1856f0002085c52582fd06ce0932022c17b003a26ac03f80c900620114000864900a101160bd861f0e86174c3a382e724ba17e40019077216e57641f0869d0592310c3ce894a803b05ec00185630ad60074507925d0a0a011485b83e10a8608ca022c17b003a0b0c2b5856324ba1414022874705ce00c4000864926860c0403881110fd10076018817b000601e408983450682085c04380810c7e192400e840706de26540494081a3be0202043c5630ad614144f38506810305ec001814700e20b2405b94b680f300c40bd8003010201e41198087028e03fc16340878ac615ac0da91df0a0a15b411291ef042102060bd80010c7e19243ff8407012501de03b8278806300c4119807982f60282018c17b02820b8416d82e9006201e40bd862105ad01e6018817b02820b944d680ff00ab015408b805080ab052c00a905904f20ae2018c17b00aa00c41f0930b0aba018e00a80c080ab05ec00d856300c6045c2ae806d140e43cc02a4063806205ec0a082e900c61b4a018c17b0ac615ac28380310219018e119850300f2157400a8f2f00c501e60bd801b0c060fbc21d814a80df0184240406b9d1614541b7406982f62f92031c5631822050c25d806b1cc901860ab8e8a80bb05ec2b1801b260a1a6c02ac0170579013e0ca834a8083280406486c1180e202c70c40398886075201ac02f10b1008e0aa80248003017411680008017127417580ab1bfd000602e81b90212000400580970072008c11a8593002a022401a90e700fd00e6000800b0372025c1198015071e0e1c01c808921ce031c2a08087060202b400140398002002c0dc8097021200d402e402380020424b2c8022806b001400a8089045601fc21390d900d205ec4ca8120804706e400580970002005404490e7018e0bbc027401f80c65552005c1090016095400f400b80ba042400580350046095482290c124f219fa01ac023001601740dc806d080a01bc20180b5003e0e8c16a89288047002c000810900ba06e41a283a3004601bc20187130215008e0dc8345068e0e1c02e800b0002042412a83a3012204244d6801b027e43cc1728275002e064c11a80bc8017002c045401f800606e41a2831100a9002e169800303720004119805d002a008c00f807f0aba0e8c36f8035007230b400581e500e25764b0a80c280732e3402080d08017017400082d3003e0e8c00a80230aba1b7c01a807f037208cc6168039019605a488c80bb001500e60dc8001046601740d28111047624bc0614035837226b400d8acf21e6032a011c1b917c60b4c02e801f0746008c36f827b28fa0d74aaa402385a6007c0dc8be30002042402e8015189e4b14047800f02ee057ca75401f8372036a005d4b7068d000602e80150372002c000809717c6007c0a58061004600d422792c507c607d2011c1b9012e127c03184012aa2069c0cb400180160b4c005817b0046077c000800b00ba00540dc86df016600e414d80a2807300e41a14023802a0292000c00b00ba26040098015037200042e285cd01c6007c169864f013a0d141a3873f194e0a2c9ab81c2803f002c02e80150372025c3eb8be30296007c24f8063016e55540cb835906ba1b6c13d401f8372025c3b3817b09c60cfc00a8529006a300ca9d400b80ba004c00a81b90006022c06280010b9a002c00f86df016a008c3eb80af28fa02dc0404023818a01ec00a81b901fe03f403c82488017005402e89810006031400085c501c6008c0058a310ab9038e0e3940d039103160dc80c48047000c0dc8023018b27a40dc829b0189008e02e8981000217142e6930103722f8c04b807b002a1f7ca78843f258a008c09c81cb09323ce40fe8f7e81bf005414440db868a0c4409340d582ea1374314408d95520d3c8328ae316522a4a02ec0150296017437286df02e205bc064807b03720424094817b059a023406a8e131c320f3424b8387017e4cd470881bf199210f4b1f40d582f6032403d8015037202347098e191c1a125c1a38e11017e1aacb32405d837203541198015029605c40b7807b01b602fc08483470b1e04a40e7805d02f603763eb869a81b7032475f8df501b612648e28ebd0a86068431380031d8e1b140cf954281ab00540a58171050603240dc823702f60b3406a808d1c2638542198963045e121c3a5408d8372023206dcebf1bea126c76240d5802a052c11b86ef02e205ec166816f037247149208001053631da062d48514f5030e00a81b9296e0d1c2c785588183045c01440bb808216f2048c3a32172)) (q (ReplayFast.packedGroup 6 0x1e39392df070600bc0e940038292000400180830045000e0a480970002012c0dd82a10012410c95a86bf066a0d840248003114a00b400d897480070104018964c8003098c007800115c6004413180a10fa22af4001801911d9000e571801f1526001c1bb8ae52aea12ac1a88047110100061318175002e00443b2826302ea000c26e801d01ea05241c780010fa20c940ca8045134e16ec00c8ae925c600b401580291da61c5c174800c8023098c008803a801f003c07a40039276000a009c01b005a1c5a000c15d07c2004c5b380050001011e5ea8b6e808b509488a89a6800b001406a4007800e0a7a021c00714010106003821e807f00143e7403b800a09ba019c007000a09aa018c007037900b60038394805700146574029800a3102010c0050461007e0038aec803b00142bb401b800e1b0200bc005025100260398009226d002e003800502121c4c10481bb07020e841dc95a1007a43941b682b1216a42cc971812500321c948c582930a025674106955500160b6c0484015800a0642009c3e102ba1d94ab98b9511960bb2008c0070f39003e002819a801b0524138400b905a0432000c00111b5002605c8008800f037c002c007000a150c012400782f60512002c17b038205ec0018005000e24ec119801302f6000c00382491336095a003c17b000e000a002c17b00060014003c54313e500160bd8003278a22c43d980050f5227e2002c005000e05ec00193c511621ecc0699479020658c2003c005072e05ec0019193032a15441cc8233049201044f48633049618d2002c397000a05ec0018563000e464c0ca89a7096e15449c58399046601044f4899b0cca18cc31a815d016227bc66496510bb606cc114400782f6000c9e288b10f6651e41198a011652328a002c17b000a002c001800d000e005403d800f052e109a007c17b001e033c00e400f80fe03642ae400782f600140d6879d09ae011c003885f036a194410b89ad00a900360bd883f001a003c08b8427005601fa007c00d02964fbc0d8400d802a05c40a5400b800a003c005817129fe05945ac400b800a002c59480110465002e002800d001e0054000864902f6002c28c855d189e3c8c2ff83f3010a16a4053400b800a003c00680150002192400f801b0db6002c0bd800305be09e400b400b8002192403d801502f6002c16f832d0656287c4da914d285d006e0078015000a00340008649003e005400d8eca803f158c88c8b8d20d23c8c429401b9f2a035c70f400f801a00140bd801b001e06b44d38f230a3250fc00f87df217202d490c806d00820e5438b401f85be06b44d38f2f02f6000c3158621080a05348798279008231dc02780cc801f00340ae800f071e0e2c34f400f8ac600340ae8143022e006c002817b000606fc00794ff26322174a0992df03e2008485c806a801f00f4002817b00064c546458743001e0cac8b881f121720a6200dc3470036057405f401b800a00341a38387037e3c8c0e1811f068a05ec0d68153045e2f8c471801f116a483403b80ec801f05ec00181410e8e30d2006c00d02f605041728005001e00a400d832b03860acc06e93750551006e002800d0052158c0bd801b22da45c4608821100d100a6002800d001e158c0bd801b22da050417489ad000615b42b58117035a0004324832b0e4e45c43828c1100d21c341798a1f002f092403d81950119003ea69885c801b00140bd80030ada158c006815d12c61224247800f002e1e74797838f29a6310c016812503e20d041a381e9282642d488c90b9213a195c0a3804f0081005e002817b000605c41248005002305ec001853901c9003e108800d846605ec001800d002a045c037803b089a01ac02b907703f2464a006c00d017e0d1a006c00d000a05ec001856b001e0cac00881ad0c921bbc00b835d262247149208a4b00ca024a00bc17b0ade158c0c781bf03e200fc2e38044802305ecafe83c5071e310ca12801700221464a0590b8801f08cc002817b000615ac3a3834103860e1c15b82a729a6043c15981bf29f604ec007817b0e8e15ac745879d0c921bbc2e380990b9d003e042959d29260e9411c864100b100360028563019244645c6906922d6026c8d38067057a00341c582b3292500160bd80030ada158c2b58005196222bc00780290062000403d8649010a086c01989790b8e1bbc02e8131266a0d0402691bd008625dc4b684ad152d01360bd80e1008b471492080928067003c002817b0ad600cc982958500b900ce007800500620004042856d0066138405b82f680670014018800f0052052c00080850c9205ec001856302e204c401982f5089e06cc32b403382f6158c2b586b7062642e428285cd056e0e4a018c029001e00142b1856b196222bc2b6814b035a066411982c90062090cacd808504420d0402e81ad02f6000c019896d027a02441ca8074806705ec8c9838f0786098424240318ad6158c2b680290296003c0d68199059200140bd80030ade47bc3be8505235e10fc98281470e8e0b8c16e91850e260902014c00f000a05ec08b844302ba0c2c982802902f6016a014c0610465003e002817b24ce493c031800502f6493c0019267033a297406785630ad632c4457814b00664cd41a0800f035a01ec00ec4b1197d003e0bd856302e23cbc1c789a7232609840788a16800b) (q (ReplayFast.packedGroup 3 0x4d5410a400384c600540018005000211241068022800b00040a48009001a001c0088005001e1d5c01b92c500962214ab1400f8292003400880050012001c000800f183e181418695628023001c000801102460822008c0110002002460f893d173100460008007006a098a003c001004200bc000800d0012001c0a480050df2296449e8744801b00240068a03001f012c000400d800200243a386f9245601f44424007a826001a004c0010046000c004821508860052004c009000600342968bdd00710036000814900be434c104400980020e7c00490410e4d00260018001039a00bc08385fd088602a437d898f0e51) (ReplayFast.packedGroup 2 0x60004002807304650016252815d000201cc02186350009000e0018032800b000c000804313e606044fc4003804a000600082090006048c131400381ea05240aa8001037600f448c8109004200bc00182d903aa009c00e800b013e004c601803f22e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34839 : (runProg 6 (evenMask 217) (s34839,get4 s34839 0) p34839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7783,(R u1 Z5 1)⟩,⟨Z998,(R (R Z4933 u15 15) u79 79),Z998,Z998⟩,⟨Z1799,Z5720,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z175,Z3827,Z175,Z175⟩,⟨Z1254,(R (R (R Z5200 u15 15) u79 79) u103 103),Z1254,Z1254⟩,⟨Z1966,Z6272,Z1966,Z1966⟩,⟨Z2768,(R (R Z7332 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4216 u15 15) u79 79),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1414,(R (R Z5278 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2180,Z6680,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4482 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5441,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3206,(R (R Z7655 u24 24) u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7839 u64 64),(R u65 Z34 65)⟩,⟨Z1035,Z4962,Z1035,Z1035⟩,⟨(R u44 Z1826 44),Z5769,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z7118,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1331,(R (R Z5218 u15 15) u79 79),Z1331,Z1331⟩,⟨Z1999,Z6416,Z1999,Z1999⟩,⟨Z2785,Z7373,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4240 u15 15) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1430,(R (R Z5301 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2232,(R (R Z6752 u24 24) u88 88),Z2232,Z2232⟩,⟨Z2991,Z7513,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5514,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6850,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3314 u127 127),(R (R Z7678 u24 24) u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,Z4995,Z1091,Z1091⟩,⟨Z1850,(R Z5823 u103 103),Z1850,Z1850⟩,⟨Z2664,Z7167,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z310 8),Z4076,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1356,(R (R Z5238 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u8 Z2045 8),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R Z7428 u24 24) u80 80) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z561 u79 79),Z4322,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1462 u124 124),Z5350,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2251 44),(R Z6779 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3045,(R (R Z7575 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z926,Z4614,Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),Z5577,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z6883 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z7700,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z5029 u103 103),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z6016,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),(R Z7247 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),(R (R Z4190 u15 15) u79 79),(R (R u8 Z374 8) u24 24),(R (R u8 Z374 8) u24 24)⟩,⟨Z1392,(R (R Z5258 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u109 Z2116 109),Z6572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,(R (R Z7452 u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z577,Z4384,Z577,Z577⟩,⟨(R u93 Z1489 93),(R Z5390 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6806 u24 24) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7637 u24 24) u88 88),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z969,Z4702,Z969,Z969⟩,⟨Z1749,Z5639,Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z6989,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,Z7738,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7787,(R u65 Z21 65)⟩,⟨Z1005,Z4941,Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z5732,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,(R (R Z7095 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z182,Z3832,Z182,Z182⟩,⟨(R u93 Z1286 93),(R (R Z5204 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,(R Z6312 u80 80),Z1971,Z1971⟩,⟨Z2772,(R (R Z7341 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1418,(R (R Z5283 u15 15) u79 79),Z1418,Z1418⟩,⟨(R Z2185 u108 108),(R Z6700 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z2947 60),Z7495,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u78 Z715 78),Z4516,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1533 93),Z5458,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6833,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7845 u64 64),(R u1 Z39 1)⟩,⟨Z1039,Z4970,Z1039,Z1039⟩,⟨Z1830,(R Z5790 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z7125,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1337,(R (R Z5224 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2032,(R Z6448 u64 64),Z2032,Z2032⟩,⟨(R u63 Z2795 63),Z7395,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z522,Z4264,Z522,Z522⟩,⟨Z1440,Z5317,Z1440,Z1440⟩,⟨(R Z2237 u108 108),(R Z6764 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2996 u124 124),Z7535,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4575,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1627 u24 24),(R Z5534 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u44 Z2453 44),Z6857,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3325,(R (R Z7682 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R Z1116 u24 24),Z5002,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,Z5839,Z1857,Z1857⟩,⟨Z2673,(R Z7172 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4087,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1360,(R (R Z5242 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u8 Z2050 8),Z6512,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2841,(R (R (R Z7432 u24 24) u80 80) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6784 u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R Z3049 u124 124),Z7582,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z932,(R Z4628 u103 103),Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6941 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,(R Z7704 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R Z5034 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,(R (R Z6056 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2748,(R Z7296 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),(R (R Z4196 u15 15) u79 79),(R (R u8 Z379 8) u24 24),(R (R u8 Z379 8) u24 24)⟩,⟨Z1396,(R (R Z5262 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2133,Z6596,Z2133,Z2133⟩,⟨Z2880,(R Z7457 u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u44 Z581 44),Z4426,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1495 93),Z5398,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7641 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,(R (R Z4921 u15 15) u79 79),Z981,Z981⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z7053 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,Z7744,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7805,(R u65 Z25 65)⟩,⟨Z1018,Z4952,Z1018,Z1018⟩,⟨Z1818,(R Z5753 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,(R Z6336 u80 80),Z1975,Z1975⟩,⟨Z2776,Z7347,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4228 u15 15) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u60 Z1422 60),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,(R (R Z6719 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u60 Z2961 60),(R (R Z7503 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4536,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6839,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7664 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4975,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5796,Z1834,Z1834⟩,⟨Z2626,Z7132,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z282 78),Z3886,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1345,(R (R Z5228 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u8 Z2037 8),(R (R Z6460 u24 24) u88 88),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u63 Z2804 63),(R (R Z7410 u64 64) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z542,Z4280,Z542,Z542⟩,⟨Z1445,Z5325,Z1445,Z1445⟩,⟨Z2241,Z6769,Z2241,Z2241⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7555,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z905,(R Z4592 u103 103),Z905,Z905⟩,⟨(R (R Z1631 u24 24) u64 64),Z5554,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R Z2482 u108 108),(R Z6862 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3337,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z5010,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1866 u108 108),Z5980,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2679 u124 124),(R (R (R Z7190 u24 24) u80 80) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z4095,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1375,(R (R Z5248 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2070,Z6536,Z2070,Z2070⟩,⟨(R Z2861 u64 64),(R Z7438 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u44 Z569 44),Z4348,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1474 29),Z5378,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6792 u64 64) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7602,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z941,Z4659,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5610,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R Z7711 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z1192,Z5049,Z1192,Z1192⟩,⟨Z1948,(R Z6168 u64 64),Z1948,Z1948⟩,⟨Z2754,(R Z7305 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4203 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5268 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u44 Z2150 44),Z6620,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2890 u88 88),(R Z7464 u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u44 Z585 44),Z4444,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1501 29),Z5406,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7646 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z985,(R (R Z4925 u15 15) u79 79),Z985,Z985⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z7066,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3534,Z7756,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7814 u64 64),(R u65 Z29 65)⟩,⟨Z1025,Z4956,Z1025,Z1025⟩,⟨Z1822,(R Z5762 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z7114 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1322,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1322,Z1322⟩,⟨Z1984,Z6384,Z1984,Z1984⟩,⟨Z2781,Z7362,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4235 u15 15) u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u60 Z1426 60),(R (R Z5294 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,Z6737,Z2209,Z2209⟩,⟨Z2979,(R (R Z7508 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z797 8),Z4548,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1564 29),Z5494,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6845,Z2382,Z2382⟩,⟨Z3310,(R (R Z7674 u24 24) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4981,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1838 44),Z5802,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 Z2648 60),Z7149,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z292,Z4058,Z292,Z292⟩,⟨Z1352,(R (R Z5233 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2041,(R (R Z6480 u24 24) u88 88),Z2041,Z2041⟩,⟨Z2820,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z554,Z4292,Z554,Z554⟩,⟨Z1453,Z5341,Z1453,Z1453⟩,⟨(R u44 Z2246 44),Z6774,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u60 Z3009 60),(R (R Z7569 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z920,Z4600,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5561 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6875,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R Z5021 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u108 108),Z5996,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4107,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1388,(R (R Z5252 u15 15) u79 79),Z1388,Z1388⟩,⟨(R (R Z2080 u72 72) u103 103),Z6556,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2867,(R Z7444 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z573,Z4364,Z573,Z573⟩,⟨(R u93 Z1484 93),Z5384,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6797,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7622 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z960,Z4679,Z960,Z960⟩,⟨Z1734,Z5620,Z1734,Z1734⟩,⟨(R u113 Z2518 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7730,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3813,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1197 u88 88),(R (R Z5196 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨Z2760,Z7311,Z2760,Z2760⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4211 u15 15) u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1410,(R (R Z5272 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2170,Z6660,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R Z7476 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),(R (R Z6824 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3197,(R (R Z7650 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z991,(R (R (R Z4929 u15 15) u79 79) u103 103),Z991,Z991⟩,⟨Z1786,Z5698,Z1786,Z1786⟩,⟨(R u113 Z2551 113),(R Z7073 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3563,Z7772,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7784,(R u1 Z18 1)⟩,⟨Z999,(R (R Z4935 u15 15) u79 79),Z999,Z999⟩,⟨Z1800,(R Z5726 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z176,Z3829,Z176,Z176⟩,⟨(R u29 Z1255 29),(R (R Z5201 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6284,Z1967,Z1967⟩,⟨Z2769,(R (R Z7334 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4219 u15 15) u79 79),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1415,(R (R Z5279 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2182,(R Z6688 u64 64),Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4490,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z5444,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6829,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,(R (R Z7656 u24 24) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7840,(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z4964,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1827 44),Z5770,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z7119,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R (R Z5220 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2001,Z6428,Z2001,Z2001⟩,⟨Z2786,Z7375,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4246 u15 15) u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u60 Z1431 60),(R (R Z5303 u15 15) u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨(R Z2993 u124 124),Z7516,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5524 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6851,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7679 u24 24) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨Z1851,(R Z5824 u103 103),Z1851,Z1851⟩,⟨Z2666,(R Z7169 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4078,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1357,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1357,Z1357⟩,⟨(R u8 Z2046 8),Z6496,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R (R Z7429 u24 24) u80 80) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z562,Z4324,Z562,Z562⟩,⟨(R Z1463 u124 124),Z5352,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7576 u24 24) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z927,Z4615,Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),Z5579,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,Z7701,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R Z5030 u103 103),Z1161,Z1161⟩,⟨(R Z1920 u103 103),Z6020,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z7259,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4192 u15 15) u79 79),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1393,(R (R Z5259 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u109 Z2121 109),Z6584,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2874,(R Z7453 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u44 Z578 44),Z4388,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1490 93),(R Z5391 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6807,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7638 u24 24) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z970,Z4714,Z970,Z970⟩,⟨Z1750,Z5643,Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z7004,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7740 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7790 u64 64),(R u65 Z22 65)⟩,⟨Z1009,Z4945,Z1009,Z1009⟩,⟨(R Z1814 u103 103),Z5736,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z7097,Z2575,Z2575⟩⟩,⟨⟨Z183,Z3854,Z183,Z183⟩,⟨(R u93 Z1287 93),(R (R Z5206 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,(R Z6316 u80 80),Z1972,Z1972⟩,⟨Z2773,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z488,(R (R (R Z4224 u15 15) u79 79) u103 103),Z488,Z488⟩,⟨Z1419,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1419,Z1419⟩,⟨(R Z2186 u108 108),Z6704,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z2950 60),Z7496,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4520,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5459,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6835,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7661 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7851 u64 64),(R u1 Z41 1)⟩,⟨(R Z1040 u88 88),(R Z4971 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1831,(R Z5791 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z7126,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3883,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1341,(R (R Z5225 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2033,(R (R Z6449 u24 24) u88 88),Z2033,Z2033⟩,⟨(R u63 Z2796 63),(R Z7397 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z534 u15 15),Z4268,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1441,Z5318,Z1441,Z1441⟩,⟨(R Z2238 u108 108),Z6765,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z7536,Z2997,Z2997⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2459 u64 64),Z6858,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3331,(R (R Z7683 u24 24) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z5003,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,Z5841,Z1860,Z1860⟩,⟨(R Z2675 u124 124),(R (R Z7176 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4088,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1368,(R (R Z5243 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2051,Z6516,Z2051,Z2051⟩,⟨Z2843,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z566,Z4336,Z566,Z566⟩,⟨(R u29 Z1470 29),Z5373,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2257 44),(R Z6785 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7586,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z933,(R Z4634 u103 103),Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,Z7706,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),Z5036,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,Z6072,Z1943,Z1943⟩,⟨Z2749,(R Z7298 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4198 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R (R Z5263 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2136,(R Z6600 u64 64),Z2136,Z2136⟩,⟨Z2883,(R Z7459 u80 80),Z2883,Z2883⟩⟩,⟨⟨Z582,Z4428,Z582,Z582⟩,⟨(R u93 Z1497 93),Z5399,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z982,(R (R Z4922 u15 15) u79 79),Z982,Z982⟩,⟨Z1759,(R Z5664 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3530,Z7745,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7807 u64 64),(R u65 Z26 65)⟩,⟨Z1019,Z4953,Z1019,Z1019⟩,⟨Z1819,Z5754,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z7110 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1304,(R (R Z5211 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1976,(R Z6340 u80 80),Z1976,Z1976⟩,⟨Z2777,Z7349,Z2777,Z2777⟩⟩,⟨⟨Z495,(R (R Z4231 u15 15) u79 79),Z495,Z495⟩,⟨(R u60 Z1423 60),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2197 44),Z6726,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z2962 60),(R (R Z7504 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4538,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1554 29),Z5471,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6840,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3304,(R (R Z7665 u24 24) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),Z4977,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1835 44),Z5797,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,Z7139,Z2628,Z2628⟩⟩,⟨⟨Z283,(R (R Z4054 u15 15) u79 79),Z283,Z283⟩,⟨Z1347,(R (R Z5229 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2038,(R (R Z6464 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u63 Z2807 63),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z546,(R Z4284 u103 103),Z546,Z546⟩,⟨Z1447,Z5333,Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z6770,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z3003 60),(R Z7556 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z906,Z4595,Z906,Z906⟩,⟨(R (R Z1632 u24 24) u64 64),Z5555,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6869,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3339,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,Z5014,Z1131,Z1131⟩,⟨Z1867,(R (R Z5984 u24 24) u88 88),Z1867,Z1867⟩,⟨(R Z2680 u124 124),(R Z7191 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z358 8),Z4096,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1380,(R (R Z5249 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2073,Z6540,Z2073,Z2073⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7440 u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z570,Z4354,Z570,Z570⟩,⟨(R u29 Z1475 29),Z5380,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6793,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u60 Z3056 60),Z7608,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z957,Z4660,Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5612,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z7720,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z1193,(R (R Z5193 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1950,Z6184,Z1950,Z1950⟩,⟨Z2755,(R (R Z7306 u64 64) u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4206 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1407,Z1407⟩,⟨(R u44 Z2151 44),Z6624,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2891 u88 88),(R Z7465 u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z593,Z4448,Z593,Z593⟩,⟨(R u29 Z1502 29),Z5408,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7647 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z986,(R (R Z4926 u15 15) u79 79),Z986,Z986⟩,⟨Z1763,(R Z5681 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z7068 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,(R Z7758 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,Z7815,(R u65 Z30 65)⟩,⟨Z1029,Z4957,Z1029,Z1029⟩,⟨(R u44 Z1823 44),(R Z5763 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R (R Z5215 u15 15) u79 79),Z1328,Z1328⟩,⟨Z1987,(R (R Z6404 u24 24) u88 88),Z1987,Z1987⟩,⟨Z2782,Z7364,Z2782,Z2782⟩⟩,⟨⟨Z500,(R (R Z4236 u15 15) u79 79),Z500,Z500⟩,⟨Z1427,(R (R Z5296 u15 15) u79 79),Z1427,Z1427⟩,⟨Z2229,Z6739,Z2229,Z2229⟩,⟨Z2982,(R (R Z7509 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5495,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2384 45),Z6846,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7675 u24 24) u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),Z4985,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z5807,Z1845,Z1845⟩,⟨Z2651,Z7160,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z293 78),Z4064,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1353,(R (R Z5235 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2042,(R (R Z6484 u24 24) u88 88),Z2042,Z2042⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7424 u24 24) u80 80) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z558,Z4308,Z558,Z558⟩,⟨Z1456,Z5342,Z1456,Z1456⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6775,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u63 Z3012 63),(R (R Z7570 u24 24) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z921,Z4606,Z921,Z921⟩,⟨(R Z1654 u88 88),Z5568,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6877 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3355,(R Z7696 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z5024,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z6000,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4108,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1389,(R (R Z5253 u15 15) u79 79),Z1389,Z1389⟩,⟨(R (R Z2081 u72 72) u103 103),Z6560,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2868,(R Z7445 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u44 Z574 44),Z4370,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1485 93),Z5385,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z6800,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7633 u24 24) u88 88),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z962,Z4680,Z962,Z962⟩,⟨Z1735,(R Z5626 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,Z7733,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3823,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1198 u88 88),(R (R Z5197 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨Z2762,Z7314,Z2762,Z2762⟩⟩,⟨⟨Z459,(R (R Z4212 u15 15) u79 79),Z459,Z459⟩,⟨Z1411,(R (R Z5273 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2171,Z6664,Z2171,Z2171⟩,⟨(R u113 Z2927 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4464,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z5433,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R Z6825 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3198,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z992,(R (R Z4930 u15 15) u79 79),Z992,Z992⟩,⟨Z1787,Z5710,Z1787,Z1787⟩,⟨(R u113 Z2552 113),(R Z7074 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7774,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7785,(R u65 Z19 65)⟩,⟨Z1003,Z4939,Z1003,Z1003⟩,⟨Z1801,(R Z5727 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2557 113),Z7086,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z177,Z3830,Z177,Z177⟩,⟨(R u29 Z1261 29),(R (R Z5202 u15 15) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,Z6288,Z1968,Z1968⟩,⟨Z2770,(R (R Z7335 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z483,(R (R Z4220 u15 15) u79 79),Z483,Z483⟩,⟨Z1416,(R (R Z5280 u15 15) u79 79),Z1416,Z1416⟩,⟨(R Z2183 u108 108),Z6692,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,Z7490,Z2942,Z2942⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4492,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5454,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6830,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,(R (R Z7657 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7841 u64 64),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),Z4967,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z5772,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z7120,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,(R (R Z5222 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2030,Z6440,Z2030,Z2030⟩,⟨Z2787,(R Z7376 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z509,(R (R Z4247 u15 15) u79 79),Z509,Z509⟩,⟨(R u60 Z1432 60),(R (R Z5305 u15 15) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,Z6759,Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R Z7521 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5526,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6853,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R Z3316 u124 124),(R (R Z7680 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z4997,Z1102,Z1102⟩,⟨Z1854,(R Z5828 u103 103),Z1854,Z1854⟩,⟨Z2667,Z7170,Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4080,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1358,(R (R Z5240 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u8 Z2048 8),Z6500,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7430 u24 24) u80 80) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z563 u79 79),Z4326,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R Z1464 u124 124),Z5357,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6782 u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z930,Z4616,Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5587,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,Z7702,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z5031 u103 103),Z1167,Z1167⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨Z2734,(R Z7286 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),(R (R Z4194 u15 15) u79 79),(R (R u8 Z377 8) u24 24),(R (R u8 Z377 8) u24 24)⟩,⟨Z1394,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z6588,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z7455 u80 80),Z2877,Z2877⟩⟩,⟨⟨Z579,Z4416,Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z5392 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6808,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7639 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z4715,Z979,Z979⟩,⟨Z1751,Z5645,Z1751,Z1751⟩,⟨(R u49 Z2525 49),(R Z7008 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3509,Z7742,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7794,(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),Z4946,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R Z7107 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,⟨(R u93 Z1292 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R Z6328 u80 80),Z1973,Z1973⟩,⟨Z2774,Z7344,Z2774,Z2774⟩⟩,⟨⟨Z489,(R (R Z4226 u15 15) u79 79),Z489,Z489⟩,⟨(R u60 Z1420 60),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,(R Z6708 u64 64),Z2187,Z2187⟩,⟨(R u60 Z2958 60),(R (R Z7501 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4522 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),(R Z5465 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6837,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7662 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7852 u64 64),(R u1 Z42 1)⟩,⟨(R Z1041 u88 88),Z4972,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1832 44),(R Z5792 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R Z7127 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3884,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1343,(R (R Z5226 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u8 Z2034 8),(R (R Z6452 u24 24) u88 88),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2797,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z536,Z4276,Z536,Z536⟩,⟨Z1442,Z5322,Z1442,Z1442⟩,⟨(R Z2239 u108 108),(R (R Z6767 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2998 u124 124),(R Z7538 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z894,Z4582,Z894,Z894⟩,⟨(R Z1629 u64 64),Z5537,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2469,Z6859,Z2469,Z2469⟩,⟨Z3333,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),(R Z5004 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1863,Z5845,Z1863,Z1863⟩,⟨(R Z2676 u124 124),Z7177,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4091 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1369,(R (R Z5245 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2067,Z6524,Z2067,Z2067⟩,⟨Z2846,(R Z7435 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z567,(R Z4338 u103 103),Z567,Z567⟩,⟨(R u29 Z1471 29),(R Z5374 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6788 u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R Z3051 u127 127),Z7589,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z934,(R Z4636 u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3422,Z7708,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5037,Z1187,Z1187⟩,⟨Z1945,(R Z6100 u64 64),Z1945,Z1945⟩,⟨Z2750,(R Z7299 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4199 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R Z5264 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u44 Z2140 44),Z6608,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2887,(R (R Z7460 u64 64) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u44 Z583 44),(R Z4440 u103 103),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5401,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2319 109),Z6815,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7643 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z983,(R (R Z4923 u15 15) u79 79),Z983,Z983⟩,⟨Z1760,Z5666,Z1760,Z1760⟩,⟨(R u49 Z2529 49),Z7059,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,(R Z7747 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7808,(R u65 Z27 65)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨(R u44 Z1820 44),Z5757,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1307,(R (R Z5212 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1978,(R (R Z6353 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2778,Z7351,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4232 u15 15) u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1424,(R (R Z5292 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u44 Z2198 44),(R Z6733 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2965,(R (R Z7506 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u8 Z794 8),Z4540,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1555 29),Z5475,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6842,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3305,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4979,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),Z5798,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2645 60),Z7143,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4055 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1348,(R (R Z5230 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u8 Z2039 8),(R (R Z6472 u24 24) u88 88),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2810,(R Z7412 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z547,Z4286,Z547,Z547⟩,⟨Z1450,Z5335,Z1450,Z1450⟩,⟨(R u44 Z2244 44),Z6771,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7567 u24 24) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z907,Z4596,Z907,Z907⟩,⟨Z1639,(R Z5559 u103 103),Z1639,Z1639⟩,⟨(R (R Z2484 u80 80) u108 108),Z6872,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3341,Z7688,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5016,Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z5988,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7197 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4099,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1382,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1382,Z1382⟩,⟨(R (R Z2078 u72 72) u103 103),Z6548,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7441 u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z571,Z4356,Z571,Z571⟩,⟨(R u29 Z1477 29),(R Z5382 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2264 44),(R (R Z6794 u24 24) u88 88),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7618,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z958,Z4666,Z958,Z958⟩,⟨Z1712,Z5613,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7721,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3799,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1195 u88 88),(R (R Z5194 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,(R (R Z6188 u24 24) u88 88),Z1951,Z1951⟩,⟨Z2756,(R (R Z7308 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4208 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R Z5270 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u44 Z2152 44),(R Z6628 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2892 u88 88),(R Z7466 u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z594,Z4450,Z594,Z594⟩,⟨(R u29 Z1504 29),Z5413,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3183 u61 61),(R (R Z7648 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z988,(R (R Z4927 u15 15) u79 79),Z988,Z988⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,(R Z7762 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7817 u64 64),(R u65 Z31 65)⟩,⟨Z1030,Z4959,Z1030,Z1030⟩,⟨Z1824,(R Z5764 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R (R Z5216 u15 15) u79 79),Z1329,Z1329⟩,⟨Z1996,Z6408,Z1996,Z1996⟩,⟨Z2783,Z7367,Z2783,Z2783⟩⟩,⟨⟨Z501,(R (R Z4238 u15 15) u79 79),Z501,Z501⟩,⟨(R u60 Z1428 60),(R (R Z5298 u15 15) u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2230,Z6743,Z2230,Z2230⟩,⟨Z2989,(R (R Z7510 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4558 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5499,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6847 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7676 u24 24) u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z4986,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5809,Z1847,Z1847⟩,⟨Z2660,Z7161,Z2660,Z2660⟩⟩,⟨⟨(R Z296 u72 72),Z4070,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1354,(R (R Z5236 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u8 Z2043 8),(R (R Z6485 u24 24) u88 88),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2835 u127 127),(R (R (R Z7425 u24 24) u80 80) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z559 u79 79),Z4316,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1460,Z5345,Z1460,Z1460⟩,⟨(R u44 Z2249 44),Z6777,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3018 63),(R (R Z7572 u24 24) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z922,Z4607,Z922,Z922⟩,⟨(R Z1655 u80 80),Z5572,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2491 49),(R Z6880 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z7697,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z5025,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z368 8),Z4114,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1390,(R (R Z5254 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u109 Z2110 109),Z6564,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,(R Z7447 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u44 Z575 44),Z4374,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1486 93),Z5386,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6801,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),(R (R Z7634 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z967,Z4687,Z967,Z967⟩,⟨Z1736,Z5632,Z1736,Z1736⟩,⟨(R u113 Z2521 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7735,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3825,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1199 u88 88),(R (R Z5198 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R (R Z6248 u24 24) u88 88),Z1962,Z1962⟩,⟨Z2763,(R (R Z7320 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z462,(R (R Z4214 u15 15) u79 79),Z462,Z462⟩,⟨Z1412,(R (R Z5275 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2172,Z6668,Z2172,Z2172⟩,⟨(R u113 Z2928 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4475,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5437,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3199,(R (R Z7652 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z993,(R (R Z4931 u15 15) u79 79),Z993,Z993⟩,⟨Z1788,(R Z5717 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2553 113),(R Z7076 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,(R Z7775 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7786 u64 64),(R u65 Z20 65)⟩,⟨Z1004,Z4940,Z1004,Z1004⟩,⟨(R Z1812 u103 103),(R Z5728 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z7091,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,Z3831,Z181,Z181⟩,⟨(R u93 Z1281 93),(R (R Z5203 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,(R (R (R Z6304 u24 24) u80 80) u88 88),Z1969,Z1969⟩,⟨Z2771,(R (R Z7340 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R Z485 u14 14),(R (R (R Z4222 u15 15) u79 79) u103 103),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1417 60),(R (R Z5281 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2184 u108 108),Z6696,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z714 78),Z4506,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5456 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2357 109),Z6831,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R (R Z7658 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z7842 u64 64),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z4968,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1829 44),Z5784,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z7122,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3881,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1336,(R (R Z5223 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2031,Z6444,Z2031,Z2031⟩,⟨(R u63 Z2792 63),Z7386,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z512,(R (R Z4248 u15 15) u79 79),Z512,Z512⟩,⟨(R u60 Z1433 60),(R (R Z5308 u15 15) u79 79),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2236 u108 108),(R Z6763 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2995 u124 124),Z7533,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4574,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨Z2435,(R Z6855 u64 64),Z2435,Z2435⟩,⟨Z3318,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨Z1856,(R Z5830 u103 103),Z1856,Z1856⟩,⟨Z2670,(R Z7171 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4084,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1359,(R (R Z5241 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u8 Z2049 8),Z6504,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2840,(R (R (R Z7431 u24 24) u80 80) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z564 u79 79),Z4332,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1465 u124 124),Z5358,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u44 Z2255 44),(R Z6783 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7579,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z931,(R Z4623 u103 103),Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5593,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,Z7703,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),(R Z5032 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,(R Z6028 u64 64),Z1936,Z1936⟩,⟨Z2736,(R (R (R Z7295 u24 24) u80 80) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),(R (R Z4195 u15 15) u79 79),(R (R u8 Z378 8) u24 24),(R (R u8 Z378 8) u24 24)⟩,⟨Z1395,(R (R Z5261 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2128 109),Z6592,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,(R Z7456 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u44 Z580 44),Z4424,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1493 93),(R Z5393 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6810,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7640 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4716,Z980,Z980⟩,⟨Z1752,(R Z5655 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2526 49),(R Z7026 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,Z7743,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7796 u64 64),(R u65 Z24 65)⟩,⟨Z1017,Z4947,Z1017,Z1017⟩,⟨(R Z1817 u103 103),Z5745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7108 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3860,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,(R Z6332 u80 80),Z1974,Z1974⟩,⟨Z2775,Z7345,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4227 u15 15) u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1421,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1421,Z1421⟩,⟨(R Z2188 u108 108),(R Z6712 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z2959 60),(R (R Z7502 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4524 u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5466,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2361 109),(R Z6838 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7663 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z4974,Z1042,Z1042⟩,⟨(R u44 Z1833 44),(R Z5794 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),Z7129,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3885,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1344,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1344,Z1344⟩,⟨Z2036,(R (R Z6456 u24 24) u88 88),Z2036,Z2036⟩,⟨(R u63 Z2801 63),(R Z7400 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z541,Z4277,Z541,Z541⟩,⟨Z1444,Z5323,Z1444,Z1444⟩,⟨(R Z2240 u108 108),Z6768,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨Z901,Z4584,Z901,Z901⟩,⟨(R (R Z1630 u24 24) u64 64),Z5538,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2475,Z6860,Z2475,Z2475⟩,⟨Z3335,(R (R Z7685 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z5007,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u108 108),Z5964,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2678 u124 124),(R Z7187 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4092 u103 103),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1370,(R (R Z5247 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2068,Z6528,Z2068,Z2068⟩,⟨Z2852,(R Z7436 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z568,(R Z4340 u103 103),Z568,Z568⟩,⟨(R u29 Z1473 29),Z5375,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6789 u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 Z3054 60),Z7599,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3424,Z7709,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z5047,Z1191,Z1191⟩,⟨Z1947,(R (R Z6124 u24 24) u88 88),Z1947,Z1947⟩,⟨Z2752,(R Z7303 u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4202 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5266 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u44 Z2149 44),Z6612,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2889 u88 88),(R Z7462 u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u44 Z584 44),Z4442,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1500,Z5404,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7644 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z984,(R (R Z4924 u15 15) u79 79),Z984,Z984⟩,⟨Z1761,Z5668,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z7060,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3533,Z7754,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7813,(R u65 Z28 65)⟩,⟨Z1024,Z4955,Z1024,Z1024⟩,⟨Z1821,(R Z5761 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z7113 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1321,(R (R Z5213 u15 15) u79 79),Z1321,Z1321⟩,⟨Z1983,(R (R Z6356 u24 24) u88 88),Z1983,Z1983⟩,⟨Z2780,(R Z7352 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4234 u15 15) u79 79),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1425,(R (R Z5293 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u44 Z2199 44),(R (R Z6736 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2978,(R (R Z7507 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z795 8),Z4546,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5476,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6843,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3306,(R (R Z7673 u24 24) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4980,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5800,Z1837,Z1837⟩,⟨(R u60 Z2646 60),Z7148,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4056 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1349,(R (R Z5231 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u8 Z2040 8),(R (R Z6476 u24 24) u88 88),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2817,(R Z7413 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z548,Z4288,Z548,Z548⟩,⟨Z1451,Z5340,Z1451,Z1451⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6773,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7568 u24 24) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z908,Z4599,Z908,Z908⟩,⟨Z1645,(R Z5560 u103 103),Z1645,Z1645⟩,⟨(R Z2485 u80 80),(R Z6873 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3351,Z7689,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),Z5017,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u108 108),Z5992,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z362 8),Z4104,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1383,(R (R Z5251 u15 15) u79 79),Z1383,Z1383⟩,⟨(R (R Z2079 u72 72) u103 103),Z6552,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7443 u64 64) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u44 Z572 44),Z4362,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5383,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),Z6795,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),Z7621,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z959,Z4668,Z959,Z959⟩,⟨Z1733,Z5615,Z1733,Z1733⟩,⟨(R u113 Z2517 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,Z7724,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3811,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R Z1196 u88 88),(R (R Z5195 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,Z6192,Z1954,Z1954⟩,⟨Z2758,Z7309,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4210 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z5271 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2156,Z6656,Z2156,Z2156⟩,⟨Z2893,(R (R Z7467 u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z599,Z4454,Z599,Z599⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3195,(R (R Z7649 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z989,(R (R Z4928 u15 15) u79 79),Z989,Z989⟩,⟨Z1770,Z5694,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z7072 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3543,Z7770,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,Z7834,(R u65 Z32 65)⟩,⟨Z1031,Z4961,Z1031,Z1031⟩,⟨Z1825,(R Z5766 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R (R Z5217 u15 15) u79 79),Z1330,Z1330⟩,⟨Z1998,Z6412,Z1998,Z1998⟩,⟨Z2784,(R Z7369 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4239 u15 15) u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1429 60),(R (R Z5299 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2231,Z6748,Z2231,Z2231⟩,⟨Z2990,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5501,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6848,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7677 u24 24) u64 64) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),Z4991,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R Z5817 u103 103),Z1848,Z1848⟩,⟨Z2661,Z7163,Z2661,Z2661⟩⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨Z1355,(R (R Z5237 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2044,(R (R Z6488 u24 24) u88 88),Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R (R (R Z7426 u24 24) u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z560 u79 79),Z4318,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1461 u124 124),Z5347,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6778 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3041,(R (R Z7574 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z923,Z4608,Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),Z5573,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R Z6882 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7699,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5027,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7239,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z371 8),Z4116,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1391,(R (R Z5256 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u109 Z2115 109),(R Z6568 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R Z7451 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z576,Z4382,Z576,Z576⟩,⟨(R u93 Z1488 93),Z5388,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),(R Z6805 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7635 u24 24) u88 88),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z968,Z4688,Z968,Z968⟩,⟨Z1737,Z5633,Z1737,Z1737⟩,⟨Z2522,Z6983,Z2522,Z2522⟩,⟨Z3503,Z7736,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z165,Z3826,Z165,Z165⟩,⟨Z1200,(R (R Z5199 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1963,Z6252,Z1963,Z1963⟩,⟨Z2764,Z7326,Z2764,Z2764⟩⟩,⟨⟨Z475,(R (R Z4215 u15 15) u79 79),Z475,Z475⟩,⟨Z1413,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1413,Z1413⟩,⟨Z2179,Z6676,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4476,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),(R (R Z6827 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R (R Z7654 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z997,(R (R Z4932 u15 15) u79 79),Z997,Z997⟩,⟨Z1789,Z5719,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z7078 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3568,Z7782,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34839 ok34839)
