import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 123157382692916) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 1130538757541249062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908967) (lf 140750776483872) (lf 1908967) (lf 1908967))) (node (node (lf 2885787659) (lf 954846689523949592) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 794705) (lf 1071965573368102982) (lf 794705) (lf 794705)) (node (lf 13724936101522781667380) (lf 1071984262045827120) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 99516071190661) (lf 864790095440904244) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 747682759690207244) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 17180131336) (lf 761883) (lf 761883)) (lf 14020088513050138345532)) (node (node (lf 18143888187405) (lf 8264961083723387158552) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1098963531296833558) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 1098959680723746836) (lf 942183) (lf 942183)) (lf 3326231))) (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 116561655005256) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 138004547862576) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389500973) (lf 936838887815643172) (lf 8389500973) (lf 8389500973))) (node (node (lf 95118293049483) (lf 954852741669879836) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 8265096213702441074752) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433429) (lf 140751448268880) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 1153051259327840312) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777027746147745798) (lf 1008913531800387648) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 698139315632504846) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 1071957873766367240) (lf 2056395) (lf 2056395)) (lf 140204310388959)) (node (node (lf 1297089473536073752) (lf 117658213859356) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12953575599) (lf 138004279394336) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 140747554947094) (lf 1990819) (lf 1990819)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3162487) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 6715398563727063498796) (lf 1433647) (lf 1433647)) (node (lf 127557309112516) (lf 1062950677531951160) (lf 127557309112516) (lf 127557309112516)) (node (lf 139654017663206) (lf 8781587017975575740452) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745222791) (lf 13423108168) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 10402136072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 1108015261108060268) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421719) (lf 9076861042636729712710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870385950048390) (lf 1008923977362178134) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 140747891392526) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 140751447654408) (lf 14832803997) (lf 14832803997)) (lf 3162371)) (node (node (lf 12148056197) (lf 8265006121918684200988) (lf 12148056197) (lf 12148056197)) (node (lf 106115624304824) (lf 1130512369127571492) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1153035863883120662) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 8265096202707324796972) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990906280788394124) (lf 1130533261996294212) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1657385143260479568) (lf 1107986671322202160) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 138004279394312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167513) (lf 1071938082556772360) (lf 5839167513) (lf 5839167513)) (lf 140753999134952)) (node (node (lf 2214797321) (lf 100065759117336) (lf 2214797321) (lf 2214797321)) (node (lf 2056363) (lf 1071941933398343700) (lf 2056363) (lf 2056363)) (node (lf 6510338081) (lf 1153030365653811212) (lf 6510338081) (lf 6510338081)) (lf 3260681)) (node (node (lf 12282290311) (lf 138550008840236) (lf 12282290311) (lf 12282290311)) (node (lf 11953940559313576148996) (lf 1130504672680280102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 130849266073632) (lf 7986798631) (lf 7986798631)) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3293529) (lf 155655) (lf 155655)) (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 101165472088112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908937) (lf 1071986461069115424) (lf 1908937) (lf 1908937))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 8265006135112823734324) (lf 16308953267) (lf 16308953267)) (node (lf 1843409) (lf 1107994370387132486) (lf 1843409) (lf 1843409)) (node (lf 16443662549) (lf 140753461166128) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 1008905283517022260) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 882790748511567884) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827037) (lf 140748494503944) (lf 1827037) (lf 1827037)) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280076) (lf 8265006119719660945432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 137999715434528) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 7674584206371291693076) (lf 1892581) (lf 1892581)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 139651399532616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047094345) (lf 138005084799024) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590573) (lf 1098968476816900132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 11543273516) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 9371954901322555981888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1071984265065775208) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386258998) (lf 8707755023276515573828) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 100615582834835) (lf 954873085252239432) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 85221681004558) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 1044942872669356040) (lf 6510321749) (lf 6510321749)) (lf 9445881521099733975230)) (node (node (lf 417827) (lf 7379472334386467536924) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 135250333057056) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 891795194289455126) (lf 7852597349) (lf 7852597349)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 7379508371979579588652) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 1107986673805738040) (lf 1663115) (lf 1663115)) (node (lf 139654017630382) (lf 8781695104366632828964) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13959807116) (lf 14227767363) (lf 13959807116) (lf 13959807116)) (node (lf 9002857885867424645268) (lf 137999849668616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1130537662861443182) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 8707908152260916215888) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1677910037) (lf 1144052854756982908) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 1130494775867523092) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1099009158747635720) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 125906229502117) (lf 9371900838335818137628) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 1130531060825522212) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1153052356557783062) (lf 16443547813) (lf 16443547813)) (lf 3309881))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 7822230230848925761582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472298741900) (lf 1130537660042870852) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1657384043480219696) (lf 1044942872669356080) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 29139004465157) (lf 963864889196724268) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 138004682096648) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256201) (lf 828744798566531080) (lf 6510256201) (lf 6510256201)) (lf 140753999036600)) (node (node (lf 101165338640532) (lf 117657945423896) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 1130493676490096662) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490641) (lf 738668407435853838) (lf 141302345490641) (lf 141302345490641)) (lf 3490059)) (node (node (lf 8486322024707295297670) (lf 105564793733166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 1130512369261789222) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 1044936275599491104) (lf 15638257863) (lf 15638257863)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 108862053597232) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 1108016358136594464) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957888517) (lf 10469269532) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339638579237) (lf 8265096207105371308084) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 1044949473161969744) (lf 16309199059) (lf 16309199059)) (node (lf 16980549861) (lf 1153029269094957112) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309074) (lf 900819991971561526) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 1130531059214909452) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 108856349163528) (lf 1810587) (lf 1810587)) (lf 14093884496544902529118)) (node (node (lf 990895282651873428) (lf 9298167903037351002136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 101165472088096) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1153030366190682132) (lf 1925351) (lf 1925351)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 139652204838996) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 17181138992) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1153022670682914852) (lf 1957999) (lf 1957999))) (node (node (lf 1417357) (lf 12080930868) (lf 1417357) (lf 1417357)) (node (lf 134702322573477) (lf 9298167936022699835476) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 1108013062084804712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 1153030369411907652) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782161559) (lf 1144024269602144328) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581241) (lf 891797947900542990) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 1107993268392067080) (lf 6241820701) (lf 6241820701)) (lf 17249067233)) (node (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 35737953509409) (lf 17180876832) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693605) (lf 1107967979624464406) (lf 7315693605) (lf 7315693605)) (lf 3506479))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 34637770711055) (lf 7084369473998944649260) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832771269) (lf 140754334187576) (lf 14832771269) (lf 14832771269)) (node (lf 7449976881) (lf 7305793449980110340134) (lf 7449976881) (lf 7449976881))) (node (node (lf 1204243) (lf 15033172003) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 138001057775624) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 140754334679156) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 1153055658985029712) (lf 16577896633) (lf 16577896633))) (node (node (lf 1677910025) (lf 7379400274593406222360) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 882790749048438804) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 1153003977374351372) (lf 778327) (lf 778327)) (lf 3416479)) (node (node (lf 56628540203047) (lf 95669054717996) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 1130534359360454692) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1062939679260966944) (lf 7449944167) (lf 7449944167)) (lf 3473723))) (node (node (node (lf 1188963496369373188) (lf 774708756306296856) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362477615) (lf 8264961095818015064110) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 140750642700356) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 1044943972181000240) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 864786796906020910) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 138005219033096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054145634376) (lf 140747554865160) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 2072827)) (node (node (lf 12349284500) (lf 7822194189957278826520) (lf 12349284500) (lf 12349284500)) (node (lf 4094074925) (lf 882790749182656534) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 9076861011850404134926) (lf 140752589668572) (lf 140752589668572)) (lf 3244301)) (node (node (lf 15637880997) (lf 123156980039726) (lf 15637880997) (lf 15637880997)) (node (lf 1630279) (lf 1130531060959739942) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1107986671322202144) (lf 16040911015) (lf 16040911015)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 117660629778496) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528713) (lf 127553751547952) (lf 4899528713) (lf 4899528713)) (node (lf 8389501035) (lf 7674593222366639472676) (lf 8389501035) (lf 8389501035))) (node (node (lf 1206988891270258692) (lf 774708756574732316) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 64324987412517) (lf 8265096208204882935862) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 1071971070926241872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 8707800052675719594040) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 1130537656284774412) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 882806686598234120) (lf 1826971) (lf 1826971)) (lf 115457101795695841518534718)) (node (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309039) (lf 108862053597216) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 828744798566613014) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 138553498501216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114362699792580) (lf 891813891691561016) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523735147) (lf 7674737337554715590692) (lf 8523735147) (lf 8523735147))) (node (node (lf 11611119757) (lf 12885426211) (lf 11611119757) (lf 11611119757)) (node (lf 134702591025301) (lf 85221546491912) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130534364192292972) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1153052359644790852) (lf 17114783927) (lf 17114783927))) (node (node (lf 963853893275631750) (lf 1008922877850550356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499763) (lf 1062934733740933134) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 1062958370958917640) (lf 16980386013) (lf 16980386013)) (lf 17249050817)) (node (node (lf 10773348927598900822020) (lf 8264961085922410414108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779502624) (lf 137999715532836) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906709733) (lf 8781478923887937257494) (lf 15906709733) (lf 15906709733)) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 8265006130714777223212) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611397) (lf 1130517868833275972) (lf 15906611397) (lf 15906611397)) (node (lf 7315726417) (lf 9076861025044543668262) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 138001997414408) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 882783596853706760) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 9076897092324469669996) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759285257) (lf 9371648634557661675544) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 936833944576983060) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1153011673955860492) (lf 17114603743) (lf 17114603743)) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 109962706092076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 140748495478820) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 140748628738080) (lf 7986864231) (lf 7986864231)) (lf 3375425))) (node (node (node (lf 1188989885655097350) (lf 864774695835664408) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3691421747) (lf 9371846805035894243374) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407022094) (lf 1044943975603830854) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727329415253) (lf 1044949469739221040) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 698139315498287116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054011318296) (lf 108856349032456) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 2072701)) (node (node (lf 1286299) (lf 9297942723055982067736) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 1130531059885998102) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 828743699054985236) (lf 843877) (lf 843877)) (lf 3195157)) (node (node (lf 127555698213028) (lf 105565196386356) (lf 127555698213028) (lf 127555698213028)) (node (lf 56630687883271) (lf 1130534359494672422) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266164902) (lf 1107993268392067104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 3154468875) (lf 138550545711156) (lf 3154468875) (lf 3154468875)) (node (lf 963880284776317062) (lf 140748628738075) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 1107999865461932064) (lf 15638257865) (lf 15638257865))) (node (node (lf 80396297311661228071944203) (lf 954870333587488792) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12148170899) (lf 7379562419573154644020) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1130534361642156102) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 1071986461069115440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235077) (lf 900818892459933748) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 1130494775330652172) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 90163174998024) (lf 778267) (lf 778267)) (lf 114852565098911132447113276)) (node (node (lf 33537319477261) (lf 9297978751853001097240) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980123837) (lf 1107970730551590934) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 1107966880112705556) (lf 843843) (lf 843843)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 117661166649416) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 130852286480432) (lf 7047028805) (lf 7047028805)) (node (lf 16980484331) (lf 1044925280483147812) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 1008895937198424092) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299813) (lf 9298113881832055013440) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 140754334384208) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1153055657374416952) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238889312274) (lf 1135012670153392192) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12953526453) (lf 698140415144149006) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 140749836845064) (lf 1663131) (lf 1663131)) (lf 140203773386943)) (node (node (lf 303139) (lf 123155772080156) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 129752774836256) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 738672805482364950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 7379481350381815316524) (lf 26941189349415) (lf 26941189349415)) (node (lf 876619) (lf 1130533261190987832) (lf 876619) (lf 876619)) (node (lf 1144045712696983726) (lf 9002947946860493013028) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667109314694) (lf 13422362691) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 90170355646472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 1108015258960576620) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421687) (lf 1153051260267364422) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 1144031961552699459) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 140754333843470) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 1071986461069115400) (lf 2072797) (lf 2072797)) (lf 3187075)) (node (node (lf 15369412773) (lf 9371846795140289593372) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 936838892849070116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1153049058022850582) (lf 15906676933) (lf 15906676933)) (lf 3178809))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 8265105209906579554348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062963874826322060) (lf 1071964473856475204) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1657385143260479536) (lf 140749836845104) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 129752774836232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510272585) (lf 140747420631048) (lf 6510272585) (lf 6510272585)) (lf 1153056760913526968)) (node (node (lf 3825475609) (lf 105563317338136) (lf 3825475609) (lf 3825475609)) (node (lf 2056347) (lf 1098963531162615828) (lf 2056347) (lf 2056347)) (node (lf 53332555735073) (lf 9076861010750892507148) (lf 53332555735073) (lf 53332555735073)) (lf 3293449)) (node (node (lf 15503646887) (lf 139649520484396) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 882796796832153638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 134148203610144) (lf 6912794663) (lf 6912794663)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3342681) (lf 548871) (lf 548871)) (node (lf 15772000427) (lf 116560447045686) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 138001057775664) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1099008059235991584) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 1134996726496591896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 7896107282434980642868) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 1130538759688732742) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 140753998102576) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 1135006073083625524) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 891797947766325260) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810643) (lf 140748628738056) (lf 1810643) (lf 1810643)) (lf 9445872513899808129212)) (node (node (lf 85837127663780156267462668) (lf 7896107267041817853976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 91269867290656) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 828743699055116308) (lf 1925349) (lf 1925349)) (lf 3244321))) (node (node (node (lf 872488965) (lf 3260777) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 117661971955796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416009) (lf 135250333057072) (lf 5436416009) (lf 5436416009)) (node (lf 15906676909) (lf 1107975676205858852) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155205) (lf 13087637548) (lf 1155205) (lf 1155205)) (node (lf 93091568025196665124454420) (lf 9298122893429356281928) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 1130534363923857512) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 8781541999571487998020) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879251) (lf 963880284506996808) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 828747553117241358) (lf 1515701) (lf 1515701)) (node (lf 8389402717) (lf 1062957271447273480) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318)) (node (node (lf 1351843) (lf 7822194192156302082076) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656622) (lf 135248185573408) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258181) (lf 1044917583901753366) (lf 7047258181) (lf 7047258181)) (lf 3359023))) (node (node (node (lf 882795696851353733) (lf 3449251) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 61026184060967) (lf 7822230229749414133804) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415749) (lf 1130538758749208632) (lf 14027415749) (lf 14027415749)) (node (lf 1144045712696983726) (lf 9076861023945032040484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13959807116) (lf 14228676692) (lf 13959807116) (lf 13959807116)) (node (lf 1499191) (lf 10402267144) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1108016360619688046) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 8781695128555888640080) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 18143619768329) (lf 85772107743256) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548459) (lf 85222083657748) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 140753461166088) (lf 6510338135) (lf 6510338135)) (lf 3293443)) (node (node (lf 8412526040113556504708) (lf 9371909845535072895004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441906360) (lf 1062939682415673380) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 90163174998048) (lf 15369543845) (lf 15369543845)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 734172511369134104) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 8264952088618760306734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6376005703) (lf 1107993270875504708) (lf 6376005703) (lf 6376005703)) (node (lf 7986913395) (lf 1071964470836232240) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 134150821412872) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256153) (lf 891795194289242120) (lf 6510256153) (lf 6510256153)) (lf 140753864818872)) (node (node (lf 10268885140) (lf 123155503644696) (lf 10268885140) (lf 10268885140)) (node (lf 4362575917) (lf 747682760361295894) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474257) (lf 140747018207246) (lf 141302345474257) (lf 141302345474257)) (lf 3522827)) (node (node (lf 12416508069) (lf 109962840309806) (lf 12416508069) (lf 12416508069)) (node (lf 13490495621) (lf 936839992360697894) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 1062950674377408544) (lf 15638257831) (lf 15638257831)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 139650191573046) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 138001997414448) (lf 5436416071) (lf 5436416071)) (node (lf 16040943787) (lf 1108019656671526944) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997285959254020) (lf 10940022812) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579221) (lf 9298167918430513791028) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 1130531063778312272) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 8560181064089500958776) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 900827140072210486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 1062934733606715404) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 114354578391048) (lf 1827027) (lf 1827027)) (lf 14093884496544902529086)) (node (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 138001057775648) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1153035863748902932) (lf 1990887) (lf 1990887)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 123159664394326) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 17181925424) (lf 128106595147973) (lf 128106595147973)) (node (lf 1040495) (lf 7305793448880598712356) (lf 1040495) (lf 1040495))) (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447589) (lf 9298167937122211463254) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 1130538761970434152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 8560226106682844512324) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145171) (lf 963886874261880899) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 936833944174329870) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 140750642249736) (lf 8389369885) (lf 8389369885)) (lf 17249067201)) (node (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 17181925408) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 140747555078166) (lf 7852564549) (lf 7852564549)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 8264961094718503436332) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513093) (lf 891820488761327684) (lf 15906513093) (lf 15906513093)) (node (lf 7449944145) (lf 1153029267886997542) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 107762541953032) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 140753998143606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001705) (lf 8781713156148537688168) (lf 17249001705) (lf 17249001705))) (node (node (lf 3825410071) (lf 7822122132363240767512) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 1130511268542185492) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1107962482066194444) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 10846928735012479320070) (lf 98967589650476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 1098968479434702884) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1107975676205760544) (lf 7986815079) (lf 7986815079)) (lf 3506491))) (node (node (node (lf 9740205143286557491204) (lf 810737553325326360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 9371765740242601426990) (lf 4362477613) (lf 4362477613)) (node (lf 7449665551) (lf 140754334285892) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 1071965570347876400) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235091) (lf 878307492130979886) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 17181138952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634328) (lf 3221487624) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2089211)) (node (node (lf 1269787) (lf 8264916047727113371672) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1130511268676403222) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 675621310113693716) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453)) (node (node (lf 12349391012) (lf 138550143057966) (lf 12349391012) (lf 12349391012)) (node (lf 5839069255) (lf 1062940781927301158) (lf 5839069255) (lf 5839069255)) (node (lf 16577781959) (lf 140749836845088) (lf 16577781959) (lf 16577781959)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 123158187999296) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 138004279394352) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 828752495148138532) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537246859) (lf 864780749122306076) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 9298167919530025418806) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1130534362313244752) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 8781587028970692018232) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447000599) (lf 963875879145463872) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 1107970729880502284) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 891813885987192840) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 53330676293661) (lf 105563585773596) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341879) (lf 138001997414432) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 891795194289324054) (lf 1925315) (lf 1925315)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 139653010145376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249747652) (lf 1130512370469748792) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735087) (lf 1153030367264423972) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 85221680726024) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151175) (lf 1099008061853302892) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 1153055658179723332) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198226) (lf 1135023665269669972) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499755) (lf 1071941932995690510) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 1098987168514752520) (lf 15101304989) (lf 15101304989)) (lf 141304224555201)) (node (node (lf 12148121765) (lf 7379562406379015110684) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238511067168) (lf 828752501791981604) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443580645) (lf 1153022669743390742) (lf 16443580645) (lf 16443580645)) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 105015105872015) (lf 9298023798844391161900) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832672909) (lf 1044942876092203076) (lf 14832672909) (lf 14832672909)) (node (lf 7315726385) (lf 882806686598234160) (lf 7315726385) (lf 7315726385))) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 114359611817992) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 140747017928712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 1153056760375722092) (lf 17248985273) (lf 17248985273))) (node (node (lf 1677893641) (lf 94568200896536) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 1044920335634071572) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1153012773467504652) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 12282355879) (lf 116559775957036) (lf 12282355879) (lf 12282355879)) (node (lf 1728707) (lf 140754334023716) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 101158828245024) (lf 7449927751) (lf 7449927751)) (lf 3408193))) (node (node (node (lf 1188989885655097348) (lf 878307490654584856) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3557187603) (lf 9298167915131978907694) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1130531063107223622) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 1062963868517138480) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86321931657349) (lf 1135002774548742190) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 698140415009931276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 127550328406024) (lf 778333) (lf 778333)) (lf 14020088513050675347548)) (node (node (lf 1269907) (lf 7379508360984463310872) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 1062934734277804054) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 936830091722489876) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 15570763942) (lf 109963242962996) (lf 15570763942) (lf 15570763942)) (node (lf 98531217821732469624815622) (lf 1098969578946330662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 140750642249760) (lf 1908841) (lf 1908841)) (lf 3490127))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 7181033515) (lf 139650057355316) (lf 7181033515) (lf 7181033515)) (node (lf 1035937878814244998) (lf 140748629696550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241481) (lf 140751447654432) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 963859940656201752) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 7822284277342989189172) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 1098987171132375110) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101521842143284) (lf 1108015258624950320) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117110136316053) (lf 900827139937992756) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 85221546786828) (lf 35737953542169) (lf 35737953542169)) (node (lf 614427) (lf 936838887815544840) (lf 614427) (lf 614427)) (lf 141304224719085)) (node (node (lf 51129505521677) (lf 7822284261949826400280) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685058221) (lf 140747891458070) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 140747420729364) (lf 942147) (lf 942147)) (lf 3391773))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 123158724870216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899512329) (lf 138004682096688) (lf 4899512329) (lf 4899512329)) (node (lf 15906726061) (lf 1062939679261065252) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988683) (lf 1134996726765027356) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 8265105220901695832128) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 1062977065811017832) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 7674737355146901635140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 1144019869408149568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 738675560569667598) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 891820483057057800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 138548935098396) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 130852286480416) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7674584207470803320854) (lf 1876069) (lf 1876069)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3277175) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349391) (lf 8264925065921484406828) (lf 26941189349391) (lf 26941189349391)) (node (lf 614411) (lf 1071957876786708536) (lf 614411) (lf 614411)) (node (lf 131407344877742) (lf 9076734923155465437220) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14026924173) (lf 13423370312) (lf 14026924173) (lf 14026924173)) (node (lf 9002839869819446395028) (lf 137999715434504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130538762238869612) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 1153052359779008582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13745439023113) (lf 1135030262339436640) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 738675560972320788) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 1108015258624950280) (lf 1810589) (lf 1810589)) (lf 3195139)) (node (node (lf 15369281669) (lf 8265096193911231774748) (lf 15369281669) (lf 15369281669)) (node (lf 1153027620231151800) (lf 1130517866685792292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 9076861016248450646038) (lf 15906676901) (lf 15906676901)) (lf 3211577))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 9298167914032467279916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472298791052) (lf 1130534361507938372) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1657385143260282928) (lf 891820483057057840) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46731190542357) (lf 864785697394393132) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 138004547862536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 82465519747080) (lf 6510272537) (lf 6510272537)) (lf 140753999134904)) (node (node (lf 3825410057) (lf 109961363914776) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 1130538756333289492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510223393) (lf 1153055654421626892) (lf 6510223393) (lf 6510223393)) (lf 3326217)) (node (node (lf 15503515783) (lf 98967723868206) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 1130511269750145062) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 135247849455648) (lf 16040927463) (lf 16040927463)) (lf 3178821)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 117659958689846) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 107762541953072) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 1108015258624950304) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 1144003925751349272) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 9298059832039456702516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 140750776918086) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 7305793459875714990136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 1144013272338382900) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937314840) (lf 936833944040112140) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810635) (lf 101158828245000) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 846763051944411276) (lf 8265096191712208519192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 10402267168) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 891794094777827348) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307602444) (lf 123159530176596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 138005219033136) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484269) (lf 140748494602276) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611119757) (lf 11678277678) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 9371909869724328706120) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 1099005862830047336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086115580952630) (lf 9002902928456405270596) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100615582834823) (lf 1135017070347386952) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 882790748645785614) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1071964470836232200) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054)) (node (node (lf 1368227) (lf 7895981168451274506268) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 138005219033120) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1062931982679670806) (lf 7047258149) (lf 7047258149)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 8264952087519248678956) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906463941) (lf 140749837656120) (lf 15906463941) (lf 15906463941)) (node (lf 7449976937) (lf 828753594659766310) (lf 7449976937) (lf 7449976937))) (node (node (lf 1704078) (lf 14362632278) (lf 1704078) (lf 1704078)) (node (lf 31339772796967) (lf 16844718088) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 1130538762373087342) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001717) (lf 8781713142954398154832) (lf 17249001717) (lf 17249001717))) (node (node (lf 31338296188951) (lf 6346382606463792283672) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548443) (lf 137998641790996) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 140753863868424) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1130533259848810532) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 828752495148040224) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 7379517380278345973806) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1130538759554515012) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 140750642249776) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 1135001675037114412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 138005084798984) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704851481) (lf 936831191234035720) (lf 5704851481) (lf 5704851481)) (lf 1024123)) (node (node (lf 101165338640532) (lf 138548666662936) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575901) (lf 85222217875478) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 1153022669206519822) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178765)) (node (node (lf 15637733541) (lf 116559910174766) (lf 15637733541) (lf 15637733541)) (node (lf 14295801989) (lf 1130517866820010022) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 1071957873766367264) (lf 16577847527) (lf 16577847527)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 114359611818032) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 140753998102560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094170578948) (lf 10469531676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325255864371) (lf 8265006136212335362102) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 1062963871671484496) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 1153030368606601272) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 954868685058244672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 1071941932861472780) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 127550328537096) (lf 1827019) (lf 1827019)) (lf 14093884496544902398014)) (node (node (lf 8117414155484147122316) (lf 95667980976156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 107762541953056) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 9076861015148939018260) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 138552827412566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 882806692436803640) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735087) (lf 7674728330355460833316) (lf 8523735087) (lf 8523735087))) (node (node (lf 10537246853) (lf 12215148598) (lf 10537246853) (lf 10537246853)) (node (lf 101716973625493) (lf 9371954913417183887446) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 140754334580840) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 1153035866970128452) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145159) (lf 963886881576763476) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515673) (lf 1044920335231418382) (lf 1515673) (lf 1515673)) (node (lf 15101305045) (lf 936857579513495560) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)) (node (node (lf 10773132750418740527108) (lf 8264952078723155656732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238779568176) (lf 747687708499165220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 7305739397988488773654) (lf 7852564517) (lf 7852564517)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 7379562415175108132908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027366541) (lf 1130512371275055172) (lf 14027366541) (lf 14027366541)) (node (lf 7449944113) (lf 1153030367398641702) (lf 7449944113) (lf 7449944113))) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 138001863180296) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 140754334695542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001657) (lf 9076861061328427384936) (lf 17249001657) (lf 17249001657))) (node (node (lf 18143619751945) (lf 8264843990133075312664) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564827) (lf 891797948303196180) (lf 1564827) (lf 1564827)) (node (lf 1040479) (lf 140746883858444) (lf 1040479) (lf 1040479)) (lf 3514795)) (node (node (lf 10847144912193109418018) (lf 100067101294636) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 1130538757407031332) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 140748494503968) (lf 7047274567) (lf 7047274567)) (lf 3522875))) (node (node (node (lf 1188989884648439812) (lf 819744752580083736) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1369129474381430828) (lf 8265006131814288850990) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879407054918) (lf 936857584546742342) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9224480056519836713138) (lf 1107994367903711280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 900815593925050414) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 17181925384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549285556453179416) (lf 101158828113928) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 2056435)) (node (node (lf 237595) (lf 9297933715856727310360) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 891797948437413910) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668560) (lf 738671705165398036) (lf 140752589668560) (lf 140752589668560)) (lf 3162383)) (node (node (lf 127555698213028) (lf 139649654702126) (lf 127555698213028) (lf 127555698213028)) (node (lf 6912811079) (lf 1130533259983028262) (lf 6912811079) (lf 6912811079)) (node (lf 16577781927) (lf 891820483057057824) (lf 16577781927) (lf 16577781927)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 129749620228123) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 882795691481890852) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988683) (lf 864776894858919964) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 9371954895824997842998) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433477) (lf 1130537660848177232) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461493) (lf 1153035866164822072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832446984211) (lf 963877535526600768) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639129) (lf 140747891376140) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 936849882931986440) (lf 2056403) (lf 2056403)) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 109961632350236) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 114359611818016) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1071939182068498454) (lf 1925283) (lf 1925283)) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 139654889193596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127556839325892) (lf 1044936279022436408) (lf 127556839325892) (lf 127556839325892)) (node (lf 140203773485231) (lf 8560226089090658467876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1215997189164187654) (lf 12885450816) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322458773) (lf 85222083428360) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 1130537662727225452) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 8560226107782356140102) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 1144030862041055299) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 1130534357884059662) (lf 516147) (lf 516147)) (node (lf 1810645) (lf 140750776483848) (lf 1810645) (lf 1810645)) (lf 17248821441)) (node (node (lf 11611185285) (lf 7822284264148849655836) (lf 11611185285) (lf 11611185285)) (node (lf 11806208974138999439392) (lf 882795697320525860) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241477) (lf 1153029266813255702) (lf 15638241477) (lf 15638241477)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 131404458746023) (lf 7822320301741961707564) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906414733) (lf 1130531062973005892) (lf 15906414733) (lf 15906414733)) (node (lf 7315529777) (lf 891813885987192880) (lf 7315529777) (lf 7315529777))) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 138002668584968) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 81366008102920) (lf 6510272597) (lf 6510272597)) (lf 16443580601)) (node (node (lf 3825410069) (lf 95667712540696) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 1130531059751780372) (lf 2056371) (lf 2056371)) (node (lf 139653010940118) (lf 891789696731316236) (lf 139653010940118) (lf 139653010940118)) (lf 3211529)) (node (node (lf 11745419399) (lf 117659287601196) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 91269867372582) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 108856349163552) (lf 7449927719) (lf 7449927719)) (lf 3473729))) (node (node (node (lf 1138699) (lf 900809545872900120) (lf 1138699) (lf 1138699)) (node (lf 7717953587) (lf 9371954891426951331886) (lf 7717953587) (lf 7717953587)) (node (lf 6510223433) (lf 1062958374113345606) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300533) (lf 1071971067906097200) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516339658901) (lf 1144021519413788718) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 85221546655756) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 130849265942536) (lf 761931) (lf 761931)) (lf 14020088513050675347516)) (node (node (lf 1269899) (lf 8264952076524132401176) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1130533258909286422) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 1044916484389994516) (lf 827459) (lf 827459)) (lf 3162391)) (node (node (lf 15570763940) (lf 116560312827956) (lf 15570763940) (lf 15570763940)) (node (lf 127008023060679) (lf 1130537658029604902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 1044943972181000224) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539279))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 140754334040102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908965) (lf 1108013059601661984) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 963853888912908312) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7896071253637961613364) (lf 12282388627) (lf 12282388627)) (node (lf 1712329) (lf 1130537660177088582) (lf 1712329) (lf 1712329)) (node (lf 16980549875) (lf 140753326932016) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626117) (lf 954862087988478004) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511056563710617616408) (lf 828747552983023628) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 104576584825608356753915930) (lf 1071946878649925640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345131228)) (node (node (lf 85837127663781805736280084) (lf 7896071238244798824472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 140754333909014) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 738671705970737172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 134150821412912) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484325) (lf 1071946878650023972) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 11544059948) (lf 10537246853) (lf 10537246853)) (node (lf 93089501971846011145191444) (lf 9298167925027583557696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 1130533264412213352) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386390102) (lf 8560181070686570725444) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10256777044238889312262) (lf 1144019866924638272) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526453) (lf 747682759824424974) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 936856480001851400) (lf 1810525) (lf 1810525)) (lf 9445881521099734106302)) (node (node (lf 352291) (lf 139648446742556) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 135247849324571) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 828744798566744086) (lf 7315726437) (lf 7315726437)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3309943) (lf 13221666949) (lf 13221666949)) (node (lf 34637904994343) (lf 7084360466799689891884) (lf 34637904994343) (lf 34637904994343)) (node (lf 1925323) (lf 1130534360702631992) (lf 1925323) (lf 1925323)) (node (lf 139654017663150) (lf 1153035864822644772) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1163404) (lf 14228414548) (lf 1163404) (lf 1163404)) (node (lf 9002857884217955877012) (lf 91269867290632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 140754334613612) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 1153055658313941062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301653) (lf 1144037463741677664) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 747682760227078164) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 140753326931976) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 99517413499013) (lf 9298113862040845713436) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 1044925283906158628) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 1153051257046138902) (lf 16443547845) (lf 16443547845)) (lf 3277113))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 9371954890327439704108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970471896088716) (lf 1098986071620747332) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657385142991847472) (lf 936856480001851440) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46732801155093) (lf 900814494413422636) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 130852286480392) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839069209) (lf 82466593488904) (lf 5839069209) (lf 5839069209)) (lf 135256306679992)) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 140754333892628) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 1107963581577822222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457291)) (node (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295834821) (lf 891803996086911014) (lf 14295834821) (lf 14295834821)) (node (lf 16577798375) (lf 17180262432) (lf 16577798375) (lf 16577798375)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 15772016811) (lf 123157516910646) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 138001863180336) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 140753326932000) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888523) (lf 1143997876692082712) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482805) (lf 9371846808334429126708) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 140754334302278) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 8560172056890246201400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822122132367603810436) (lf 864791194952532022) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719541) (lf 1044920335097200652) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 107756703318024) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 990878240020267148) (lf 9371900836136794882072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 16844718112) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 1153022669609173012) (lf 1876131) (lf 1876131)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 138552693194836) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028745) (lf 17180262427) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598572) (lf 7674674287159932289060) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1286285) (lf 11677491246) (lf 1286285) (lf 1286285)) (node (lf 99517816152213) (lf 8265105231896812109908) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 1130537662458789992) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783987) (lf 9076689904751377694788) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879239) (lf 1144024264971190339) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 1130511268139532302) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 1098986069003108360) (lf 8389369941) (lf 8389369941)) (lf 17249067261)) (node (node (lf 1400995) (lf 8264916049926136627228) (lf 1400995) (lf 1400995)) (node (lf 35738221944865) (lf 17181138976) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693637) (lf 1098960780235505686) (lf 7315693637) (lf 7315693637)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 9297969755648862617644) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624713357) (lf 140749837393976) (lf 13624713357) (lf 13624713357)) (node (lf 7449976913) (lf 1153022670817132582) (lf 7449976913) (lf 7449976913))) (node (node (lf 1704076) (lf 14362001475) (lf 1704076) (lf 1704076)) (node (lf 34638441930791) (lf 101165472088072) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 140754334629998) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896681) (lf 9076861048134287851600) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759301641) (lf 7084252369413516525592) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 828747553519894548) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 675616913140924428) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 30239724199943) (lf 9371954881531346681884) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 1071946881670430756) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 936838887815544864) (lf 1892455) (lf 1892455)) (lf 3440955))) (node (node (node (lf 891803995751956615) (lf 10201096216) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3288719405) (lf 7896026214343152943150) (lf 3288719405) (lf 3288719405)) (node (lf 5436399631) (lf 140750642962500) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 936857579513495600) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 819750800632234030) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 135250333057032) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510157849) (lf 1071939182068416520) (lf 6510157849) (lf 6510157849)) (lf 1040507)) (node (node (lf 12349284502) (lf 139648178307096) (lf 12349284502) (lf 12349284502)) (node (lf 8389140541) (lf 137998776008726) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 1153029266276384782) (lf 123709958095056) (lf 123709958095056)) (lf 3195149)) (node (node (lf 15637880999) (lf 117659421818926) (lf 15637880999) (lf 15637880999)) (node (lf 8412670170696942895236) (lf 1044926383417786406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1098979471933243424) (lf 16040911047) (lf 16040911047)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 116561118134336) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028807) (lf 138002668585008) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 747687701318516772) (lf 1941613) (lf 1941613))) (node (node (lf 1206988890263601156) (lf 13087506460) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 29140480991253) (lf 7896107283534492270646) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1130533262801600592) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 8560226100085774745656) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 954868679756505152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 1130534357749841932) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 17180262408) (lf 2056415) (lf 2056415)) (lf 14093884496544365527102)) (node (node (lf 35736342732825) (lf 98966515908636) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 138001863180320) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 82466593570838) (lf 1892515) (lf 1892515)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 139652339056726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 1130511270958104632) (lf 128107132035269) (lf 128107132035269)) (node (lf 909359) (lf 1153029267752779812) (lf 909359) (lf 909359))) (node (node (lf 11610988677) (lf 12214362166) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025317) (lf 130852286586990) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 1071986464089030764) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783959) (lf 9076861041537218084932) (lf 17114783959) (lf 17114783959))) (node (node (lf 819738705199775878) (lf 1008922875703066708) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516157) (lf 1130531059349127182) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 1044943972181000200) (lf 1843421) (lf 1843421)) (lf 17249050849)) (node (node (lf 10773348923200854310916) (lf 9297969746852769595420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568160) (lf 90170355744804) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 7674674279463350894614) (lf 6778560549) (lf 6778560549)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 7822284272944942678060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906513037) (lf 936856485035114564) (lf 15906513037) (lf 15906513037)) (node (lf 7449747505) (lf 1153035864956862502) (lf 7449747505) (lf 7449747505))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 108862053597192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 140746883694600) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 9076870070726705397868) (lf 16577798329) (lf 16577798329))) (node (node (lf 2214797333) (lf 9297861658262689251352) (lf 2214797333) (lf 2214797333)) (node (lf 2056383) (lf 1130512368053829652) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 738667307924226060) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 105564659515436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 140748494503963) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1107976775717404704) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 864780748853870616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 7896107279136445759534) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054862) (lf 1130517868967493702) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2007157) (lf 140750776483888) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 900827139535339566) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 698136016963354636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054145536024) (lf 107756703186952) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 2056427)) (node (node (lf 221195) (lf 8264925054926368129048) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 1044920335768289302) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 81367081943060) (lf 140752589652176) (lf 140752589652176)) (lf 3424531)) (node (node (lf 15570616484) (lf 100067638165556) (lf 15570616484) (lf 15570616484)) (node (lf 4899528711) (lf 1071947981182058534) (lf 4899528711) (lf 4899528711)) (node (lf 15503777959) (lf 1044942872669356064) (lf 15503777959) (lf 15503777959)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 129752774836272) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 891802890870849572) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155211) (lf 900827138327379996) (lf 1155211) (lf 1155211)) (node (lf 64325255864357) (lf 7896161332227578953792) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704818709) (lf 1130538760359821392) (lf 5704818709) (lf 5704818709)) (node (lf 139104664330421) (lf 9076861034940148318264) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256632912558071889926) (lf 1008911880586788928) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515703) (lf 140754333827084) (lf 1515703) (lf 1515703)) (node (lf 1728667) (lf 1044936275599491080) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 1297071879269613592) (lf 116558702215196) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12953575607) (lf 127553751547936) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1107967979624333334) (lf 1990851) (lf 1990851)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 6641611587432091074604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 127557309112518) (lf 1130531062167699512) (lf 127557309112518) (lf 127557309112518)) (node (lf 140203773452463) (lf 8707800041680603316260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222795) (lf 13087801408) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 85222217662472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 1108015258624950299) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 1153035867104346182) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386017198214) (lf 1144030866671910996) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516123) (lf 1107970730014720014) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 1044949469739221000) (lf 16980353237) (lf 16980353237)) (lf 1157564759124213952)) (node (node (lf 15369347237) (lf 7896071240443822080028) (lf 15369347237) (lf 15369347237)) (node (lf 141300197728441) (lf 891802896575283236) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1153030366324899862) (lf 15638241445) (lf 15638241445)) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 9298059827641410191404) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298791108) (lf 1062957274601717828) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7047094321) (lf 1098979471933243440) (lf 7047094321) (lf 7047094321))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 127553751547912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167561) (lf 828743699054886920) (lf 5839167561) (lf 5839167561)) (lf 17248886969)) (node (node (lf 31338296188937) (lf 98966247473176) (lf 31338296188937) (lf 31338296188937)) (node (lf 1400987) (lf 1062934734143586324) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1153022669072302092) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 15503581351) (lf 123156845821996) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 137999849750566) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798663) (lf 129749620228128) (lf 7986798663) (lf 7986798663)) (lf 3506497))) (node (node (node (lf 1006739467) (lf 954852741401444376) (lf 1006739467) (lf 1006739467)) (node (lf 3691405331) (lf 7379517383576880857140) (lf 3691405331) (lf 3691405331)) (node (lf 663625) (lf 1130533262130511942) (lf 663625) (lf 663625)) (node (lf 68727329169461) (lf 1062977062656868400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525703317) (lf 819754099167117364) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558581) (lf 738675560435449868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 135247849324552) (lf 1007709) (lf 1007709)) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 9297969744653746339864) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1071941933532561430) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 1071938082556870676) (lf 827427) (lf 827427)) (lf 3277079)) (node (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 1107976778201088038) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 1107994367903711264) (lf 15638257865) (lf 15638257865)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p29390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x411624784d4a08719b42e385a2a083127c1f14f0d87aa3c3281fc125000601da818c2dd2061262e0a884bf131540f62ef84c507f540ee80e8055105a40e603b82f9902a1d8a17bc2f706a20be2090c05702413f460d18fd0a063069481850378482191a81ac017002604da819c1a503ae3fdc03b50318bae01740ec502f87ae1002816c1a501a6051c16881d9024a1e7c815c8310efd0b260338404858b0b241a482c4a053155c2b7502781fe1504258502586de0da41b58a4ea047143c28483a70e5104fe0b2815b1af104ee09f801d02751dee35c877a9ae7408c6bc81531ae5408e0ae81491b31408606b810ca03f21643d4c8390f5140762ea85fca037080412b50198b96072a74dc4a70a49214e12b885310aa1eb274cc3a505e13a5e74b8e9b0c9a3a6280bc6f30c8d3c1612b86ef1e091e9e80b87a69cfb170c7aa41b7834600d411181b69cf718cc7444e799cf639f43268e78a02f21544315015835a07a62fa81e8a0271cf42ba457786620f222bac5770a1215d2432c8690fab0d143f187d48f830b84432884b0f81064e0bc8192a0230cc41e0500f8e3e0e843214491892219d241dc84f1075403638d8640a01706bc1048026a0130b4c0ec500787420f02802c01f0b45400e1e7806107f520f63c988311079400614083649fff0d341af82349ffb011c0874ffb835a17c42d14ff983b23fde324875a9feb1c743234ff380ea1e3e3c78ff1909e1d723d9c8430f653fbe32488269fdb01d47f5c7ef109a1d6a400c84b10013bfe3768efe8ce7168c37a86730a493fa602383ee9fcf0e541da4fe586de1bf21f0c3cd07c13f8e42687ee9fc3144429184609fbf001c04b4fdd834606da37ec6ed0df93f6e13086448df71bb437d4fd983ba19127ebc6ed06ea1bf27e9c6f51fa53f561e685ab083e0f827e9c66f0a493f4614e85ad007206e27e7c5ab084617f27e6c3091f971e6442687c29f93035c0874fc78a7a0f9c2304fc58de6156c36387289f5b0e547d64fc38ace0ee47e0c81b103a1f7a385c6f30746156439a87290bda0e0c29c870b0c1a045a395c5590e553efe378853f0d261c32395c6f30e6a0e8c395474782ea12840c343cb8a861c2a08bc6f10e121c2c33685c10b4504460888017022d0f261e5834707911d1600887470e89102603584089f7b1bcc35787290a2619d27ddc5670e2e3be440b440987ae13442f984089f730ea43964fb780f613d47cc87609f6b16b40db477b874e1c9a3a6c74d0ef53e6e355857b0bf9002e00580011f353ece29e84649f631a6c3734faf87ae10d42f484069f5b0dbc1dc48079f421f123a4c749100e13d27d5c0d702791cb6379872c8f8f20c43e34fa987aa06ac02480269f4f123c2924fa588663e723bcc84f0ef13e8e59e8b3b0a491fae40a87ea9f43213c3c74f9f886a3e762f48f968f2f011415e81128e9f1d3c3cb408b82fa022a7cdc5ab0bfa3d641f14f999062201a201c3d708053e5e1eb84049f2b17bc7c9c5f704c53e2e1eb8f8a85630ac42e486710d413e460de80269f1f008c09b4f0b8a9e1bbc31984790e2e1fe678587f89f1b18343204f8b8bee10127c4c1ad03d13e1e06b8136890b12142b74f85840e099a7c1c10901ee009a7c0c0f30206009a0c8c54103213dfe29e84ae9efb03ec0134f7b87ae10227b4cf690acd3de61978f409eef0f5c7bac5f708113d9e0bc8f669ee706b42fb81e88fd31fa43b8c8430ee11fde43087f69ee31bc43854f6f909e1f9a7b6c78510311d4e3a987f89ed721543d34f699df620627abc1791ead3d9e2a2838103253d963f588150f293d8e1bf8f389ec318242204f5f8fce213c4024f5d8a8a1e227adc7b910961e1a7abc5471ead1c9e37987269eb31f9c42788289eaf0e3c0c94f558c1a18ba42fc85f0cc93d4e3dc884b10ad3d4610382629e9f081c31581bf046d3d362c985990c813d2e2c4858b0c813d263aa885a9e8f023430b8f388ea3214c3108751106a19a242fc85f10c220ca7a2cf210c42216433288378ea620da790c3771e413d0e77c88508e231bbc2aa86330e213d061bf83c09e7f0cbc1e04f3d864a3bca79dc1af03620d9279cc20704753bb637786331dd93cde378838d0c5a1c32788c6ed1e213cd678d83b69e671f6c3c2c8550f093cc678d83b49e5f06ec1c282349e5b0dbc1b58a5e8f6f21543db4f2b87b20f6c2924efd9dfa19a2794c0dd0cee12c2793c3d70bde3c9603584049e4718841154f218a6618843804f1f840e0e141b24f1d82ea14cc0c34f1b9df61f6a78cc99d12ca27ec78bc38701fa0ef278ac193031e0e1c0894f13863a05ba788c5330dfd3c3e08281709e1b171c1f748218f1a192642687988c8f191c2c886488fc321a41da87578eae1f823a1c7431042161a782cf050e2d3c2e41c88669e130c74783c12d02dd3c1643387af90721eba3d5c8610f553c0e06b80269e03123c2584eff8cca1c0477ec8351df721544294ef990c2217a77bc08d04751d6642f88670eb21d4c42887f90e0213f423b4ef586463bce1be83c09de30e1c1604eef870a08da776c3970aaa1c5c775c3b91dd3217c43087d88f1305e405c838b03251d563aa87889dcf1204772c54d0acd06460bc80ff03210ef60bc819087770ef419b83ba9dc705d4296836d0336061a770c2710c6e199a76fc44708bd3b7618183930775) (ReplayFast.packedGroup 6 0x1ef23c5c8430f151dbe427876e802321340084587904a161a283c8130a0d1f4640685068f9f204428347cd901e141a1a2c7d306891dde3e783448ed71f441a247698f9a0d1206ac77701a9020e3b580828ecf1da404147418ece020a008c74100211d2e3a58010a0bb1664317504782f241e2820c06120b940fe20c903e85930f5c164501983564062248c6f5092106de2d881b687971bc41e5502d87423d0206dc17b01b519d637a86748e4b1bcc39247298de61ca20c6c1790319063e0bc818e832b05e40ca41cb8356072a30ac6f70c291c2637887088e0f1bc4383440787ae101a146c1b105191c36378870c9e230dec7884bc38be62f0a7e2c3a71f893dce0368f729e6f150c79b500d86b20d4c1794fef851e4082710c4231c4108fe349873e83b3175c0d28da503b108e611c834b047d3ede28383451f6e2042682c4231a093f4e2f98f969f9700ec6824fbb8bde3e5a7dbc81d0fa53eae10880929f3717c43204f77851e044a3d1c7d70f453dd628584d29e4b15ec3534e9b8ab63ee2722c4b9027538e630685a29c4300ec7e78f591a09373e2a78fba9b4b3fbc2fe47ff90aa1ffa682c3cd0b5641023b1c165105a20543b1807893173ccc1d942d585aa3882424c3cf210512667e9852501b21262418c06d1eed20be2548e9a87df174c1f743e3879a0f8a3f7c1a503b113460d285d720ed07a603481ad05de07a21f7c82f10923e6a16acf251a0a20c425c83ef1c720b542fd81f70fde36942688dcf05aa39142e9842f1316391e3eb876500f1262e16a882f13151fbe16a842f02a201e416a842f0eca1f5c41787ef1c8a174c4c5c5fd0b52262a3f7c4b907de38e42fb87ee87df0b5421783cf0baa01541fd8dcf07dd20c641883d705aa17ec0fb806d1ee9390e0168d8982b601da4c5ce430db6391a418c2d51a0a17ec71c843f1e4a07dc02a82d5085e262c6c4815b07de415c4188e4493170b542178fb71316369403482e71f553ede02a82d50baa0f3c217814302ce0fbc8418da49e4b0b54720c5fb03f938fe0d290469c7b175c82a4bc580ce3dea422c5a9203920c62fa87ef85aa196c32a8e3f1c8e3904202c60d20190fbe16a841b20c61fba16acfb705aa102c71e85e907ae2f141f78e3d0dba390c36b8e450cd610142f081a500ba130416e86ab108a20c43cf81d89c6b3fdc0384e2f8bd238662058f96978b3c946d24bc387ae01ac2688406880b38f47db85e907ae0b5420584051c31131e29e84b088033f2c18543efa11238647178fb707ae0b542058e3d1a0a014c845801300d6369416884011c8a1784260842520ca40b471a8e431b1216f425583ee8803422c00f80131a0a38f47db85e907ae0b542058bc51786109471a85bd07de14f420084c709961ac429284470b4510067db83d71c7a0b542058400a0cb014c2f09064a1173edc16a840b1f3a38f2844ce3d1f6e17a41eb82d508161012843c3d7080b01b42024fb79f6e38e282cc3b106153ede16a84191a0901ee1698fcd00f51dd642687748f97008c061478190c21f2c1a2477f8efe20c43b042d59c7a3edc02682d500da01ac70c8da51a0a416436b86dd1c8a390c0a882dd0bc2130433586ab10921f5c3c08126a0b301b470c81a51a0a01ac6d2804d1c5e053c168905903a61e663cc9063909a1d6c03c505980d601b470c8d051c5e01346d280211ff2178472285dd1c82090432386b70c1210062f484009fd3181c2d142d59c7a3edc7f482d4a0ab069482c42d59c5e38e40268d0520c6059416a8e190bbe369471c85e31a0a0f3c02680790eca1d8c3eb88150fea1e841fd905d09720b2c09d45df897e177a16ace2f00d2369471c8d0505aa4152831ce2f1c7205bc0349062a0a3166432245df879e414216ac2d50bbd41462f19051210b0b4482e5083897e0fea7dbcfb71a09419603d866b0d5641943d144b78d7e0bda259c4b30a1612da831ce1920aa178c03084bd05a6415c3f98815108e1aac3359062a1030dfc11a507f8da60f2283ec6bf09ad41ee1ea83eea0a341441fd50798a82063a3bec84d0ef915fe2bf857920ef0b440ec407b834a01ea3f3c7e7093e213c40284f8a0eb0ae4088507381a60492838c5950b2e009a837c3cf05ba40f482e9051a0a21fca22dc45b089e1492836c13102dd41ae30690698c82419e35785a2a07f015482b45df82a2177c81f50658fae2122411c84f1046161a420c84d108140fe02a83cf097e0fec3f787f1109a20c43ad877f207d418e72186d91c8d40260d2805300f71784804407980f2000403d5061879a00c41f150498c1a19127f8c1671f553ede71e90491f6e38bc7f4c6df1c8d3ede2f483d702ca181c304840709723edc0008029006201e471a876507de1f5c24d880b09e93ede0b28fb70936391c36c8e43093a128471a8fe91b111ab67f887e68d531ab42c086a8a0bf00c426c5049a09238f282ec1a50bc607627fcc1a5029e0b447fc8078a0b309240eb5049a0b21b5c824505b8482030a824ce3900aa391482b87ef109a1d6c82450599c720154717816500f21d943eb87f520ae415682a8e44a0af0f3c2ef84bd07f541563698e46a0a720b42fe5051902a1e82827c5a70bf941362f686cb0b32192a825cfe3104d412603c8dcf82c2373a823c24b03ad13661e685b3093a0f8a26bc4d70a2613627c5c06d1f15)) (q (ReplayFast.packedGroup 6 0x1d747d090f121d93b6e3b087c722051e5e82c8e9e82433b5c2f890871a8903466a28e851ae23b5c2f8804f21623b040368e1922163adc01880750eba1d6c7b78fa10efa3dec25c8d0509b2365476c8edb0f2e034406b8dc502a204823cbc5ab1a8a00c41f1849b0f2e392c8948f77007e358a76dcd711a8a42c4760806d1dae17c470c804f22163adc01880750eba3dbc7bd8d051b2a136476c83d70bf606b476d8dc50256059c0fe80c7008a172415e8027013a072a76dc11902de442c75b8ed70be242c4760806d1c3235140188d71009e01d43ae8f6f1db6136436d8ed8a21742c47608e8500da429e853865f08623b3a858c5d51a8a106c6b8804f22160be441690b11ae211bc767912d88aa031a895c4cd1ef5442e6a2807500f200bc0b2910b1c9544a62d690caa24f0e7c79e50878816106c8438ec0a24b00bc03a5123806201da7e2ced71a8a3dec3228647097216642c58fc502ca13d424d872f0d41448617c882d1a8a447e20d901ca23b414c88dc02b2233013c03a50db81ae0ad40894ed7a1b63b5476b86551d0943966a290e500f1445e0158074a22b012483d51138eb63f8c42450cda19a01da888c0510056443e416910d85f201d2829c2f920a5442e0f58e9ea21312ac4128ed8a20b16dc85b50db9a8a436c76084191dae436c76085db1a8a015474291051d6e442472c824b08da075c76787a105f2115403a802b1ac544268828eb71dae436c7608d4500aa07b4884846d1d9d442621b84551ac63a146a28e4b005e01d43ae8fa1043a432c0da85b503de3b6474f829d1b2a441e0238fcaa20b3b5c86d8ec11a8a0154742803100ea1d743ad8f6f0c9238fc72c81ed21de392a881d0591c1944067d28eb6a1cf10ac6a24e3f8bba38fa86dce851dae436c86b86571d9d436e7428ed71a8a35c486d864921ee396423884731d9e3b040368f9ea1b7439c74f90f51a8a3a14027875b0eda01d486d8d6300fe440286ad0d51b29440686d90fd1ac543fe2128eb6a1fb43d40f88e4b21f7087404b50db9a8a436c87e8eb6a1eb351401781f11c95439e6a28e851dae43d46b190e700623adc0b290fb0eb601e487ec42b08aa3b3a87dcd450c9243dc2398e591d8243e60368fa4a1cf439c76b50f78bba2052878c29f21e143d66a28ed70056439e238847321ea439c76750f59a8a3a140278ed708e643d47608dc51f3a053c03680711cb21d6c2ee8649102943d62398ec121e701ac7ce50d78bd2435a86fc5dd0056437a878c5b5037143be2db83e0a1db3b6c36c8ed88c2b111c30a50eb85020bd2874c5e90591201e4038308a1cf10d476050e59a8a058470650e382ca351286cc5b521b143862ee805321bf094c86ec0751fee075a86dc4251a89436636e8ed8a1af10d416450d582b63512869c1651d3d434620c8d44a19f1b7c76d50b39a8a105420890b2a19b052c70650cb806a08747ee50c980760a740dc50c780ba0b443f750a5a14a20a2862c50909a9430e1c28f38a183041478050bf8256036a85ec3a11de942ee289856ea17311ec231474f807a16dc85b829d0fda1d3c0dc50b7893e0f8a85ac49b022542ce76784551d6d42c67e78eb6a14f195485350af897e104c1fd50ad8cbe3b3a855c37f078242a61a9823a8fe3219438947498e921fc2069c2d101a5429e7dd8ed6a14b3e840dc50a381fa42861c38fb78a8a0ef27bbc03d07c606e424d8f76852f1d743ad8fa10c9206e47ee81d70fde0dc414b820107320b863b487bf05c111a60298e4288c7118c2868468828f00ec7db411f84be17c47c440d381a6051c08f484980be212284fc6870b450c6618c83c087870e7c1e14e278cbe194c713509d85020afa84dc2890921426610785a2a12f179482447e98b5e01fc01b8221012e1fa41f04fb7893e0f7a0c2c3a706c9060e0c181851f6d42567cc87f0a0c7415c25e9062a1273d3436544d180ba1342848c2b90959423e3e88782a11b0e841e247e78fce1f8a845c5ef1ef5422636a8e2ca10b3dbc4148fcea10703e406d50798b5217f283bc5b307c541be511811b141141962608e2aa0c71fc47cc84f6a08715e41f0503d895e146c230503b8a2a15ba819c2731dd93f2e2558f0c9f6b11240454bc1977e2f042924e3d80b238f27c6c5d703ad392632f86571c913d161d282f29e57026c0134f238e7a0f22790c5e51f193c5639885749e171b641e444078bee101a430c5e9080d1d1e29687468eb31bb43ac44999e56126242ac0532065213e20d903a909b05e478a484b8dda3d1203dc05300f5177e03085de90871204785483986f23c8a412c417108920760278e3c90370b4c832481580a641522bfc05d0afd204e1ea904290230184837480f879e40f2406c06121091cae0d18fb48e171c2c395418782ea061a381c6ed0e0506d60d181b48373068c0dc418982ea06220c5c17503150f7e1e683de87cb0f341f241d3834a074a1fdc3cf07f5075e0d281d683ab06940ea47138dde1c4a38cc6ef0e311c56377871490131bb479046ff8dda1bfa380c6ed0e011c5e37787168fc7108c7e540838fc6020a3e7c81d0f9d1d9e40e87668ff7207440d47d7903a1fea3b2c7d70ec91d2e40a874a8fe7205440447d3902a1fca3b9c8150ee51d0641c874081ab212c06a47b990961ee23e6c8550f991da642a87688fa321843e847bd90c2) (ReplayFast.packedGroup 6 0x12e418343af9dae02540cf8d051d82028c6a28029005e00c4016802b21ea392c75b8d951ac63a7c0d581ed07aa02148598e590bbe37141a2c0631e0509d609080951dae090412f8e590343178c0eb419f8c12028a0b4cff32195048676b80a3012a3514026805300aa39647608d05086a10cc8738ecf010a42e2051c0951dae351476a90771c96028c02980551cb23b040f5825f02423dcc74f8e850596438c76d80788147028c7608ed51dae17bc04a80671c3235140b48d951d0a429c6628eb682d3028c7608ed70bde02540338e191a8a05a46b1802b033e0be4856419f9daa067c75b85ab1a8a028c76081691ac600ac76b85ef012a019c70c90771c9620b43e485fd0bae396412f81eb1ee63a7c16590ad21c60c243b0828f1f323f14373419f81463b0476a809500ce429c74241699daa02540338e8502d2429c75b4169a0ee392c02281ab07ae02540338085004e035c6e28ed71daa17bc70c8d45006216ac867875d0ec20be47b78f99105a05a482f8ed882d341dc72582bd1daa3b5c2f7809500ce38642fe85d71cb2097c0f58f731f8a3a7a051d0771c963b546a283f1014600a4018802d00563adc6ca8d630b9605a4884907b0307115421f41699daa17546a2841b014600a40188eb7005a36540158d6302d20fec413882d0c920be4869807882d341dc72585cb1a8a3b5420d85d50fea1f4c3b2882d02d20ad40cf91090305067e6a2814300f105a683b8e4b0b963b5404a90791db20af4255818303f601940b44183839602e40884169810a172c1ea81ab004e03c405881ca8147351476a841b0baa41dc72580951dae42b43ad875f05f219247f187b3105a0fec86980a30232060c7c68e5904be07ac7428e9f20f23b642e4895d02d2383402282bd0762072c1088274823f019408f4183a0ee392c6a28ed5083642b43ad8fe30baa19241fd90d30ec21f1c04a8ed71c1a060c72c8065023e07ac16587971d09060e76a85d51a8a106c856875b1fc60fec05184c30c92434c2a8875f0f160f3c04a80bb1dae18c465f8cc3034a41041cc82d7023a004422282031d0a020c0c1819e8107111404187670ffa141c1a284770ac60ebc0d040a3812a3b542ea8d45083642b43ad8fe307f612e46e286490146396482082cb1f1a1f2e120830780c61f2c0a0419f84e2067a051c09500c641dc7258d451daa106c856875b0c9217547f183fb21a60be441687610f8e1d743b78ed7023e097c0f58e851d3e028c6ca90771c96351476a841b0baa41e476c85c9059602540318e0d07620c1c1478fab21ab358c04280c29f570604061801500fa3eac0e540a3a0ee392c6a28ed50836175417c882d20f23b642e4809500c606ac02282bd01ae44840e585ab1d6e0f5405184ab201608ec1c58114a1a712e483b8e4b1a8a43f487f8dc521aa07ac86950d59cb207ec82082cb1fe2435287fcd45029e046c74f904103d6396287ec09500ca018c72c8dc502364102856c0751a8935c62d6802f0eba1d6c7d086490e5606e47c68371040235c283bced520ee3b048568d631a8a015420d8e8521db00bc7f99128a15b3b5404a8e85018a42b283bc1b3012a3b5c03390771ac602140fb90e784be030a867cd4500a2433283bced51dae17bc04a80671c32351401781b31d0a44a40fe81f70f2a047c17c82e700ea01446e2505180a601d281bc16500f13f2e88687a09ae3175c0298f8d0fde09e41cc825784ae1ebc3b54d0580ce3eea662c02d1c861ab4682477d8082033a3bbc145222601da09ec1710279164e25190768953175c2fe40d1a06e075a04ac0d11cb2025475b84a91a8a35c4027803100ea0be441684bb1daa1d747b784d921d912ee2eb8fce8953351404a90fe84ff01fc05e40d38f021e941154095812a358c22a8ecf21ce43940688e591a8a35c43ad864901a63b5440e8e8481a71d847cc80951ac6034c0238d711dae35142f285bd08aa3b3c873846f1d8210cc83d849b1f3a40bc03584b91b8a054427a40d58bae10bc2fe409581a6011c0688e591ae2351404a8ed50bae03547e58ed90b5210bc88e40d588160352128c59320a103560688e591a8a35c404a8ed50bae446c3ad8649102a3a1204ac0d31a8a12a4760841901a239642f183cf1ae201fc01580dd034a013c65f8cc322361d743ad876f0e8a19247f18097012a075c820884907f60ddc127825104fe12ec06a8776895316f40698ed70bca011c219907b094e12a428a8f9d205e01ac26a44a981a616f4023843320f612a476b85e51ae2351403f802b011a013c6628cc108ca20bc7ce902f00d6156c6e2864702a209040388e850eba1d6c3b7864921fa440c74f40d381a239646a28d71009e365401690cf1d3e0564038875d01a63dbc6e2877d0af2178c2eb8ec11daa01ac8809115805a109485b477d81a239646a290cf1d3e36540168d71009e0564038875b0c92415474240d38eb61df406941b5853a06d2881c0d11cb235146b8804f03ae074c2f182d11d82371421a90f2a19f36548678ed522063a12885c5cb2229440e0688e591a8a00b46b8804f1c7a1e8417c815b00e142c62da82a500e2421e3c781b881a3034476a908703de3a7a843cd4502ca421a7bbc5b71eed421e8588e4b1ae203448438ed4a16303440f68ed4814700fc1ea84ab004e028c08a50879a8a00bc027807120b3))) (q (q (ReplayFast.packedGroup 6 0x3e1a3ddc26f1ea51cee3c087a5044d1c6619383c4878f1ae439442db85b6285419883c7144e1eec4ec862106f20b6c50a83c90ffa0f041c883a1074628a438c88631df61c04404873b13391c664f586350e2e153c38c47fd8ffa28a416d8a150f7627641e38a270702267440488510f563be41a38349211a282474282f30d461c42742c1cd03b627ac742820104de450289fc1db04c542363fe8a2905b628543dd89d9078e289c1c0899d1ecf202478cc8511df239661cd906e8ffb0b6c50a873307911cee29380af03251c6639e8a24878f1eec4ec83c706ee26741b889fb0a8e0b6c50a8f190e761c64512473b87061cec42a43c785b6285439c83c68e330b6c50a8199133a1c2e0578f66878f1c2c51282db142a0e0c2a187090d263adc5108a090e3228a41cd84eb078e25944f5833321191c661d1913e878f1c2c51282db142a0e0c2a187090a9e18d438b83c710c51c2e16d8a1507060f2c2a187090c2e1eec4ec88c511821c2c5148e5913d63a14100863b1d6e1ddc34a8a09144627ec2a986a50ffa1c640ba8863133a3dac7b3808d2275396672c8a148e3327ac742863b0e31450631a8254a27f0cc41e2513d87061ce43e4513b840209bc11543c78cee1edc16d8a1507920bf41978965033226741de80dd057227ec1548279078e0e7c5045139871e3dc2813c38f03210b6e8138a2503360b6c4ce833502de05c406b80dd01fa03ec07f89fb144214a489c84dd144544e646288c1025e04c40138a0901360bfc13c8f5721aa289a7bec33502de031c0b880d700c602fc7be5137876a0cf415450278a6e409a89ac32902e1409e24490b905b61eec4ec90270e6228a2813c39702860dac83788631df615bc2898737144e188440486fd133a3c6433b867f204e288285cc4890ae93b3e39b885490bf0e5c319855510bd0b6e1d68ecf12ca067451287bb13b244d4514836b04e60b6a82cd0b910a10b6e1cb80af05b60e1c4fd8305076a1f6477c9058a26b14ec2b9c7310ab212242b95131876a1f6485ccef920dd1d2e0f38e988b0f1d2c2c34f23872e1c523ddc7bb1e4628940cd90b89e473c8c51491098ab21cc4880c5370ae13c8e79190b99eba2672791c7bb072e0db40cd8a2520de218c77d85372202289c2998f230e0141be2aa90b8a0b3122429b856f0a9242e2791c61722111eee50a837f1eba26748988a290f7628940cc852d0a9e259418c8a0907360ccc81683c913d61ce4513863506f644d438b4319873e0c623ddca1506fe1eec513873b0a7218b47b847bba26228a47ae899d142a0dfc299873d1d6e3c8c82c83c9078e28244b282fd064e0d4c4fd82790f76288429a8777027641bc32386331b9144d64318efb0e0244ce30b80b121553c8e1998f22a263285476dc3a306fe3b6a897c3750cfe1bfa890c1bb05060afa88ec06b02dd02a624485370add0276054809ca21b081c1d48266a213122429b80b11f89027604e8026a20706ec0f95101891202c43168fc4a1ff09e486a50fd876a43d678d8700a1cb18cc42f50e38a36119286cc0b1019d435633f8d88a1a7041425850d184f236261ba8d890dfd141e1c58506a19f15642b750cd8182098285cc6330e2d141e29d8506a1670cbc0b74efd9dfa1bea856c3330789429e1bd85332127185c380507783760b0282cc37f0f9140ee33b82c29fd714e43bb4fc5a07611927d5c10505853d4e31a885e9e0702c411d4ef387463b6e39983c69db301ac7c3485f90be1c5a76bc5ed21253b561cf831b07813b3e4ce8a15032e2592760c6211012407c11347fd8dde1a9413c87fc9d6f0e7c74fc31b07893a161ce89ea9cb30e0c3e44e4b8be640ba3fcc7f908e938360d982348f770dd433f80eb05521eec3dc875510ae062c381808d0c2e08ea6e2c63b0e2d365607181869b133d4c15444778e2e1fe423b4d6386b208da6a2c08d0315330e7a18f10997f042c1de48558d2a1c22403c6930e111ff643287188f930e841e347b38d4a1c523b3c73d0ecd1e5e13c87808eef155c2b8476b81d6062a3b3c5350ae11d0619783c88ac71cf42bb4507815a064a222c39f061e3bca1d7c1db04c10b6e29d8192852f014c20c85e300ee3fac1fd42758b6e432a10dd0f1053e201a109c04f00e1067e0ac90c902431e3c03c40a3807a43c47b284d8812b3b5c04a80a3033e341476081210bc639640f7876682430a5c2b18507075e3b5c04a819f1a0a3b0409080a30176351465f8cc304ea371474281690ece07bc72c90cd03460f3c3ae875b1f4219247f18fdd20820fec10d821305b60b5c08e876b0e8a11143a04767812a35140908563075e0a5c2838e8502d2358c04281b31dae07cc03290e684eb3a1476b8095033e341476087670eb6192413a8063052e158c28383af024235140b490d4852f0a5c6ca8507033e16dc2da8eb7220e3b623b3c56321c90a5e28383af1dae02540cf8d051d8204840518d45197e330c2b187671d3e07bc72c85e30eee1e5c14b8d888f2f1d9c74f850721b2028a3bbced7012a067c6828ec101461d9c74f81ef1cb2178c2b183af02421ddc6a247678ac6141c1d78121014635140ac905900ed158e76b8095033e34148688ec08a0f392c76b8095033e341476080a303da39642f181f11d3e0ebc0908d450832059485685df10aa1d6c6e282410c923f8c82083fb0596) (ReplayFast.packedGroup 6 0x2b2c2128029115601145db85b7196e1d747b783e0996f01e40b08b8c91570fac6068acb084a2d2c0a3c15b00f21d747b7814687d7037c1f588aa949712f414b48ab9596114c60a842b02ab0b6c5c640df9156037c60f8b05230e30345658a4b081610642178154990b1e3c0384a4b9596011c5a5815b00922edc090c121036d23a688a83f79c8e1fb20aacc191f3a304206fc0df02aa2b8a1fac2db1745055606f88ab02aa317c589802907ee2f2c02283f5194a109c4748a4b0caa32da525d17b04be292c5f948e981be22ac0aa8c5f00522c4c1fb8bcb008a0fd4652842716be2ce40278cc487eb317c1fa840b08223e7463e43f596be0fd43ae8f6f11d12f660be85e3102a45fa474cb5f028e317a1fbc2750f2a0be44748ca507ee31f402a841100e923a613a879505f2109c88d80750caa2ce40298cb722f6097c5f943f784ea1e543f58e2f21dd05560148049008e23a45e58ae316be05541fa414580a2051403843f582b601e41098419085610bc59c8c7d192a435c652415596261d747d08fdd225206d42da8ca518821b7465d40df81be05544558ab907ee461c8c583f515811fa603f809687ef037c06785230a22461456984370cb62b7a1facfbb15ae0b6c063917b0482097c1fb83f5158e075c41081b681bf037c8bb80df0fd22c2c7cf918c8fd3037c45584190052015403a875d1ede3e845ec8aff0b621fa25ecc17b02fa3ea40228b0915f216bc88a47e991d23f7457f42c78bc6460206fc155115600a416380cf17b2015406f865b166a45ec120825f17de178c0eb91810f3610447d08c5b036e01245e340df80aa0f3c110802900fe196c3f48c5b0092011c5e38b5b034606dc3c687910f2a00443b882f90126037c03847e988221fa25eccbd90cb631e25ecc5230a2217bc7cb843108cd292e02985d723010b1e291851108ca2f642d890cb0f2a0be40aa88ab005205f47cf82c702d2446c02a80531662439c5f342c7a33210641a6822106be08ec64281b3069a14441ad851f084a314c02382c716aa12c415284a1149546662d890cb0f2a0be43c88771044200a404b800700fe05a4038840b0dba10640b28c391a0a2caa8cbc419085631d28bcc6d918dd2f66291817b0a2205f48cb917917b12d8e33f80eb16c52f660f986df17b11ab61f086ad00e9465e0aa80c7232305f48734bd397b21b645e9415582aa1944573518b95a60124561415586be0d540aa8267115600a48c591910b62196c328865d19522c5464c90d71902015420c8168a32b0b9c81a5193961210442058b0b0bee0b228c8c651179d0556455918b0ca205528bacbbd08222efa839c051028a41ca0aacbcf162a00a40db879505f245d40238ae716c2148c28c85110a3e05f40aa821301863e8a0aac1551749462e291817b0a2205f48bccfa908cd22ae0bd817d11563ea48bac5110a46119a474d18b22ea2c4a455d17911560d341af823b0a4605ec1aa851102fa119c1ea8027035a098c8bd918311c2462c4748b12a31708741108bcaa307460c126824917ed460e29185190a22147c593824b1f4545ee0be80c2a2f322ac1a6835f0476148c0bd83550a2205f460f8b0518462edc111846707aa009c0d6826317ba238412980c3165122ae1a6835f0476148c0bd851102fa22ac60f8b0522f22edc111918308cd45e65828c1f02f605f40d58fa9004e30341eb85af006e30448bc83e10fda2b2c3b2917aa2f3104456548e996022bdc57f8249043e2382455c8e922f205ec0be88ab043e088457f81ab2316009a8c6c65d1619462e11083d7161605f40bd821f15fe3ea45848b01231601842f18ab9006210448c0518b8b3616541af83551fb546060be80c304824372455c34d06be08ec0bd817d115646028c1c3d52303229c01348e9869a0d7c11d917902f614641aa817d16262fcc8c180270356165c2ce8bcb043a461c62f918b18fa463447383f3230223a43cd8fa12252432c65285b51976190435b918f8db21ca28c6c1ab0a461444232843703ed462e7cb9189886607da8c3c5230a2246161ee8466a30305f42f180612301460e8bc8b1317e60f5c63e80610bc60f5462f803702fa2b8c20880750eb619248c0d05522ff075c82d8b38a2f305ec0be81ad22f2009a8bec0550baa16ac8298074a2f7015403a51798a22148c1ea8466a2ef196c58748e182f605f447088df004d45d610f8afe8e9312f43a49056a2e7076c18e81faa2e31bdc3088524a2df14b46ca516d8a9e1bbc0ba852d0f99459624784ae8d3b0af48b2468d87aa0f6422f433b8d1a1a742d1422d888210e42f48f7a845308b419d8228a2d7153c50f51398a8e44e28a7c547229d45a619a9162a2cf03f4162422b86d609b411550cd86960d1c0ee90cc8b33170431785990d4145962e481caa2a7151c8a9516383ba07ca8b0c31d03c207ca8afc3a904d31adc2ad872884cb09a41a98264a2bb03fc8235141870e4502115c2010455456e0c5808d0191450e3639142a2b303fc257515783b64034131485f8c4209cc42f51558b7e072a8a9c0fd229d45460578f56a29f0e3c1de514d9dd21c528a5c0af031d45261d08262a28f19fc15440db892e036a1e2c3330e720f1279fc3a11e7d451639e8570a28704c417a514181fa063281dc0dd207542361d08f3c9d0b0e7c1e040d38402034a3fec2e700d2)) (q (ReplayFast.packedGroup 6 0x1b045e382750b6e1e5417c889f02d2446c0298b3523222fba44fc40b08223eec63c46c1984e1b0234ec0450d391b0624389048977192440a8b3487d7037c025835f069a08d425d83eb161e18342e28c2702fa05ec7d4802b0356227c360892d887a241616d8b9e8d8317b41eb8f7b0b461b04320489f82fa05ec0d58cb10fca31e41eb8f908fcb01547f6903e87d7179406f860d069a0d7c11a8c270a320d543f283eb0a3e17940be817b069a0d7c11a8fa901be17140d5860d0a220d6c36c84ad0cea168c320801b0db20d7c3978f2f113d1f962f280df0c1a0d341af82350b8a309c0be817b1f5206ac288835b0a3e1b4c36b86cf095a1c246378027113e0b0c3f2864102de1adc35c8140913f05ec0bc81150c1224a4496890516c6227a637c5e50356006c83444bb80960d341af8235184e2b7c30484ba98931b4c5794c2782fa05ec7d4840b1f76174456b840d15a51746212841918a5012e06f804b0ba2309c229840b1f7610bc56b840f15a5309e0258c2708522b6a613c04b0ba2102c216841b18ea341406545d1809610bc2e84bfb86be0d540be80c31f260b225c8c75d00e12e062398b2c95f3030c06348838caa32022e8cae70caa017a25dc2db15810fae39486408097017c0bd817d00960fac55c8ad31f522b0c89486551f422b9c414817d02f63ea456185ad203a197c56b84bb15b50fae02f80df07d62c242e8865518c631bc30688830eb63f8c4208af918a617bc7bd84050c8212e4635870f0ba63c947e84af9a07e209463586cd18cd220e03c8161172917460158829105a3e8417c912900f201d45de816500a630d40f58be287d7017c06f817b02f205f47d483eb15fe16b401785d1105220b47d082f9037201e4147814302a2056c57d8af9008e40822e8c17d02f63ea457f85ad0caa407432f8b1516162c3425dc4311f750fae1f5817d02f63ea432f845305a90fae015821d225243b43c880070ee2025a025c05f0096037a175c2eb0be217b45ff42eb999617d45fb42e980aa0fea025c04b0eba0be47b7882d05d63f3a025c5d107d616ac0258f6f105219547e78fd1203a173c2eb84bb11062c2c6408c8917ce446c174811f1661220e0be888317fe332c58d90e722362cfa441c409110610148c28b7e910746145c244bb988a31242028c4c809700c42d583dd0fc60f8c26c849b009601e40b08b90809701e403a81430096014c0bc8bfb20ea2d1a025c07500aa01e40a8814302f605f40d681eb11062d5402584ba910705e43fe811105722e023f2c17b02f2011408745d187d62ae456785d10bae2b1c0f58ac322521e543f582ea8ba300dc2d5817b02f217f47108829157a3dbc7d083e309b209d424d8aeb15860ae4022811487d716ac0bd817907d617f47108829105a3dbc7d082f9206e2ae455e803704ea0f8c26c8ac309362bac02283ef857a04521f5c5cf0ba2174c3f2875d07de40dc1f547e59ede0baa25dc3d7004d0fbe81b8ae685d7174c2e885cf0b560bac57383eb95de101457942eb80620f820eac60d1ff5017e06f8b0507d6306402f8c09159600ac217816500f21d7417c8f6f1f4220b40ea83d507ae303460881f58baa3f3a0eac1d5181a16ac26c84bb1f9e3f446138bdd0b9e174461585c10cda06b471c8c2283ab05ec0be8fa90fca2edc01385ad035a17f42eb8bdc829306ac0d681f480bf0cd41f58c1901be05ec02f8139026e0b2c17382eb17ba05248c68fe103b2014c56541498a3e146426983d71856175c25c817b02fa463c01381ab176e16b40ec83ef00b21e8c594905b03a9017e0bd817d16da017c0a483d52332009c0d68bdc829305ec288851f02fa30348488b4b095e127c0a4888310fe009a848c17b02f2144428f810f212204328ccc3eb039a05ec0be8fa903ed463e2118429231330342298c1480bf2db41f58c1900be2f748c4918d885e2b2a8c4c5d71fc217f441682f9159646160a8807880bf017c60885f7183200a45b685190a3e2b2c2178151230a30348c484d51ef5462603c875d1ede13643688c26a30b01442178fe1005201240238bb71696390c3ae82f91f4220b40dc82a5184e3f443688c2a80bf00a45b68c190baa105c424805f0fea1d94565815100e53f862d585ad181a01245db4fd18ba617f20e3c1c704691f960248047176e3f445a543eb960a05f40bd83eb1fc2009c1ea8c0d006e0f5c608840d230a2edc2db83e10fca1fb47f18765159640fc8c38c2b0dae30228c3c05522fd46161eb8c1107aa303401b840d03da07c45ee8c091596018465b917f82ca01da7f0cb0503562edc01a81ad07d6037c8c2840b230e3f848c48c11159601548bf918b8eb601d28c3c40b03562edc21b8435181a30442db917f0fca0f828c2c1ad17ba06ac5db834d06be08d42ce85b902f605e41aa851106b646143178453230e1c2436e86cf0d261a5460482f3185604541698b4b053a23fa8c3cc0d03562edc1a6851106b6147c36c86df184e12b460482c1093a0a7c4835185835a2f740d58bb7069a0d7c11a859d0b720d54288835b0c5e3f8483d8693184e1c2436f86d318120bcc1608c2b053e0b4c47f517f835a2f7403085e302f619247f1884907f62db425c917782820b2c820507182f605f48384cb7884a1d743ad8f6f1fc6417c81f8c270d9e30aa455c6af231e19d21f5c3eb181a) (ReplayFast.packedGroup 6 0x16b42188c7d02f605e4255810f0286213a83ac4db192a0fd45718437194a16b42188c7d17f7056c42743f5a1ce0fd45fd8b3900ce41d25fdd17b18be136c64a845517f541d683a8c7ca32319240eb518fa23601fc8c6d05b0eb5461602685e3173e2dec0318b391f9620528bdc3f5084a2b8a8bac249029e0b441098ff703a5439e8738ca515c62e8c21782daa1cf136c64a8f9f18fa2e8c16d907588322b8a7f9ccbb0d9e3302536c17b02fa06b4036802689b711ec26d80cc8d1b16dc01e8ff31fb9136e60f847b0a4614445718ba309b6117c21582db0866464226dc4db179645ec589847b15c62e8c346817b02fa31f420a82db14da2fcc0d68065004e010c01f8c5f08762d7c2db819f03de3102536c47b09b62b8c20a8ba305b62f2c01785230a22018403a875b0c923f8c873845e8d1b144434644dba2f62c4c0bd817d035601048c28bf322ea136c7d4802718be0f5c63e80610bc629b45718031230129b68bd8b1302fa01040bd84db0356009c1eb907489b729b463e84db231e2dea26dca6d18fa463460f8ae322ea464c26d83f4a32701e40a58ba289b746145f9917509b601343ad86491fc6439e87391918cbe329226dca6d009a45d48c2847b23222b8c5d184db05b607c421d519194da31f48c7c063231929b60269175230a2fcc033806b15c62ce45bd8a6d18be00c460f82490cbe01d4652875b0c92075c0e985e105a2330436b8c4094db01ac0339175230a29b4652865f183d29b65bd8b3917e60d7c1aa835b086607c460f826118820bc412482d114d94616571918502f605f420a842118fa317c0368fa8a30b4614032806d20eb41d459c518d88de2ce28c2d17b162605f4020847b02f63ea40d5802707ae2e8c16d81ed087545ee23d85230a220234232517588562b8a873c43318fa178c82090af07f6075c1658b7b09721f2a83ac46f18f941c605d9069811a11ec064505b8eea02f27f6c01301853f8603280c29f83305464c8e3f17d53e4e6408f9196fe2e7c5fb4f258a660dec3804e398296017a70cca6f148131260cb886c95731ea43ee4a6f88e229462378c809483148c28c85110a3e2ccc7d1846d1661136e5f98b7b18fa310464a85e3082a3fe2262c03717f62aec0328ac700c62afc26d8a6f03e22b3c1688ab9159613145718221069a0d7c11d835b06aa0bc40608a4104e20f045284a6f806e2fec55d806509b613145718ab900ce2b5c5638063157e2b0c0f981b70f1a192482082dd0dae2bba262c4db006e2fec55d806700ca2b1c0318acb06be0d545378ae704c6092c62484c494df136c01b8bfb14de2aea665c405022d29be30685e50182191226dc03717f62aec0328ac7159629bc1258ae704822b7c0318abf00ce136c32d8ae289b72b5c26d860d102219142f68aee94df2aec0328ac715be019c56b85e300c62afc02681d70f421f4c42484db882e2b5a262cabf158e2b5c28c835506b6147c57782fb09b6131416e8a6e98df17bc8244c2788a608ea5fdc0bb018d2ebe35b84d28bbf10642ef4b9f82a212fc14b404b807a012a5cecbcf08e62c925b1c65516292c26190813115d71afc17a4a69973a2e642368ba4949f2cd41248bee947f1cbc384492d88de2c92251c35f06aa128a479c46f16590b1e629805508da11bc6318b2d0c1a1794322825f058e2f8a470c32903e500de01b80ce913f1a1c33a4821884a10ac62b46c182ca30d233cc2db17290fae0ac829d12f509d632b8ae6828f01d47fb8e3e80bf014c71a8e3e809709d47b290ee806f012c02f83eb006e2c3c6548adf005619e40a3882117de014c71f879b0f423e8417c807508162fec59a86c120e2011c0228c5b04ea2f1a410c3d702f605f40d685f7004e011c0228c5b178e09d43ca82f90d822cd45fd840b00f205845cf46c19c32446a0a3c679009600dc56f83eb028e2fec063414796b6102c218814718b519e6025803701be114c63c8adf18b61044496460b97ee2f9c2d9c473164d00de01b80c6896b3f0477344a384c645ea1f2c02b00622c2201bc34d06be00dc11a83eb02fa0d7c1aa80c303da098a01bc3eb01be114c01b860900be0d7c1aa84a304c6099c0f690d715fe07bc25a83e50b660b6c5d745b3a32645d410e85b313ae0ec462645b3972a10445cc43e58da60f9225ac34d06aa0f02251d17b018d0f9686b85d105b62ea43f28b98806f017c1f580df0b722ae4360862f0c1605f40bd859d0b36009c01b86d915e500de5698ae706be0d5425180371576099c12684b4806f435c56b85db03de07b45678aeb0b6600dc1e6834d06b62b0c16081a3043a0a7c8658a4f0f1a1e543a187eb0cf20f9225acaeb069a0d6c0f681ef15862b3c160821d053e28fa251cad315d616cc573835f069a0d54288835b0a3e2b1c131824b22f62aec02c8821008a07c455e84b50586128c5674821958e2b0c86588211c7d1b065698ae706be0d5436081ed04c607c40f68ac704962bcc3828acf03562b4c1a685110a3e2bac384889f008a070455e84b50947128c1508a68913f05ec0be802711c209cc39c88f28d832b0c2db90cb0b6e087401b87910f2a1dc43f587e907c22aec86b840d15ad0fae06f860d07d6227c3604aff805e00ac57f489f8b7218bc2f2834d0a320d5428886410e5e1c2436787288d83037c229804b00be2c3c56f8c5b0056)))) (q (q (q (ReplayFast.packedGroup 6 0x10ec1eb8a6d00822f1c2db803f15ee2d6a21dc7e301be115c21d890495ef00c403a875d1ede42da441c7e318b620762db80310d591f8e22e80de8cf301bc06f88830cf200c457b4679910601bc59c88830cf201bc06f87e315f601340338457182a20745f54afb8fc6220c33c806f01be2bec5998beb00a62c3a599c35f06aa31bc0628260961f175c587481d96663f2c40e4b0f81be0d7c1aa8c6f2302098257dc7e3110601bc57d8c1515fb115c06f4afb95fa460c57d804f00ea1d6c3248f8d17e52bf605d8afb8caa2bea3f1c06f0cf20f5c536803f1106037c3f1845716b12bee29185190a22147c7d180c51931220e32f888300de010c23d8b8d08820b6a441c06f15fa19e41eb8a6d15f6220c03a4afb81be1d747b7865f15f5220e029888295fb01bc06f865f07dd19e603780df15fa2c3c0188b3908f6117433c4b3995ee037a587c65f01be2c3c02a80750eba3dbc63e8af6961f037c22b8c748cf310ec33c4afd81be304402a83ef00ea1d747b78afb88ae117460a8fd518192bde22b845d18ad293e22e8c5287df00c422e8c0c85d7014c0098029230101be01b806f00ca0bac1f78bf317b90fbe01b806f00ca0bac06f8a4f183e0fbc57b802b16c62c1257bc037009a01d43ad86491f1a18dc01b806500c63e4a1f7c037009a30645878bef195200ac0a342eb949e037c60f806f01be183401b806300ca293c0268af705d62c2c5f38b75005601d43ad86491f1a40c412083ef19110bae01b804d149e01bc032806301be183457b8afb05d617b4202c40516392bee06f860d005601d43ad86491fc62bf45b58f8d04820fbc3f28b8295ef31e45878bef16ee00ac2f1881100ea32c43ad8b3907dd220e32f8bdc85d72c3c57d8b011636106c408406f949e01bc1758c78822f1c1462f81168e0b14641aa835b0a3e19d4382872885d72cc46088b0b01be2f6488d875b0c9238f45f380371882220a037ca4f006e0134037841b05d601a457b802b00ea1d6c7f18b3f00d22bf45914b3f806e01a406f847315fa31045bf4afd8baa212257bc5d508362bdc57d911315f90bae2ea841b006e013406f835f06aa0984175802b160a2bdc580881d08e61e8458a87d30c1a0fec1f784bd16350bae1aa835f04c200dc20d804d01be148c28c85110a3e01d43ad864905d62ca45938e3f1f4618343f283ef167d0bae20d8037009a01d43ad864906aa0d7c13080df08e60bac611860d07de1f9461542eb8836037c71e860b0c1a19143f282ea98fb16ac1f0406f806e013460c8b0f166a00ac20c80750eb619240378b7700d22fbc622c5e3102901be59a8037149e0464622806e98bf183438d8642988b037c2398ca9188317c43068fd8925b24b416a4c1f883231e45ecc42d084e31d42298c529677177471f81d704a62ca2527c355006e019c1af806d04c201ac02680df149e31bc2298b3b184630345ee8b2918322c1421390de96772f6460f8b3b0caa2cd260fcafd0eb619245f9881d21ee32a25f9cbef0caa2fda5ecc0df08a610bc5d1c42518b5293e01b8ba3149e10bc2158c90949f019c036804d17b22c3c59a8a4f231d2f66026806d00d6019c32f8bcb96662c345f58afd00fe09248c64afd80f2446c57e4ba386aa00dc033835f00da098403580df17ba2ca460c8b0516da3054015842d21c2446c611875b0c1a17bc32490311856190c38d8c3096f73da43804b5f8dbe30c2595c46f15752c4e5898c4495fb2bf40a58afa962711cc5954ae38bce41aa537ca4114de11cc64c44db9696127c60643f582f605f42cd859d004d0fbe2f6864481bf2b8c5898c5f07ea102c1f7875d1ede1d6c7f180df18fa136c21e43ef81be31f402a8b1318be0fbc5e5803d07ea102c5af44dba0be40fc7f940df9626317c1f78bcb007a0fd420580df09b62d7e03b81611745136e5bd8b5f07de2f2c26d8c9507ea10d46528b1318be16dc01e840b02f21d7417c8f6f1f4220b482f83e303723f4465d849b051e330408884090da205ba06fcb7b16be0f5c026805317e629b401f80de96f70fbc5e583f51626317c2db803d08161d260ad83f7216d0fbe5898c5f07ea102c26d8c9507de01145718b5f0e9231f421a8ca50fc7056c1fb87e28e930fbc5718055008a2d7c01483f50816056c03983ef07ea0fc4589843d18be01145af849f15c6056c02a802908161d747b785930e9232ea1f7cb1318be0fd420584db192a0fbc652843515c631f4018805503e231040f6816500ee307c5f9875b230a19245ec47498d9e1d2404a43ef95c62c4c62f85ab03560fd4205817b02f205f40188fef18fa0f5c013804d00d633145bd8b5f02a201dc3ae8f6f07c6417c24d83ef19753fbe58985fb07ea0fc421e4b3984824642589c4db192a2ce422a8b129673136c64a83f515c641d45af815b1fde2f2c0be817b1f5200ac2188c7d00aa10dc65285d5081601dc3ad86491fc621245bd806300d22ce45f98e3d183d41d67f78bcb0092136c64a83f515c600ac2188c7d00aa10dc652840b02f605e483a807705f220b44128cbb21cf12ac1f7507580922b8c0bd81790286059408682b518813fbe571802b20ea2d7c02384db192a0fd4571802b20ea2d7c21b8ca50b5a10c463e840b02f2439c65d8825105244444278fa116f6050c7f781b8a1cf41d45af84db192a0fd45718437194a) (ReplayFast.packedGroup 6 0x15e40eb8b2708e22fda175cb7117c6318c61a85dd1ff10b5e2f49048858f0b1c32b8c571f8200c47e542c7979e20746314247976a20745f14021822e05540418037048e01340108c7514da01ac0338bca848f00dc12380670195091e01b804d0106055403780df16160fbc01580750eb619240268c811c7e2f9c0328e18810701bc06f8055010600ac0b9824715fe2c340f88b0702ca01e43ad8fe320ae2c6c2f3846d080a2c52123c0df010605cc01883f108ba04745ca417388a6115c1f2408381be11cc22b82c708e60fc40aa811700de020c53781ed035a05ec0be8065004e0f540b9805500ea1d747b78c5721de0b520b9c17d02f606b401383d507e211b45d2811d88720b6a041c08d00aa0f3c0b9860b05d602ec251806300ea1d743ad875f0c923f8c3c584db1f820fec236846b156e2fdc5bf81a5034241040a584c3048e090c16b811d01061d12175c3f1148238641758bea858f11cc06f806f0b7218342f282c70c5e115c10882330876037c22e84570bca183402a8645048216cc12f868d11e6315a2d9c0df08ba015403a868d0eb62f8c32481a08877015416a80750eb619242378645164a090412f81a117690b1e03785e501be1834239805507e216e41af8355087601d43ae875b1ede19243228241034216cc1308ffb03da115c16390ef12590b1e1ea80df0b7218342f2859f07e20b1c62b45b381be031412f8b8b05b6117421c459f8042401221dc5e50c1a167c2d0843a88e700dc06f806f08e60d6c0318065003e16e42f280210c1a168c02a80750eb63f8c32486450c8209040d08b6b101e1abc5ff435b8bca18341af83551fb600dc00f85b90bca008430685a306b6147c2d986750d0e07b47ff862e8b67007c2dc85e5004241aa239c05500ea1d6c324803702aa01bc33685b300d211cc2bc85db162a05a40f68b9c88e7015403a875b1fc60fec23984bf16fd11ce23984bf164519b602a80750eb63f8c324803700ca018c30583fb0cda38fc25f8b6a8cdb00dc03280631f21182e2ed85e317ed16ce1f8860b2306068226dcba51c7e2e2a1f7c01f004216e430685e50b46190428c835506b6147c455415581be0fbc0aa44bb87c23d947ee43ef89b6305406f83ef182212ec03785b908720f543f18037160a007c015846d0fca308c5718c2a89b7037c1f78c11097601bc2298c0d0062304402a8cb700e905561f78c1102aa12ee208841523110fbe06f83ef085610948c443ef8976019c594835507ae045c536835f04c22f74029806f0bd2037c1f78b0521be136a1f7c4bb00d62db40a8835507ae045c536835f00ce09845ee805300de17a406f83ef00ee1d6c3248b3b09b7412461144bb87ae045c5368bdd00a6037c0bd817d006e009c1f7845d035630345db842515fa12ec5b681510cf201da25dc1ab03e6305428c85110a3e12ec0b384af09b62e342b78565126d12ee0bd8511027242448b28b4b09b6056c43f4117802600dc0218117181a10940098037007e045c5a58041176e010c606806f16be1d3c604401b8bd2004c01b8019003616e4306866c822f004c01b8041007e010c014806f022e16cc25d8705102a07bc4748055162629445348905173929a65c08c6294a3004c01b803f16c211cc59049059106056481c879491d3314c5aa8bbf033e30e240ac013006e010c08b84bb0e0a031421c82db14d11d260cd894a8e0b004c01b80430ba112ee03785b30bd6004c01b801b01be16e430684bb1ff516ce3a48117002600dc00c801b01be01bc2dc870500262f9c5fb84a30b651d2608b8013006e010c03780df039a014c2e887490946460c40a875b0c9238fc0eb85e31901205601480748e93004c01b8019003616e4382c60d0bca19b62d184bb8cda183400c801b08770d34288864119961c12175c053039a01d43ad86491c7e29447e04117802600dc03782eb039a10ec02985e9008200fc02180290032004c00d80df0b72208425d8117168a19e403a4117808620840298e430eba1d6c7b786491c7e445402080df0af216dc0eb8bcf0482006400d85b9069a144430685a30c86045c336c0b70c5d12ee410805301be2d445de815b1c86017c858875b18c6319c324860d0b4619b463585e1102a460459642eb80de004c01b804105d612ec02180290e9207bc0ad80790eba3dbc7d088e9186a44145dd48e9802600dc0218041005223a45de859317a523a644190f122f2319a0cfc5b7033d220e2db90c88e9301bc009803705d612ec01f874903de2d3a3a4c013006e010401f8b4500862d44014816500f219e63ae8f6f21dd12ee1758013006e010401f804300522f8c5a38bb50b6e1d2221dc013006e01040bd85190a3e3ebc0f983350dae0c7c09b84d485d7004c717806f85d610bc175806f01be11745d142eb80de19e460c87e318b600c421d8bef11d231e444185e300a601d417584bb0eb5220e33c843b17de014c03787e318b600c406f888300ea2f1c3ae85c50466072c7b781fb056a0adc5ad8593195923a633c843b17de014c0378c190fc6316c01888e900ce2cd403a875d0eb63dbc324904320a923a61eb867900de05ec0be88e9178e06ac020802691d301bc21d867917de014c441443b8cf201bc3f18c5b08760f5c536803f00822d6c5e385b7033e241461e805116ee46540a188e8920b19e403787e318b6)) (q (ReplayFast.packedGroup 6 0x16443174b778a7a3c025bac543147f0e2434a8a3e96e314f47d34b6d86d60ee2085c69b0a82042a1e3c3a7078d042e0858f00964317147aa44fb89f61c0216cc39d0f560b622c3c101164107461cb83b8839f07440e7858696d7018c09b4b63840208925b0c86320dd2d7e78d83b889f713ec38b4b5b873a28ea382c32b0e092d6679983b696a314c45a844778aaa11da5aac53106da2d460728186969f04b43a54b4b8b2a166c3204b4786f63c725a2c4950d621a2c33a4b3b811a2cea59fc24b1c21093e166824e8fe30d6411a42af855e0d92127c39905a6093c3f84b3b8eaa0baa59cc2810d720bca0e4c1c906b52cd620585fc9667128437f4b3187260c0c1db483d907a1a0a596c36f0dfd2cae363872c935f0db41b589ae9653154c3d94b278d3604141624b258c7e3ee2591c72f0d72408c3844b2183820b1258dc5551b892c5647a8868962704bc1ff84d6961f142c28d8466957b06c455e4b0d9df6424a585cf4905d52c1e37b820b06c90b6616c8254960b18841008226960314cc3804aff82f60a0c78f4afd8a660dec0c38f491e212bee07a8107004d2bde79983b895df0f9c2314ae7872a27c2571c1e902dd2b7e0dd82c494df0d641a5835f14dd2b6e1ac834b05812b3e21f845308792b2e30486ea8ceb0a1433a4abb8c0a2aea563c6090dcd2b0e1408ac183b60bca55fc6b71d352af6141802695771a643734ab78d321b8a22fc53d07ce117c2564a71820a22aa537cf3b21320d92536c393141d29461ca8a5094d33ccc1dd4a51872629c2156c2ad06c9293e29786210e01290631f85a2925b082c30a490587263cd247ac757076d23ce31e86148cdb0e1c336445f8a36117a474c1c303f922ae1f384b28d7b1acc35e85a2909f06ec0fe47bb873a1eea410c37b1d81207601c90b0902b1bbc6e74247881e091a407c05322e91ff6029917e8fcf10648c347e588321f923f1c4230fcd1ece1ce8dc48f4716a47e840cb8b6a032a3c5c3a722850f161c183c48eeb123c8ac475f818203323a7c19922dd051601681448e270dcc6ca4705870a41da234c42f08d106d601c81b48d83016482a44a38736128a175c37b05d51ad601e90ee834301840d046af8a5e44ba2c9c42520bd00ee01d85928d1b17bc895467982ce1ff2336c541197d182e7988fd683230e040c8427f8b8a09fa2d9c3d714d9101e03684068a47012480c4519875218fc0ef8f508a23153c24090e489b70dec29987851df6061c81d8f10898b14bc072837b030d130e1c481050d3e0b0a25dc1db1d31128e2a987b288e715641d3872888e302b48a0446b815e457221dc6b905e90b6677c87170e26140c16c8780880b0d4c1a3823687eb0e1c0c843af874a0eba1f7c69b21a50d6e1c2835a87cb0e1419581bb06b7358c83b42eb8a660622172c6b70dc9064e2a2819285c718b41e542d78d6a419a163c63b14ed09fe0208233039509d622684590a4909362e081d4848f00c48be417385ca0cf41714155805e16b4427411d80a63e3208bcf6f1f423dda06fc5ef0c81032e15281b8817b004c7cb406f87ce1102026c6410d6e392a010c0630185006e06f835f06aa008400d8abb00de2b6c02680bd15ae17a4065826108e2412457340cb804201bc56d804d098a037c05e8ad708ba2b4c20e83d714da07b401f8ac3157a1d3c0f78ace817b00840378adb00362caa026c02100de2b6c56f865f1595006e01084c5018a008400d806715ae018c55f8065158e178c02680df15b6104c23690af10222b9c3fa8aef0f4617b40d0824118be2bca00dc021098a037c28c8511018a2b6c560856f0aca032c569841d05b610e422083d70aca05ec0be80bd1596006c13a40cb82f605f41ea8043017b234c01340838b6e00f425d406f80422bf4262402181be008403785d108a6465a037c083006e019c06583d7022e29b406f802108a601bc2128be280df01bc0aa802107ae045c5368083006e01ac03380df06aa0d7c13082d708a605cc2f4840b0a32147c05e86d709aa40ba05ec42518c61b0402f40838042037c22e806f0106435c410408381be0f5c08b8a6d00de0d7c1aa826105ae008420580df08ba01bc05e90f3010502f606f803102e6315c596847118c5020e01080df08ba0f5c08b8a6d02aa10945f18b9518c638e45b8402182aa045c06f806f06be05ec1aa817d004205cc04183d714da10d486b826118de460c47a8027009a115c8c180750eb619243ba80bd16762c0413f8b26817b148c28c85110a3e2c5413f8fa28107037c037802102e6114c041815518a62bf401b804d00ea1d743ad8f6f0c9202f40328be71c7e320430685e50c8a090482181d6817b020c06f806f00422bf4585815502e600dc02680750eb61dd4598835b00fe320412680bc8043091c04180df0042293c1ee811d1731091e010811701be05ec28c851102fa0f5c536845d05d6009c16383ef048e315c1f28b94848f0f5c536817d02f6009c0d58247006201d43ae8f6f208646021f7c5190a22014c5f58b8b07cb15bc2b288d2858f0f5c08b8a6d058e014c0278b26858f0d541eb811714da0d7c130815502fa05ec175802703560fd4010806f01be11742f48645058d0bae010806f01be11741eb811714da05541af8355009a01ac033826105ae460c16381f105d600c403a875d0eb63dbc32483e11f82) (ReplayFast.packedGroup 6 0x5b46c78e31054a25ea849c49b094241ec0238d8ea123416c36b86d321223a542198bc2a123416c36b86cf0da63a8c3039091093612846c780470c1241ea848c6d30dae424440587651be6058403c50918da61b5c02a90932122393a849d05b0dae1b3c3698ea303da398c71885b5005e05a46af845508ba3a7432e8ea0a123416c36b86d321221d6c3248fe3200612e42f186d70da6398c3609041034235b43e5c2cb0f95424602a8df302c213e42b28e9d08aa357c0158072a107054425f84f4a0b71b4c36b8e910d9e3a8c69185930fda1d94018905b00ea01540288e951b7618245e150038bc6400a82dc6d70da6416c748507d8d06160486350779d1a109468d507590c63bec7924af79dc6066c57b506b8f0a419e40c8ee6a0bf0e5c2a9914d03a1416e2128d229a33343c2068d108a3734642068d1a8a1b146c28684aca0ab14f42564bbd803a2ef2821d04302ca109474850439a66348c20681531a7a2f0c678460b86d209cc310860a823709e408d503b84e62db27d5c28106263eaa18cc37f063140e61b782730c4243d45b64f938d2a3e4a811c6170a21406613983b4a00b0bfc1da42a98e720aa2734c3a90e4d3026311861490cb1bbc10088650f652dee1b98186967339a4213841b1cc92c6e18a8b3895970cd456547e7805e1f9a479c31d1811161e19485868e9f083c479468d873a2c6a065c03901950d7e1b9874e869b01ac346401b86be006c30b834d0475015e02b905a851714ac5bd418986da06220bdc17b05153ffe4d38ff9833225ba0e4c5bb039129ce1cb8395072629ca7f9c961033226627f7c2c1220e0afa7edc3790dfd3f66098907c9e670d1c17a4b279e6622ea49ac32d164d22fe27184e9126906265ac8188892f03c424b4897917e066c44b4ef78a9e152c51b44db89b60bac1ac8ef69faf20642b34fd58bee168a7e5ca3509ba28ba749ca1909ba285a738cd19081e346a734ce69082239c2747ce8f08223a4a7e0c7db07693ebe1b68fc29a2b3454687840f1a213e9e28d850d09613e8e1bb81869f270e243864f9186a20d1c1604f8d8a9e0e5c7e14f6583563d927bfc39710293dde0b2821a9ed30df48034f3589263cd2248c28509213d960d7823683a30dbc0e8468f8c2e006a24bc4970d1d3d6e2dd85bf05813d1e2de907a954714ac2948aa2953f27242758958930f261c4c284e5153d261e27584dd130d0cee1c4833b0e191d260d587489e7702ac0134f358506420a347c283217d124634784909e67066c44949c78a5614b429489c69e3b0d1c3964749835a07ca361c6c312c606644cd46c3833a1d22159c3a70d863222156c2b305590616379828103093b0678d83ba96bf0dbc5af8b2c91c306ec4704193815e064a42ac5410f111a2634488548f4f44ec3d387b2983f14fc60f4cbb872e28ea153c181054d32567c0817096030dec3c28efb05d62c040468c948dc719dc65d41e7825a079c17b45c18b72170437140fb81f6283a74fc5b91ea91dd62a087749d3701dc3c78fdc9d0b0c7c0ed900d075d390e2e486a09c7317140e54e2f80d23e225cec3350dd103ee5ce896a816702cc07d818c9c3306c4012801f02720bea6e7c1cb008a05c23b5c3730ed5371619a816e8ed714c43b54d9582ea268a6c4c5c10d4102d62a280fb016930260948c089ac71f842514c5f86de0bfc3578f1b1fcd2ffe34d8faa8fab038c62f421786e2085c14f82910fa90e0e1c1839f17fd0aa61c18806831f0da415440b5816a063a665c7d9198b3be45e34cc186de1c02339c5f30ce532fe10083710ed11c0e1ba8702997703741544cb78c8e17e2658cf6b0ed20a6411342e3871a0b8a534c30514d21c4a05bc1bd016d32b60df823497c72f8c78e4ca981c604346bb4ca58d6e411264ac61704711e5e1cc879699231b1c82240b7816e08d25f3c37317ba3d6c5f34c8985120bca640c1db074a3d4258ac39716290a2e37a828b06c931e62cb859d0c8131d633f852f01ce3622635c301054d01be304806e824f0e841bf901082470c7c1bf8e848013049c004812298cf1a4c79b4c159e3a3c4406e8c1498c70da47764c5f81ce271262dcbdd1e921aba629c37b18a5315e1828b590e25314e431886911eb2fac47a4c418d7e1ba25ffc7391d3d201e29f880686870d0c13b8bfe987b18cc31b8a7c8237046c3e04c39850e0bd254ec393072e2a7261ac31f05e530ae2a186270d221c1a595c3a716550f2e2a183cb0e12188c313909e984717a42d14c1f8d261c1a60cc60903f5303660683ae982b19dc7804c1185fe283a606c35909752fae1bd8bea98130a1c25d4bff85e6073412a4bf786860a4411247c187361a943e084a28fab1f5442e86fc97e71a242484b95972a146c7e34bef8cee1b925f5c7851df63c741508f1097cf03ac8a346978d2e1a245204be3854a3c425eec3730a6203ac0c34bd98a6603ac86a4bd38fb62f3e1c983b697970dec29987851df60bac7a387008f0f1e1c3dc82a690ab1a5c2d1468587b60f542564681871221522bdc6850af61a025e3c39720dd2efe1b58226948318f45204bbd8026043a5ddc3890d3e14fc3864bb58c66251a5d2c13b1b312e8e4288f1087fb0ff421f4b9d823628ca5ccc48f172b0f9c7bf4b8d8b8218ba58acb150e2d2e2e80f86fc970717143174b81891e14f41f384ac96ff))) (q (q (ReplayFast.packedGroup 6 0x308a41dc2db172d20360af8b968fd3121c21f47c78092439a3cfc5e903f5180e3018c3704d61e743008c3e81a3192406846038f3e30ec3018c3f048e2b42301cad10f3e30ec2088be106c20d5c37981ab0b7e302c3e386030bca098c623824b0c6629e23e3cc0b17c21bdc1b086f506ae1bcc2d187c504c6311c125863311f91f163798b4a8f870d841ab86310496098c30488f68f3f1bdc37a81ab07ae1e7461f85bf18451e762fd81fa8f2700b45cf40df8dee1bcc06f47918c822ba23c7c42722451de62128c5c8e8f31cc2088af48e431bec56a841918a91bee206842515b11776361896b0b03286c0cb89a28aff195464d457b882e108c62a44cb8caa333a227c651194d100632a8bf8861b19dc30b86fa861717bc3254309984a194c60b42d18ca6304c2f78c24859f1bdc37a81ab04d6168c62e85c9007632ba166c5ed0c9509ae37b86f503560f542e585a28487196c5fa423d8cbe2fb210dc6551905074e32f8c9a82ef31ec62e841115c105b62d585a918d104f610f8fdc824b18d440a40bd86f218841454099871214e4767405d8f0a3bec3a38f10809b087c74d4009870a3c7c58386448007002420586d70da6410c001402982da313469e40038da61b3c02b8009000605b42278029084a02f46a68d171a1200f414f90f10f261f1c026830c80533aec7298d331d6207b486b8e371ade00bc109878f21e1000e36986d700ae002402e80291d6a102c73680991ade0164124816d208634cc7588bc31b7a0b4440781d300061e7c81581250972392a04cd0d702da3ac202ec6d308161094206805d178634f202ec6d300ae002436b840d084a102c227904319e234f468b90d705a2017466d824903a61e7c3e3830b1a2e01361d88d00805311ec22740098da60024014804d0132350205ec1ed1a15026621590f91a15013672b90f91a8100a600486d31a8200243698029194210ac57940298da61b3c004804d027a00a42058bc3017a015c30385e702a605dc21582d50356442c24d811f0542364c81783d5013105de02686d30d9e002409e802908162f0c05e83d500ae181c2f38d090356442c24d811f0542338c81780998d62132c04c85a2823f0b4418487c3023e19242bf413d9da210ac6a6402980ae1b4c004840b178602f41688607053e16d4014907b0936047c0a98308823f1f143e1883b0c9241f205ecdc1085633c204cc447105d00a601480471ada086a026c0090da6328c2158af480130f5420586070bce1b4c22a800921ae047c04c8357069e1bd41b086f7168601342d18ccf035606b4229823d17b6301c1358cc70446094c46f4099823e002486b840b1786015c3698099170a2d0487c8c0515e600ac4078c308133102c00480990012102c2f380bc823f002422a86d3023e43e46ad411f88aa1b4c02b840b00122f0c6a88153163a1b3c6b28b1f05a2026401480490436356204cc00d0c0e1b3c2f3907b08a2112c4178d8e801b132c72540098da61b3c02b811f08aa1e44004813d00a61e740158e3500121b4c22a879d0d9e015c3c8811f027a014c04c800d05961ae482087ef03a6177412086471d890266015813d00a636ec205910b1abe017e64290f0801b002436984550f3a00ac367860700ae1e4408f813d08a6112c0298dbb0bce126c1f6809900e21d743b0876f0ef23e8441d87c721e2357c200800d051e072c00d841900a6323c02f882f0e423d343658647099e09046df82d103a5003600681d70af21604341400d86120b3c16682430019026624d86d30d9e36ec02b80990056014c20c8ec300e20a843ae8d4b0801026620c8d90801b15ec18686ed06de0ec41368097013205dc00685330f0203b43c181868f3b10646b04401883239da09ec4191ca900263c886d30d9e36ec02b811f08aa1b5c69e8d0b0bc6335c20581f31a2e114c8858d4708a2112c110800919e2100467184c71e0200cc1508493101a0b2c3b88cdb00c604f23b8c6c10fd21dc43ce4d4b806608843b7877901da003404b480d9f9a4102200caf315ea10044174009897e2034168879f20560022200cd1701ae133c68083b1018e018c0a082cb080241023c8c6d30f22015a08fc45503da357c6dd8453023e1e460b281631a01047e08f802f21e21e443ca877105f210640178e771ac208747ef8070823f345c66b8d47036e087401a879104361dc416587e919b6047c3288d4a9b77353420c8ec680bf39dc72a805f1d8935066a0841908563afa6a0cd41082634f26b6c16502ba338a6afcd09083238ea626c4251d61113e2278d33083a3502227c42b084a3ad20b6c40d083234ca02bc16d20b61b5c369840b1a4610ac20c8e9d1d2a115486b8bc321f2357c6b68dbb1c9e00ac027807f02a201c43ad80570492398a0b6c6d70da6348c36986d720b642446dd816d1d2a05443678ea30c0e182484990831c8e202a0b6c6d30dae416c8488dbb02a201440b68e9d08aa114c86b8d5f1d4235b4015807f00e61d743b780970442398a0b6c6d30bce1b3c36b860720b642442198dbb02a205b423d909920f63134628909f089e42bc417509fa0b6181c21986d30d9e1b5c8488dbb02a205b483d85e72132129c29e8c4d18a2427c13a90af899640ba84fc6070bce11947258f9d088e1ac42cf50999b7605440b6907b0a7a363e780902e82db3a8c0238049058a) (ReplayFast.packedGroup 6 0x17142e481d30bee07d2121c2db174108f632d8c9683eb1bdc37981f50cb619543208cb883eb00c461f8caf02ca0fdc26c41d383a600ec00581ed0356315462e8c0f02da171432d8c6083a700ec00581ed0dee1bd40d583d50b963fec0b68c8318f61954609416d8dee1bd41eb8fd4807700ec0a3c00b03da2b8456686f70de619547cd8ae88077106400581ed007607ac61f81470fea1d9481b41478076002c0f6814704d617d42fc414787e2015401d800b03da317401881470eb63f8c3ae8f6f0b2640fc6578cb30d9a32d20a3c00b03da1bea06ac6f70de63e6a01dc00b0dee1bd42ea841b00760f542e58ffb01aa413c0a3816d0caa1f1464d416d9842114c60b41478cbe194c61240d581aa106c3b140d5801600ec37b86f50b960f547fd81eb18161954623403b848e00ec63485c90016303c37a86f30cb6318432a8c6516960752068c6f50de617d417786ca8077106c2ea800b03d600ec83c882d05f201e44068c368077106c02a8031221e2112005c60301a2002c5ef8ac900762f9406a824717d1037e02290da81ab0f5c37b852106c6145c28781ab01aa300433985c50485035621385ab00621bd437885d31fa238844148b491ede0ad416684d90936390c5fe403b80162f7c068803b17d209ac2f784008077002c5ef80d1047a002c564803b00561154581403b801603445ef8ac904d61f9460085ed0801002e01d80d5104e1924566800b15b2018471f8ae910220682005c03b01a2035441386490bae1bdc37a81ab07ae037c0a385ef061609ac2d1824115aa17240eb800b093a2bb20a3c03b15d22b3432a80d081bf00ec30180d106560d841a7842308522b5456e8455184e148a06ac03b01aa2b5456680d10cbe196c56e845315c9035601d8acd01a2175c2d581f50bfa2b642058655028e2ba201dc0d10c0600ec3cd8f6f01be0b3c06880df02da034401d8649104e447c06a40df81a2035420d803b0c92209c3d082f90c06037c0e988451851074e30180d100761e8417c8649104e035420d80df00a6445c32d8825163223dc13f8cbc81bf172c37a86f1056e1a8425586db05a1035601d8649104e1e8417c879b1ede034430180df03a60352168c46916cd074e0e9826a81bf037c06ac2cf02da0352167c6f50de20adc2e486a109361b6c63982cd8b56109c83040df859a1f4c36d80de859b114c16682cf0862304a167c2cd0862196c63f42cd86c20d3c287851d22161154258823b059d074e0e9865f05a1074e60b8c770bde15fa01dc0d1085e00ea06fc4cb01be323a01dc0d10c06074c01d86db18e600c4227403b81a2074c325891300a6180c06881d3007620b417c88271fc638fc71e85d70fde0b2c08e824118ca2cbc166903116e6018c1858c55200612e47f88075005a2d4a185c6f70de60c2a166cc650dee1bcc1668c6c922703440e9864b105a0be401890508c9705b4254403b8bae014c60780310b56113c61485fd0b5620a44168f6f05f2418401d878f09362d340a18045056a044c06b8b6f02962e3a227c5ab0dea1bc415b85c90d42126c1f18f590951074e068860303e21bdc29083630a2e143c0d583d50b96074c325844f0ce630b43d18c290db630ca227c64b04d604741208c13108a30a4368844e8fa7172c37a86f1056e1a8425584691699192e41682f900f205845c741d380a6034471f864b0fa6074a47bc2b7197a117458c47d391ee0342325c0d11c7a014c71f864b105a0be488b87d311ef0474408c241202d1f4e59e80c5162d192e0298e3f04d6172c1ea80d10c0607c437b852106c6145c28781ab0c9617b43398c83104a1b44664464b8cb6014c71f826b0f8a17bc32547c588a632e2325c26b023a0904227c6f3196d0b3e15a8522828f1bdc1b083570de617bc68282610c95034630181f117e22b8419580d116f2051c1678c5d0a46113c20ac41918f50b3e2128ae0828f0cac0f88ae100a6306c37b86f50356051c62e803100ea1d743ad8f6f0c9238fc6558b9f18f60f5c2f785a30b4a1724830849d195d051e291844f18f6204420a8cb281a3180c18f832b066a07c45f88ae11836034462e8031028e109482883d715c2014c37b86f503561d743ad8f6f0c9238fc65585ef0b460b3c2d281c516ba418406b90b4828f2b8462e803117e231ec0bb81470bc600c402986f320a21d6c3248fe303ae400c12084b9209a17e681f8cb2828f2fc40298c1b028e32aa068c52301a2105636a8cb481a32fc42278c7b04d632cc2fc80d1162200ac3f240d1889e31ec13585cf00920f540d5845500a61bcc649841508de2cdc0318085004e035c5ae802d00ea03443ad444f84d6306c2f78cab0f8a2c44119844e8f8b09ac2f78cab18360d841a7808d0476114c32b8c928c07180c0fd47c38d3a1b9a3c8c15f17411bee63d841900e9180e30081ab0b7e23f437d86030dee1bd413585a30f22315401887210f861b4c64747c397d2322c804879d8f420be43fe47918a2e0d5c379835d0a3a1e44208879d05e61f0c304893112261a94269892a8f873004616836106ae18243e28263199a092c47b479d8f221044287851d0da61b3c30484ad1252127466847918f2231b43698c728f232f9480487a10fa640fa37dc79d03562b842df860104d62b5447e86f70dea168c5668ac90dee1bcc37d87c30f2123f637b86f507ae)) (q (ReplayFast.packedGroup 6 0xf608b803d0106074c649865d194d074e041865f0479020e04186f70de2170c317408380160d841a7823508ba15ea01ec117007a3174649841d022e090c01ec03d00f6197c62c800b05aa1bdc3788add084e020c1088b8d193a1ad47b788290f461b5464f4083884e002c04182d4807b045c10d811700f600f432d865d192500f664b8ca7083e1b6c1ea8ca700161bdc37a85cd197a00f42e785d70b4606b45fa403d80162f3401e82b6822f1b7c03dc07b191e074c20c8af480f70b4c66a851706ae0d7428e859f18e601ec5c384d50982101c60382fb05ba2a5c2128af480f7167c1698cd500f643cc65a407b80162f6c63985b7007a01ec37a86f10ba6108c15b8e211f9e33445b388290572035c0b38f6f022e0d8c01f849b1b122b5a2cfc59f0bd232d42dd82d30b3e17dc2f48c070be62bd22cfc2d319aa167c65a800b17b616b42f38fd110523e8457a802f0e5617cc60381ad02da170c45f45f380162f6c66a8cb50b5a3f44017882d05f2014c03b81611765179e2cf8cb50b7710bc57a459f8dee1bd42de859f1f2d0b4e0e982d3196a17cc7e986f70dea167c57a85bd084a31ca169caf517862e1c0a8800b17b600bc217805100ee0be441685ad09523e2c603407b801601ec0fe4155801607e203dc5e70dca0f542f38cd515ea31440b2800b17b600bc37b86f50b7601ec2d188fd0bd6323c5258c0680f7179c66a8af518a205940aa800b17b606b460382d300f6244414e842516ce441c63945e787aa31440058bdb0dee1bd41a7835d0bce181c36780030b463344160829f120505563a387a102aa323c203835706ba2bac5e186e88e8f1e840d68155191e05b4628800b17b62bd401785bb0b7a334463990f10f2a1fac2c9415587aa1e840d68c5100162f6c37b83610dea0d3c1ae8155196a17ac2d185bb0b7a16e47ad8cd10e8e331c6198237053e087c524415580162f6c57a8c5102aa057c5d947a1859631440058bdb15ea0d5c1ae8c0705e60bc45e18c8f20821e8417c87e695af1484287846695ab0d641a582be95a72b244ef4ad187aa027c79d4acd87aa029c7954987930e2b322e2c3d50b8a0752566caa1154a13844c44ac99326066c4eb4a79932606644ad4a698d2a459a4a3c85b0ff63b9a4a0cef90d1924fe1b48305076d24e62ac87248b930db42e449318e721d02495c333215524a639c82e29243153c3d94125873a049248ec3a11ea124661bf8f3e922702b411a48f781ba061a475c37716a1232e0ba837710cb0e7443248c58c421eea45fccc7043e30ca2bdc3610af50c3e1be830e912f2064772487b87362052422c1cb03f915ee005823682ef15ec0bb438187020f02410c72f05c519ce3398e8f1a3d206e33f8d809023065c534480d840209bc41043c3871e0652187c30f07851c862a2914a8d0b0e24161443b85020e9c21d46739ce2106c2138e8c8c9b104467d45d1866605c22cdc3751e621aba2cac32b15bd15a61d38b1a87b71f7c3fd84810acd0f561ea864c87b3153c79143d79eba18ba1eac3d507ae0f6c28d83d90832109433990770052000c36c8eaf1d5a1a142e8859b0b2a0f5c1ea8569176a190475546858cd6109420c83d707aa138c274881b1ca207b4719802f0b6a43c414f883c8ce70f541eb83db0a361b7c014451b883210bc2128ea68957103420b8d2887b70f6c25583d507ae1034211851b1a6d0f6e1ec83db0ba319cc2e843db87ae12ac20684231a6e34ec1ea83db0d0a12b4284800309a51a16255849d1195174645f894109be24e2255c3d507ae349420b8d290956146e36c8028895716541ea83d71a4a105c69484ab06620f642cd85d109be13a44a086850ab6146c4a3468587ae0f6c83f84d28ba312ac19883c90e6619cc1ea859b0b2a24fc28dc6410c6634b2255c3d507ae349420b8d2907b2343c01480030db234c425e85d109de146c2558cf68a370f5468783d70052349420b8d290dbe146c1d88cf68ba30f5c1ed8921128209cc26988eb0ab63cdc39f45698ab61a12255c3d5124221ec27184e9123a24643ba889687b30f541eb872109560f64206841915a615a22b5c4231a6d0f6625583d507ae1c841ec8ad70ad10f6625583d507ae1c842e8842507b23ac22b4c02907b30f641ed85690ad614923facdf5082e37da3e9c4231bf912ae25583d707aa1f4c69284131a4d1f4e20e840d1a6912ae21284aa8aff15fc5a3451b87ae0f5428d47c584e23eb23b1c8370cc11bee0dd82388d0b0f5c1ed8bae8c9b193446246738a7a1a12326c3d707aa192e304843c8c071e1477d8b4709423c422fcc0dd168d17261cb83b68aff3d2479244d98cee037457e44cb811a12c65858f2489570f5c1ea842b08323a92026c5b1009911a6028802f029e01da227cb391a29105634f8faa88030de4310852b0e010fde1fb8d9b098237fa1fbc4bf097a367a1f1c46f1acd04f62d8813c86c700f41f1430b8bea1b9a168c3151f610b3e125811c859b014c86e42b7a10a1362135c2db171d086e62c865f18b907d602a802d02b201da0e9c2db1765051e16d8b9281ab1054570403b882e2b62005c00b01aa102c7c580d50076002c0f68ad9085e31ea06ac00b03da00ec0a38c7b1826035410d41478356002c0b685c50bee07b40a38c1b18421bdc379864d0c8230920a3c00b03da07ac0a381ab02da) (ReplayFast.packedGroup 6 0x39c2f4888b10fe1e442f3859d0b1e141c31785f3113221c22f9c53b0ae60dbc13986211c1e17cc70586fd0db621746f58757060a074444645f38c4206ac6e8836f053e1f822f4c0e70a76222c1b7887f0a0e238c2b982730e49039e445887f0f22179c2c78019004a168408686890d4217a407385f3120d039e47680e701c62282476cd810cfe231a344c0250f22006408688a50f221a2443648a58a6a15cc63c887f1b0a35fc47688a51af923b643f81ab1aea14d43c881ad0dbe1b643698d791e0236042e188bf053e0bdc47f48bf803e009409c48a58ca612246bd488b90fe1e442f38019004a222c48588bf021a229407188ed0a6a15cc4a48c790c6635fa476c87f0bce17cc49d48bf8bce141c476853b0ae609cc45f487f90fe23f44818899916214ec2b9830506d21f8628388a704e622643a387e0920723f429d887f0bce16742c789230a0e239431786210ae6249463c863302c2350a47ec87f1126065c45d487f8f2221b240dc0e710351c964808eed121917a63c885e910fd1ab62ce85970e521ab439248bf9216318c4a448998e8e41bc46d483b8a6e3f1231ccdd51be60a7431c47eb897a38023bcc2ff0ef11f9631a86211d051e8e0d681b11e891e8619a81708f230cd43a4478d8a6a15ca3bccb0117a51d2e77d878506ea2fac5f18e308e8f0e5c46d46bd84f22f9a35ac31f158d1ab61d486448d2f1abc78d893e8d13224c07188b08c730a7c57e45f38bce224c4588c5b11ad17a62f388731116316c43545e78e6e42e225bc131096d173e39b8fea8b9b1a4c78045c786e6065c62b45c58ab632922e1c5c306020bfc43b45c390e60c0c480410f803200940d881ab05820afc34d810e8b77188448545a591c621c407188988b47168c6e8821d1bbd168e11182211b95167e0de81f28af71a7c860452184ce0754130451d8956349228bc2810e95143e1078c0889e309b47f3447386620e02221c36f21ea0ee220fc20704c23ce42e2823487d7185c7df43d58f0a3bec60a43cb832e0da42998c5686c71e1477d8b471e521bfa1aec22f04620d921abd0f10cd61e3442086aa869f00c421080530d590d1611080968677021401f82d286171ae4239430980ce100a174ce3d1fee084a16bc129025a2b42169c3d506890b1e1ea833a85730f5455e42b787aa3252135c3d515f509361ea8688848f0f541e5424387aa290211ec3d50d2d078e1ea8a6e83bf0f5416b41d587aa07520d1c3d5049905de1ea86bc82ab0f547c0414787aa3e0a04ec3d5013903561ea8f7c81a30f5480540a387aa3fea03dc3d50b45009e1ea802680bf175c02985ad005e017c3f7807b00ee0c0485284a880f716b4829405f8bae16b46d2405b80a635c410d403b8ab61adc392400182aa3e2c1ea807b02ee05540d6805b0bf600ec00586f70a421bd428b850f0a3a00045e085d500be028c2fa85a30b4a40744138fe305d22b12051c3d50a3a148400585170a1e2f0402f81ad0dee1bd437984d3155a1b9c2e38ffb0b462f440ef82c680bf002c25c84bd097e2f540688b6880030f5401d805b02aa01ec0bb81ad00161bdc37a834f0a2e1bcc1ae851d0b5a028c2e391070b460afc2e785f50bfa134c4148fa100022a3c54581b903c600e453f86a516c900061ea805b0b5a00ec0aa81770dea1bdc0d6807b0146171c2d185cf0bfa20ac7cc88271fc620a47d086f100160d741a79107057e1a8424d851d0a2e17d426986770de6017c06a9057097a00045568aab09e21cac0ef852b1fb629dc4a0885081ab30ec14e8b5680bf017c62540a387aa016c01d815500f606b42fd86f70dea028c2e1830b0b45028e01d805b0b5a05540bb85fb0146310c63f8cbd0baa407414f8829104e3e847f186e7037221240008b7d07f612e406840a38076016c2d681770146035480e882d05f2051c14f87e715d9028e005835d069e00ec1608177014615ec52440a382ee1bc43108a8c80f705dc02d803b00f6068c11e883b028e16b405182b7048e321c1358242856f16b456c901d105209ae7b786b4848720a47e886cd191508f600582db1711068e7c5815482ef016c0aa842f082e3e2c56c415580b617ec01d815482db153c428885b1df21fec38b86530acd045e17f8bce81ab321c14f8c3a80b7016c37a803b0dee0f543a486011fd1017e0058bd5053a2d9202dc00b007601ec0fc824315c2016c06a8779035a05b461f8b79029e01440058bc9005e171c02f8cae80b706b4570805b178605b4121842518ba171c373405b80162f24570802f187e31ec02a80d500b6050c03b875d0eb63e847f190f1195e1b3482b8cb280b70354570805b00162f2461f834f06ba045c88382c1195e0a7c3c8897a822f002c5e48c3f069e0d7415f83eb16b9016e0bb8242807701ec08b803b00b62b82041c0550832418a02dc0830daa32cc7c58c7b00162f2401787e4807b29e44ef403b8076045c041403b807a11ec03d800b0daa3e2c11e8ac515e22b640d185ad0ba60f3c01d86db203a2bb441488270cd612f47f1884110461aac35383fb0736016c31c844308ed08f67c5842f05b601ec36a800b17122eb45cd85ad207e412c7e8421b80a6449201ec117007a020a0e9ccbf0fb5020e00581f6807b00f408b808318360f5460b86f50dee3fec32c8c210b86303c20f826a810700f408b83091835))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9400186ea907b0de41398ec10e011f864d286af133d1f068358bdc8f47156c35b872f07521ca23a5c55b0e950d76005835c88e70e8423944ab883212aa3bcc053222d046e180811a8e9704c4648416984de05a23a4c6b910e91c960298e3e896f0c8425b45cd8a7e173221dc19716a9105618a843a86e30e2420a40df82ce037a0f1c35303c50c2e398830a84a71894496424f80162ee2111c3711961085e1118216839f094c12741a5834a073a1a1c33d06850b6637782d886730ce45fb416986f22c1201ac03502d107262dc81c8855b002c156468f865a2ffa1b0c3211881078e1b081e28be71cbc403459787461ccc13441af850e04a474c4113871a18b478140b981721a3c3a381af03561a843e080e782260e142f940b98d1e1d1c34787490b2e1a3c05c85d902260e14458827102260e140d581af0d42007c44988fb11f21ab407388ee8173185c34787250bb202e449147258c2e1a3c0d781ab046a0e341c583851246226c48085331e4a216c3aa87130f2221da2cbc68f035e06ac39285970d42226c3f080b1124608d45808533070a206477385f3123d1d260d58239816208e205cc08d017212c444d45978b2e1a3a3a3c37f0225165e0d6891d0b2e1bcc63c47258d1e06bc0d586a111261f840d581af0d42007c46b88d3160214cc833471587520d92356c36d0ef11a861c589128d1f092c3474113835e06ac089468f83ee23922ecc5d90fc207da2ecc5a5117516ee44d89010032009465488768b4b1ce42bb418f85fe09e40c745a18d2a3cda2cbc3a10d1d0b161b68af6821f02642f940e7912622c400c802501ce050c18280e3021a0c7c6bc40e7835a039c08784b710d9043e190886c81cf06b40d880e70d720e9c70c832105e5039e46d88b111261d1c77b80e7003e0eb40d582c50fb61e1477180dd021e0c8439f874a858b314c38b852d06da0edc1dc8beb1032195c2b3410f8a5a1f6c3ef87850ff60d7c1758885011a152c2b384e308f62e5443e40e79126039c46b88b10336316c46340e7804a006408a801f11260eb44a28909126e316c3508724803f0b1400f83ad021e039a162c3ad0656039a00fc89306da0eb400f80e7065a1d1c46d88d7058a2d8200fc01f0aae1cc435b86ac857f0e1415f43bf840218dc4298808803f442400f42f18ab2440209cc3111585007e1d680e702720bf400f810f821e0e140fb401f91b6224c09c88d705fa0eb4073836d072e007c17882c510c5007e4498139003e235a162c53303561e1477d86ff1e4a19dc30b82c501ba062c0468357891220ea00fc2fd075a039c0d681b1035623342a9801f05e61e8c7c888ad0cee330c3d9401f85fa007c012814102dd0bc635187150aa6233215fc1b103560a9616084d9057d04e63c883ad01ce165c0d6801f004a16840d882a50d960c54087834702720bc2152c89318920eb407382a511260db4466874711b60edc3ec8ef9094622d2152c1ad062a22fc17b421f896a0eea0fbc7910b76092c0d68019004a06ac3a4810d01ce0a940fb8dd51bb2379c6c285a5043a087c6aa8e0f08ae11747028dfb0b6e0d3c68041f78b761d240d681ab03ee0d5c1df41498db21b6c0a442a58d4221ac0cd88888197372c6f18de51aee16d433584a1054a20f406543bf8496170c07380250032043400f81ab0dbe1b642ee81371af235cc6e683bf1bdd055e0d58d8b1cbe376c70d8157077f0a9443943578496039c0128019021a16742cb81ad03560b2c18f81490db21b4c3d182f710ea0efc32188bf0bba35dc6f084b91bb6372c6f18de5007217641ab474986561d222ddc5bb10370e1c0c945bb8b76092c07388d28b77454444585bb10da0c142ce858f035a06ac31781f70356182440d88a11bb622646e648a183561b7c6ea8de71133087c27788e69037383c36f8dea8b77454444588e3103616ec1398dde9117092c073886d033a234a34bc697067a31d243fc27918e921d60d681b1074e30d21d9c26d07651f961b68b5916a91c262a787168a8f1bbc100863505b10f0e2a383c28b87170c47f890f060a21d21dfc3bf11be09cc47843bf84de09c4472424b836206ac1df834704960c9c1608f0b10fd092e384824b077e0e8445388ad04de17cc19888d3029214ac2fd86091182120c3108efc8e130efc46b83a1115a229c12588b1073e009400f8931026e21b4137839f116a0c040d683311c9a05246d38e5f05ba1b3c730424b8e12235c3f2888b0a561bb41df83a1073e0e8c1c881ad0356229c45888db116a22b41bc854f04f2080412588510e0218ec38b8863197e2f5c10f8c2e84973be43c08717185e092c60147e58e120efc1d083a30b3a165c2c7900f0c5e229c46d88ad04de1f92446cf190801222e2f988d28e1319dc39c83bf068e150c384487f86460522438c7170c9e159a1dfc57720220efc3a4481b8b3a163c317468f835e06c41bf8f650d1e0d923f0c62d071a3d92392c72510da0ccc3e0cb2711a51c960b8886c8dfb0bfc13c87c08d431a840ce819911351a864518197123d1a260ab816102c6337a2f9c56301cd17a62459012822702c411a40e78f22179c00c802510fe039c4808877022614d42b9892518f218cc2f48507021a226c07188a48bd3248c2ce858f11ca18bc3108e08822721dc49189010b1e006401285a10d42044c40d891481cf) (ReplayFast.packedGroup 6 0xcc6fc804b1c0e16ac2548cff006637e40258e07006a374c0d58053104e20b432482f91c7a1e3c3bc8d6710da354a01cc0391bca20b417c88270c9201346ff80331bf233fc018804b1c0e44646b38d05059238442fb82cf1bad01360198df919fe00c4025917d1c0d00e60198df90096381c2d5901d0bfa37fc0258e070bae00e2025ccff00b6012c6eb80331bf200c4026879d0096375c0198df90062017c03087ec80bf012c6eb8053006637e401880630af216bc0eb805f0129018e01983e11bf101863b287fc80bf09040258dd7212e2cfc6f2404d806610946fc404b806637e467f8425006637e467f803103de37c40f68dd300961d747d090f10099012e02f8d83006637e467f803103de37c46f281ed1ba606b488c84691ace367c19d804b1aa5017e0198df919fe00c40f78df103da374c0ac88830f2a0be41098d6700be37fc86b8e030842067a02fc41103e9016e6f886df1c29013670986d91c2900ce67f804d1c0e017c6cf80331bfe01ac7d2403380660134703805b1ba607c46f8805f1b3e07b46eb80d702ca06ac20c80611ace018c19d8d53005601e414b875b097219248bb406180b6374c0268e0703da375c20c81f11be205946f287991889017e0268e0700b6374c0f88df100be37fc2ef81ed1bad017e019804d1c0e016c6e981f1023205bc6f881650b7a011c2198fa521f2441c83d801d1bae384c24d811f051e148c7ae810c80b70134703805b1bfe43e402f405b809a381c20c8055005e03146eb805b1b3e054403b875d0eb63e847f188490bb638440308d6708de380c03f8de480c3097c6f29097027a025202dc0c51bae06b4019804d1c0e00bc02380d703de01a46f880270fce016c03e875d1c261dbc88384371c060f8c0d6833b1bca43ec6a9405f818a375a02dc5b5005e1f9c14f9086809b0184026840b006611542298d53012a016c6e98121028605440d08d9e80b7016c08e8dd680b7013420580330bae017c0c1875d0eb63e847f183e700b610c422a84531bfe354c04a8849036e367c06f8dd280b7017c019805b1ba60ad486c852280b7380c02d8659012a11740644183809a102c0c1821b1ba5068606b804707ce1154228884d1f91060e026840b0ef2354c019805f056a09fc04a865b1bc9017e026840b1be2017c6e98183081640da0c1c5d7009a102c019875b05f2192441684d120f2367c70980d70d3a3d743e3411d9bca04746ff80550baa0134205803317522eb42e586551c22060c6a9802b0cb601d404a82f903aa20b483c8e130d3a19c4337827506ba1c8c12e8646830701342fd8182823b013421880619c06197c6f2404d809a0bf42fd8033220e1b9a026c033220e384c2d48df1009a374c0d5910b093607ac6f28cff1bae10bc2548655104e20ac4168e110c923e6417c8e3d0ef2359c6a98d05067621b41fb84f4809b37c408e8dd719fe00bc6f28061006619e46cf805102a243b40268248823b018401991071c2616a45d38bab0bae33fc0178053095207644148827105a3e8432482f90e5606e40eb807705320a8c1cc820102a20b82030c42f19fd00ce0198de480733e2c6eb40338072359c01981a11bfe381c0da8061023906d62368e06834333fc0198e0708da06846c1802d00662fec70341a18066381c2d384530129047621882c880e3196c04a40399b0600e40168cfe807300e467f40618bde018201cc0331c0e360c0ad8071007216b46ff407185d2375c7c58dff0073196c237809508a6380a019cd830072359c6f280331bfe33fc01690f91bae00d46e98fa500d6367c40781f11be100ce6f280391ace360c0388e0308aa354c019807f823a375c22a8d5300fe114c04a83450ee61e540f681b71ba5047622a8d530bc6114c04a82210ee101c61f180399b0600e4031806700ca367c67f8dff0f26375a01ccfa51bfe00e46e98cff03da375c6c1815b005a014c5cf82970832367c25c80770eb619240d087cb208100e66c18de5023a380c22a90d71aa637fc67f821d0072056c02a881d00e2384c3ae8fa1036a1b746f8411d9b06379467f847b007210ac0ad80cf00f211743ae80951f4204f2062c0351bc9016e05d8035174e2eac67f842d0ca6016a01ac03519fd018632a8e10806b03146fc8425023a381c0628df90b6e00bc02980611bfe00d46a982cd1ace435c1a7411d818a37e40308dff0cb6047432a8095048231bc70840c580a601846ff80c51c0e109c71f8e3d1c22359c68285ad886211b632f8e02884f00bc3cd8fa1225204f4124cd5308ba0252062c02f00a601846ff8433018a109c6b3824922321d743ad8fa10c9204f40eb80950af211748658d52884f01846ff8d050e4a3842062c42b018a380a166c5b7059a04f42368094823b014c213811d0c9221ca236c457069f0d3c70142cd8f2a0be42129118818b01846ff90d722590186030841919fd018667f85ad0bc60184017846d1c0603146a98035059a16c43928241012a425c708446d805e16b42f1806108da384410d85e50eba1d6c7d08649027a075c04a82412091031601786c10eb6446406246c18bc6192436080c48b5b018470385ad10ee33fc32f803510ea380a43bc4171c0d21d66a9806119fe21cc3248c45018b03146b34873805e462a392c21b1fee1c92436c15b02a2360c19d8d9e90d71acc14482f490a7)) (q (ReplayFast.packedGroup 6 0xd1446e833b03920974296821d0c6218dc7dc88ae83eb072400288bd06da0d1446e833b079a0f3c376834111b20edc39782fd191a31c421986e881db0a8c03d4005800a23641e2825d0b2e0aa416b4005878a165c002400f8676072412e852d02ea15340fa4005919e072437683c505d2050c19d825d0a5a05d42c2800f000a0f4c2be83d10a96137415a87cf10b63c4433b83330e661bac372805705420b8407643c5868a2372174c2e911b2072412e852d02ea1bb42a6833b03e90ba6154834505d209721adc33b0e5e2ec21a7c69b17010d1612e81c90a5a0cec1e983d122da419a19dc33b039209740cc819b0a5a05d41e983d1117a237443783330dde153c8b687cf10c6216c3d988af074240b41e288a91012236219dc1c904ba06640cd88bd10de0b4e3998740859f0a2444f42b78d761ac403d42b5839205d41e983d105690a8e24a8674848318a438641c98482072446a4195871602b40ca4247890e2e52121cccb036d07260e48894843b120415141c9843a2364167824303921694123891709d621e20e4c2430676453c7ab834505a6072439c8333223a0ada1a2cf57229e07240978dc483eb07d419fc4811fad0cee12382cf91ba087412188d9059e0b5c397803b0bde0e3c3978120859f1cbc15bd139079a0f3c7ab845d1d61090e10e824311b20e3c2f98693204e223c27784e5125e2e044a142438936087446c82a9056e091c12142b789ca13bc34982a90a820adc24784ad07ce230a15fc3e7090e1434230421d843a0b3c15f42e985d213ac272893d0b2e24ca174c88f1102165c26e8886857f0afc43784eb11910afe15f886f09ca233c2cb88dc857f0ba415f886e866f188441e42e991ba0bc417484ef10dd0bc643784e5119d0ba6336849b0a561bb42c2858309721adc01986a7108e1fcc27a854d116622f477383d307a2205c40f87d10eae0cfc49f42a385463b9a170c74d107e1a0a167c46b119214ac85182ce843b087446784e5015e0b5c8ae886e85af233c26e88c885a7246c26e8916843b0874235821d05a623220ebc2ff03ad0b4e851854f0a561bb41e983d111661abc4288ef90fa20cfc837415981fa125c8a08159025e05aa167c3cd07a622cc357867f10ae200425280dd0f410b3623e8566843b21bc27784eb1192153c29586ed07a60f4410e8337067e1f4442882cc843b19b445988c306ea14ac83788631df6087437f42cd8dfe19dc5c088c2858f080400f42bf833a22f215bc24712350a8e40b87f7079e0f442a68474853304a40968158848f120412341f7862a07da12ec8d504830a8c12e824109be230a12ec2b704ba0a64493878d122d0ade14c82b711ba15643b342b7853224f439a82f085330adc15182990482230c464889503220afa151c2a3119d0a6615182b7053215242a9876712650a6616382b70666232439e86ef04820aa40ba83d307a2230c46c88530a6619dc14c42c78546090446788c3057f139c43742b784ba22f215acb470a66423a151c55704ba22f429b914485331f445d1429781ce009c1f684ae84bb097429b8489219e237212ec241118611fc123c555079e0f44123424d86da0c144c587128483122c2ba873711b2092c46e86ef049a0f4c1e882410a922f1c431825d112a05d429987cc84bb093412588dd178e218c77d82410a2a122c2ba873711b2141c05788a91f8e188412e8cc084ff065c3f2426b85020c4c3c541d987ce076433b845f0a1a185c2658fc684bb14bc464424d8bd222f2125c48b1e29092633b87010c2e117a123cbc70c661fe2121c879122e409c44e42418a6e121211ec0dd02e108863188abe843b19dc5c0421b87121a5459142138fc2265a0fbc2810d0907d61e883d30f9907ae1d2915683bf0dec14541d98a7a2bf478880dd10b62cec81e41d786de241459641d580ce21820e4c0ef02b106e630081bb1dde07241ad820b0d1601ea0dbc36b203106d62a78a3083630dac7c6404d8fbe1fec3ec8ef9072e153c2958871009906b63b1885883571cc449c41a1906620d477c8efb09f5067e3f98846809710b403c40198032012a0c1c019067505de00c82d682b30064566415780322b420aac01905a5052600c82c6828f006415b413d803209aa090c019048d047e00c8242823b006411e410f8032077a086c01902ed039e00c815481bf00640a3409d8032027206ac01901a9032e00c881280f7006403d40278032009a062c5fb22e502e625e8e7680bf1b74714401f873a3c1200cc0191eba007c0fb88ba804b121c067401f9eba092a00cc0df0bb2017c08e8019018a06c40a4870503ed006602f811d0f22007c00c80250356043406281490e7e07dc3a482110b8602e40ab86d5019503160628de680bf176444d811d0f2216742c781ab1246047c491889b042202e402f85ba803f007c08780e71246226c2ce858f0356047e472862f0c42168c258411d91fa037e3a3824a818b09cc05c40958c42018a03fc4811f8501f61c785f280ef251c2004071896a0ee2031c4810a563bfa00fc10f003d01863498b8080bf0cac15f405b90ae21743dc8757226d01362958442809709342a081471e0100e62a1870c806b10cc88340338096381c0198df9084637940258e070caa3844038804b006600e421e80351bae37e467f80311c0e31bc12f8d6722321d747b78c7c806b) (ReplayFast.packedGroup 6 0xf74216450f97021352242c47f0ccd01ce205807282430ea43978c2b090a04841a48591023e143c03d45918e5e1a1c7de44858b2218fc24241498c4e05222cfc2010d0a2ae45df42d985b2283a290c1a114750a768b08209059d0a161ac82850a410896100826d0f5a1ebc3c28f6b0fba062c112829d09e10ca61b782ff04463f02078c32901e10a861c580b3015a063406380ef0e2903c615080f10d3113ee256816e892b0e5c6b1440585323d5a114c2290cd206cc72042d9872e27c44ef8a0104e218d41b5820105fe0b643ec840485330cd414c816e87ab18d41388e88837f181c0df81fc840b1cbc10243cf865a125218ec1db11e60f5418e83ce892b06e442741c586421ae40f38e8503b623cc0f9849503d602fc0e28026880b06dc1da827114890f3e06080bf0b3e009a1dbc32d1e1d0a8610382a085bf0f3c5c842cf81e2040401342a189f619e2102c3c70d721dec19085130a1218fc31e82cf00f61a442e08706800b0dec376827901c219ec150867d0ed20b7c102800483532b9c1db41a7834e06a43c0432381ba3512186c1bb06463bd4202830d1f2117fe09d8db289b30e940ed831f021a32221b1c37b06c50ece0dd8f2f0bfe136456a426584ca40ba0e9c39505fe09e40e983b28ec709cc4ad475d9d66109469f42658612099228ec51b0a3909962f78f8b04c906ae35b81aa8e9b3d0c20047498fb21eac80d43b386d60e541d947479dba28423a2c27313a11d0e34d85948e7b1ccc2bb41c5838a047a39cc37f0e663ada38cc20d0e311cde09a893e83c3278c34289f4827b02b418881bb1e5e2b54104813d03c2440a39acef9124107de34a81f68e57139450c472589ca28da391c19913411b2634589dc8237046c4cc4681a0d60d7a13fc39304fd0ebe39c8680841f076c1d78265041e1b248064719874a4002084c10901ee1c5605f80c1004d0a261d281790716081c05682891f091c4e18f81db18310a1e05f80c1050d1c3672c8a068d931b2432046758c6e19d2382c65d0e2d1c0e1a98f2e8d833db447546bd8902205235dc95d09de27aa358c96f09de28a2353c66d134d1a5e1bd8375132d1a262758a308cbb18cc4fa42bf8a7a0afa126c197049906e619581b88c0b0c1434b42bb8cba181209fc689027d0abe15d82ae892b0e9424a4699870a4482345c54d03e915660ce85588d070cb453442cf8d660b3a1a2c37d06890f5610383ae82730e9409c42ada05a081c1d0801b06fe0ab21dfc26f077d0bee1bd83d4842f1bb410b41cf8dde073a09ac395072e27d2083c3030d0503d6182836916290346397803a801305e41d386c70ab62cac3798281030a041c07a800901a217c409a82fa8d0b0e541368b6c8d070db45e744f186d613c233cc09d1e5d19d613780948ce32d1434c807a883f3bec853841e8cdf1204092466389060492321c60d0bca190a05bc32f03f5029610380b7040e3d3c0ee811f02f60292156c2ad0469196e2ad8b2a8ca32c3c82a464d9cce1094689415da1e6134a09fc13f19ba057467a462b8a1214542334629961e134a305ce790c0a3b2432a8ecc8c0b194432d8eca8bff06ec56d8f2e8bfb13ac4f645e98da610f22f1c50b0afa3b6426945df82f615e22bdcf730da617ac71784d6884710bc2118d2680bb0dec02e88628a7f14fc2bd45dba06a3f222ecc48f09a601ac82245c3872e0e4c50941498a8605222ddc9470d5d16de5c084d9173116d62ad872f078d16c650b89f917ba266a2d7c52d0a5226f22d6c52d0a52267a26ac4d509a604bc7dd45a394621676275896e8b1f1fd43e9840f0c9909061c686910481140617f86bc814b140405280268b1b1bcc1038714895f12bc50b4585a12e07e22c1cfd91f1612da2bec50b21890bee14082fa8af318ac312807a8a0314040134559872e24fa157c00b055d15262ff860500f514368b882528a0303447da40a1814212b227dc3290376458a08bc369022d12b609784ac89eb0bfc4c144db89d628ba268c4eb142d132e09790b287df123c29e83ee896313a416d44af89d22852256c12b004d0ffe1ff843886cb03441b244a9860221fa252c63308ed12560ed831d1911122e129807a890b043c7344287850e009a1f5c3eb0cc911d631b901a88db0e9489f44698b1a417222fc617161d10b633b84a481670e2c05944279012407c41c44219e861aba20fc78509b50f8e2aa8b14834b2f1c51b4005800a0692008c00500210f4e002882287a300143a143cf800a1d121e6c39513dd0f161be87c8873f14bc33f870287030de4527435d8a661c4a111cefb0dda33047f28501044502561bc809486b70e4c506424984921bfa1a2c3a30e661c62144cf39046a107c144835c8683202478d81b68677416440442f1872e090a174c67f0c150b861cf831707010a961c281bb05020a9216bc39704e23bac3d942b5872e40e20d0c36b20650136138804d0f8905b60d0816d0cc50a8e13883951f8509761bd81df1f1a19447bf421d890218cc7bf41f58c420de40e8c481051507260d98bbe801f01340e84005868a072412e852d02ea0f4c1e888dd043a233c2a580050fb21f44376835b11b1001612e821d119e138c46182d705e2072400288bd06da0cec00788b7179e0bfc459869b14e1003e12e821d119e138c461834511ba1ae40fa800e843b0d1446e855b0d6e))) (q (q (ReplayFast.packedGroup 6 0x123c15985d909a63e1c7ce82d087eb0fd4246853f1439161e274848705b514fe33a89d70abe16041f78a1709d20b6c24bc48721b1123640d86c30cd2281c1cc8695071216845ba80390766408c50f43f587ea287440d899b0a9a120405e848d13ad0fd640d899b0a5a2dd43378a1e87b30c4c4d241b5933e28c40da815e876709c413789d686e32794162c2c5013a0ecc1b883d9068a27d409189e708e2265419680b12156185c78c8f2487b30dc41d983b713a227b420088511df2161c1a289f5065a41b472c89e6876727cc2d2837193d2066c4ca83f502b2161c4f6409d858a02741b889f50a9e0f641d9837d065a11c4091899513ce107c1cd88630e090f6649889f287670ecc19689d10802216c85181710eaa17e44ca43b383a627ca1b8c345013b0ecc16283710a7e27a44fa85f3065a11c44ca805d09ba13a41ec89ef13d61a8c24b809c87670b141b8853f076617ce4f681050e850ece1d9858789ba27ba1d9c32d092e056435b899509d227ac04ecb13013a0eca29fc58706e30dc42d089f286e30b142fe89f3071217cc29f837113d227444fa89ef13ce29cc2518ee9207517f631385fc8cd31a541c4832d05021afc25b82c103da1b9a332c6010dcd17f62fe89e913e62dd431fc21d13e9189e162915313e517f6296852913610b1616289e485f70ddc47b82b2858b0b144ae82fb1036161217dc1d313e614ac385899509d627b429e8ee709d627b440c82fb09ca27ba162c95d0c4e0b14361899513e61a2c4e8848d81621232162c5a10d2a2dd44f489950bfa04d43a282c501ba22ac35d46278cda17f22c3c68b13a116160cc89948b03206c2ee447584de11d222fc2eb1e4a023422f4551890602f22a3c52d0cdd148630b87ba8a2b18ec35e44d989021362287c529043903e679a80f901b2131a27fc52d20d513660cd8fae891b0cac1d94485890e0762231c36b04da2d8a21cc36d033610e2230c39504e21442038c36d0a5a01c221cc52d078d10b6295852d136d0f1e2a683c688470dac2948fc2878f1204151433986d60b5a189c52b096a1f12159c69b16ed00fe810803f018d07ae0ed831f0d720acc0f5811f0c0e07ea16fc55b157e1adc31f85d9003104762ad8abf0d6e04742874263865e02dc0f986071b9d0936299824c83c7078c13142978a7a0a5a14ac3a70d720c84094c1291871089e1f382271f8d0a462999038844f111c2318b8d057d034e10086210dda089c148821701a5089e376873b052a2e2c11342d984461f6a00bc01700260502161c2c308461d72161c41d085210ac69442b99a7e105c69a42938d6e1ba200ac0151fd9082606b8ffc82bf0db416b412d825a057a0f2c1291e25057e094809c811f057c0478f370d221a1c1c680b10c5a3ce4387864704a601ec17186d90db607ec0f2808f022608241c680b10c5a3ce457c427b84e2095212bc06902dd057e04782e30e5e28ea0a6d11d0871052e0a5815f029a33ba0a5cd21029636e2128c4870199090e100826f003e02ec3dd90690f4d08ae190906c81a709bc069408f811e169450d421b89b201ea0e9c543075d06a6300807a811f023c4ef40a38d3e2e02047c0a3011e454409081a88147023c8a881a901462dd45288d95075a16041398a01134627c4507824d09fe074a0d4c3ad0b021482051c21b011e28041829151011e268c4d783ad1b2a16041d38273035228043ec87db10221eac27f89f1072a080465f863704ee09540e686b91869024624380c8811f023c051854304e645444d7896b147632ec0488a0f045628041c4906f10d21d5c1da82fd1f261a5409c8587017e030415c82cf058508ae17f82428123023c4b580a3197628ec319906f10ce20dc139871322e628942fd8484811f028c8a88543011e02420e4c4090dcd024654e8273135e365451d89f1141e1bbc31a82d90402151c1c487a50fb220cc04882fd1f261a5430b822b177e199404681b308f60b0406482770176095a048c3b51fce0e5c53e408f92d6028c2a1915113e2023c5008313050202448368a3281230e241008a3b04e62ca44318f6b0391023e4f88a3b197623444d18d9504e626bc0478a3301221f641da82fd20d902466628a3a811f080431a82730aa62ca4432801f10c6219c434827b1ed61ebc3ab8255076a0164148829505260ce4047809105be191c6a48d070d3a3382051c1210145089624383e70459028e4b580a30a861cbc35b80d104d20d1c7b890971739028e2a18a3f014627c45078a0104f20bfc100839522a236544b589af036e1f643c0872f066a313a051c543147e28041d38a3313e20e548a889a312d609cc4d78627076a0bf439786b90ef6170461583c70c62094451685510a2a14c424680eb0cd202ec80d87ad0f621eac11287ff0fae20cc04680a308f6121c7708479144a106c68b40a38a86118421684650a46028c2c2466985fa08041ca854304e619a43d6883504aa073417982f7069205dc7b880c90c2e11ec33246698f0a1dac04680c9090e137c512462794020e9c51989f104020e548a88d9512d609cc3ec87db0f5618dc12a81cd0e5e1ae43bd8321078e0d0c17b834d197e323425e8cd28b831cbc61585f30d26307c1a483471f7a188c087807b0e4e17943704139819a115c063410d821a04e20e4cf930d2a185c0e482c0885b150c3118edf0e0e) (ReplayFast.packedGroup 6 0xa3c01c8009013a07dc15a81b509c6028c196855f07661cfc0b6869b0dca2b2c3518a15056e19ba0dac28f0072002426e80a322a60ad40fb832d0a9602741d981b5126a2eec26181b30c2e09dc2cf8a1f1196266a0dac1b5142d0ade82f8a28856b07dc14780390012027405185a5068a0edc0b6c4dd146228bc374826f0c4218d41ce837902d907de14780390012028c1db81d389ba276a0c3c6851572118a01cc0a3076e00e20a4c9930322275a01cc0a3214600e203fc4dd13b900e601c89db030e028c19684dd08c2277201cc187014600e44cf84dd065a11844d040398b5a061c090803903a63bdc05181490b860ddc139807e83a7028c19684608073028c196818703a63a4c0e98039095d052619683890de20ad40fb4039968a1a541c481490072188c15b85490dcd11865a286950712052401c862300f60adc3324187938e11844ed89e113263b9c0c38818896f181c474418786f61e1477d8b33030d1186051868b145e423419684dd09d2287451a8a2705f6068451e43f58b860ee217dcb450d6e0bec55f43279cb2278a17dcabb023d0b467888fdb13250b361b18818856b0a045a782cf02fa1c62133c26704c218f40f6810f0dcd0ace21e843f08aa0c9a142c60902de0724567425d840e044a0e3c6f307522bfc1c280b1038e006c2c641c7870a081c058808b038e08ec6568285004d028e14784b701460436103810781623cba05ec96909c62592051c0a30a3602f433681070d161482083c0bd014619b426d40bd8146146c083854d017a028c08641078566041c34882d10d161182083c2b30146108c083825d13360ad44c9425d8a9e0acc0518423020e0b3442d840113ae120412e42cd8eaa1fec5a3869905f50ace0518423134a2784159869105a2189a159c0a3020e2874211821c820f028c1a2851b0146041c77b810d017b02f427289dc817b02f42a8847b09d6139451589a103b2288a086c4e51469041e05184230d22153c083899313c213ac4ed869b0a7a2e04247836313b2206416641078a9e028c08382b301ba12042118567017a20644d287851f45041e21186270d162692051cb7503a6028c4b1895b034225ba051c1d316ea028c33684d1020e278c28789da820f068434440a383a62dd4051872b09ca27740d08a36814715340a483890d2a00e4311828f096e04340e98b75020e0bec05184810ace13bc296899c85f716b47734107903e1d5c17d89d513ae041c4c942fb903e1d5c40c8785041a266c1fa852d05f508362e1903a8117083405f8449013e022a28ec4871f8d0a160608284829316242c581488a3719a44ad44ab8a3a146c255856a878b1ccc1e2467d9f2a2f1229fc50b21c50f661bb852d030d02e605c8e8a838f081c1c281c6864f08347da430d80120dc425b853f061a0d144b78b2910c63bec33e894b064e074c4b683d922663c9229fc30d0cfa1b0a186c53f03a61c0c33c83450332269c2118b2910c63bec186848c8e071c2c29fc55f0b0112de1b880090a7e1c0c1a287070cfa12dc382896d12de252c092847b090607644b24707855212da382c52b0a5a255a381c4e500111ba620089da8d3f121c577453f80120dc429f84e512c619f434f46a78c1207f234fc54b1296108c4b684b706da1f1415187db09c611ec77d824912c919f633684b68a7f00241b88b750a7e152c272894b12de057c4b1453f801219b427284b789ba259a1faca1711d6266a0e7c72312d1002602e800906e21c2c4d083f5033225a40e7841f81621c0c79e41cf839e27721fac70b03a628d40e789dd06fa2684193841f10c624841a28a36839f074c33a8a3480bb00241b8867d00ba2d141fa81ce87df13a451741cfa146074c2fe85970c6e191c1f78325039e1a9c1ce870910c63bec25b84010a7d12de192869e839f05d431b854d147a2784517839d0e120804137837709021444433801f0c2e1ebc41b84e904aa199c16d81cd0bf6121c25b8e97039e2842370c75108011b06274899e8cdf28f43318a2680bb05641f781d30b2e01745a283f480bb16b433786370d4e0e7438488631df617f402e8f250c42276a2fec5fd13251a9e33a89e28cdf19bc51e469f82e2121c01280cd0d3b060c0b7467d801219f41b8469981ba0aca33ec1d30cfa165c38586990cf23ffc49088631df610041868a788d33165c0e9867d0cde1a464b786b109d60d3c518467d8b46042c211467992da06644d246698d1625b2313c68b1dce1b0451745fd8cea26922f9c19b134114fe4ed84e913b114864ad846189d6276a211c52b0a5a2692004c00906e2286440d843913410fd619683cf2206213c2f5857880130dc41fa80091036066c2af858107de267c2948271090218dc21189a506de3bfc33a8617079e2b4a211c4810a9a206c1c486950b422dd401c8ac90a42269a004c00907de108c0ac853e884709c41ca83890d2a16845ba80390a9a185c2308a3113c61204211448d932610044d243d99296256c404896c80131234004854d07b2120409282a306de28f21ecc52d0b4619b41ec4009891a0b44004853f88720f62004c5a30a7e0e147db80090902168c13883950a9a159c7e1881f06de1d5c3a3896c8a7f12d429f45a38a5614a4517453f8d0a1f144f0448d87121a545ba80390c2e11842d184390d4d0fd61fa837085a3156c35b85c5069e)) (q (ReplayFast.packedGroup 6 0x4a416d87a1066a1a7401241298cea27a427484e3142e04740da40c580e2000c00f8481007204a42e0872f142e03ac06282db090e364c7b08335008e05bc0d2c0d7022903162e080ab89d2285a038c01f00b202ec001855f15a612042a68a1f0c6602ac4f480c500e2074a062c63306ee1004310875910b2396441b8a07018a1982068c8f3013902ae1d982c680e3000c02c80bb017e03040388487066a1e8404e80d702dd01c616d8071140e160c04ac4e3036901c61cd884307e606d42748071142d007e4cd8003803e01640018463064a000c23080950e1e066c258819b0a5a078204ac19b0a5a04d40d24027940a24841b84003833614b401c800313a6087477389e3103e1d5c16781c513a9000e05f8003033614b425a8039004e0b3c0cd852d0d163b9c26183ae804f066c1e140038a9a00e40cd81e70a5a0f6c0cd852d04e640ec833820d07760e5c3c28beb09b22f7451e8a3122e6000c013401f803e02ac01c8997012a081200fc54d003d025628785ac803f016405d801f134e157c5698273041e03442fe81d3132a088404a40d1841e016405d801f134e157c5698273007204a41b585b50f46034415989950c620e4c17f87491fcd083e02c80bb003e269c0da820f0bfa265406084e309ba0b6c112899e841f17040dbc4dd133d007e240855f15a609cc448836b007204a41cb8633178e210c23b886710d2141441b8757003e199c0db8995082e0bfc16d8713056502ae4d381a1132501c607385cc80b301c4055899b13ae01640fbc1f713d2151c1f68a1e83ef07dc2a681f5024228720fbc08b143e45ac296848103ea3b9c319887b143a205c5038ef9059a1c4202cc071042a27a41d985650ac2266c01c89f906e605d44eb88b90156007c10781f6803f080431a839d124221943dd801f10ce09e413e861f0c361ebc41b82550cce01642eb83d30f361fba10ac0711336275c01c89f906e614b40ba80ab04a20b6c27181b5023a160c0fb82b30dde09e41cd8e5910c61e1477d87690802074c2e680dd0316085410c851087db15340fa85c114390b363518027804e1a4c19c420f8cea17040e9417d82fa0d120d8c6b9004d0246773848f059901c604880ab00e2118c0d8852d041e1c3c0f08325887227420f0c1e11dcd083e29684ae8363264c4ca86850fb21f6c77c8efb124212cc24641a5896a2db2038c0ab0122136c1f68071041e14840d281b109c60c9408ec48f02390c962a68551146906c629681b0841f17040d241b19dce12040d841a589b60fb4290852d0b863b9c1928481102e06c417e8ef909c6083c0d243ed8a5a022c1f68ee68a4300e44e98071072e281434585c1140501c6139807089b700e44cb84db072e269c102850f8b82108a26dc99304e600e44cb836907721f643ed8ef91df6123483784b38b82269a048c561033600e4094855f15a602ac26d899501221f643ed8ef91df61ecc259848c812309cc1b58fe705fa0bfc1598f1320da05dc0da809109c60b6a26dc55f15a609cc1b58039025202ac12882db09c606d42478583023a0acc2e181f705fe44c20f0c819103e3bec3ab84010d0a07842e089f28363207c3ab811710323bec13984010362130c26cc20d0e2628a21f6c81f0eae206401c89d31326045c10e89d513c63bec3c2853d0b821ae44f0802706c60fb422f44c38b82071450844b38b8207da055c0ab096600e42d7906b0b6112ce13b84e904a20b6a1c4c1a1135502ae0558388896316b410284b10b5a12be09a854d09b10e261c485ad040a12bc258c3af1dcd12be3e089db034228c2102c9931dce068410289a6871300e44e9899703ce1a2c21c838888c70ecc3a2446188720dc21e1c68b0242280a055c27709ba13a40da82db012202ac04f84ad1b890ebe40c881f0f0a1d5c5ee81171416276c34281c513d908164c98819103e3bec3ab848d022e1a144cc820513290e26501812106e1079e4e981a1140904a61c489f8804f0c840f383a50252009a1c4c19b132d0d1629e852508920a5a007c273001d0cfe20485e88673040c1f684b2864b14b40cd821e859f066c08b42b786662b8c131418786d2061a15ac73f1cf5087e139821e83931e1419f418785fe125201cc81b007207242af85dd051e061a0e4c1c90a4e3c5c294852d076e267a0e4c0390392157c0b68580815702ac04841c9a1460a3c0e4803902da002426e83b704ed0ace503819b1331072601c816d076e07220fbc1f7143d072613b81c9096109de4cf819b142d0726196816f02e2306430481dd03fa0b3c15e80bf03920aca0fbc19b134d074e50e819b134906d62f98a1882db0a3c0b68187a17a0c320b6c3b7051e423400482c502da19d40e9416da14600e41a28325051e42342d283b7058a00244f089a5147a0fbc2a5820104de0ddc3d9863505b6007c4318171090e02ec3c280dd22b5027606680c102ae033a01cc0a302da149c01c8a3f036900e60b685290a5a149c14780390012152c04e80a3030e06d68518422830f0ebc0da81f701fa0f0c3419027011a06cc0c38a1683ef266c19c89a6836b264c81389da82db0a3c01c8009013a07dc15a816d09ba06d414780390012138c15a809d03ee152c05181050d3624d47d381b3076609dc1ca836b1f86167c0c3847b0c2e02347d94277915628520daca2f142e0e5481c416d96ea) (ReplayFast.packedGroup 6 0x2ac07f800301ce02c40128a15040e044c50e8009024a218c2718a19023a160c3868a1e824b022c0588efb1e4a185c79c8335219a051a07fc0e7024a000c103811301fe1534004819b000614b4240856710322f2c1c2812f0c0627f2097c81f0eae00240cd800318b60b3c18e8a0a824b000c103811301fe00240cd852d0902225c29e808b0f0a3bec5e58b0106c6124c22f90cd1f5103fe004819b000614b410e8ee7147a207c0e387571406002400182cf063a2842073c00301ce03fc0588125004a2852092c0ab025605f207fc54d001203fc240836d033614b415140ff800602c4004819b0a5a0dc424085671032207c3c287571dc62f7416780dd13da279c123812f09c627aa073c0090a5a05fc001855f016215340da848113d2287c31b839d024a1c5c07380ff10c6009439f8efb142a3c4433b81f6836b0024296819b087218fa0d8c66313f505f62718a1882930dcc40c88f5103d04be4f7874b13d9032638d84d4812b19cc22783b10b1d01767c584aa80130024385805d051e0254001800906660b4c06489a50846269c34b80b1124242ac5868862819303244ca405d800600241bf833307820d44064899700ba1a3c0db40c9800624640044095926200260018f5d1336002421180951042000a04ac0090006157c79b82e3047e16b2004c09500120324086c369078e2652064c003040e032408984228193000c147825d134a08744d38ee71032207c77d87570116084c59681170cee266419c81b0801302544cb80c90012052402e854b072a09c40868423134a0dbc5af82a30cee120c0db8a71133904362d0800281930434001409580063d744cd8095040a000c7ae80c901620dbc4ca82710c6e018c30b820d041e04ac0da84e30d3e2672095c6f30ab6123c2e2812b025e05f414b420f933e317c4cc822b036d08360018f5d01920dbc04a89950c6e09c4031861701621bec4cb4095840a000c058802505b6000c7ae84e9133e047404a420580063d744cd855f00063d7406486f90e7e269c1cb906f10c63bec1b7852b0dfe19dc00180b1004a0b6c0fbc33510a507d61ca827a83c314bc87f4071863e01c203fc36900fd017625c805c83a70dc453541918286028a0a6c28f06190026147800882930a3c16240a584be0292081c5090bc5032606480ff8336287400182e30e5e039e0cd80030c5a02c42a1838d1e720b8c79b855f047e191c12086d90d0e09dc12984dd09d201ec0da8a150b0e0ff2064c0c903a6000c058838d0c5a3ce44ca863709020b8c79b86f11f7e1cbc36c86db0d0e1b34360864705b606dc2438171088241b40b78b1303c2326406b804707560d92064c0030b42074a001c0c90206000c07f819105522784199852d007205244ee848f0b2e08ac4f189d51cb2218c77d82d10cee0ce45c0905513b2148c073885304c615ec0fe4149819203fc00183330972138c4ec83e7090e053411241038192000c07f83ad0291039e04584fa8193032416980028193000c01c80c9065e05bc0b8874104c61a9c291833f03cd0326001832f019203fc0c880390552098c6e287a1084601a406e80e703ea07f4300808b02063e24200822b10b63bdc3aa855107b226720fac7a104c60cbc0f3808b056d040e33789f28193000c1698003019200e4081832f04c637143d082b700d2079c35381fd05b617ec30084831f1208ac77b81f509c627bc4628a3483eb27d451e826f0dc1079e0f687c28207040c07f8003065e433404581468207000c07f80391e7e1d041978ed504c637143d08069020603cc0a08f890af6162442240ff81fe276c07f80030072274c2d289e10d5e137442889dd1df208ac2cb832713a9078609581310519063e34e817081ff000c38581e10006032407f8a2f0dd2214477c8597045628c472c8a0a81ff000c0f080c9031e13a407f833302e200e4859812b022a011435341e180060b4c0c780c91f96100442d875510a23be40f08a2b1462138c59484a301fe27b43898a0a83c306dc274876b01fe023401241b7836e26820c7c003007227f426e89ff0b2e08ac50285a513ee223450141298c6a090a07fc99d144e288416d8c5a8193169400140c581fe1dd48238043013612b40b5407f8726401203bc11902d501c61d486b91581016e3458a028007000c01c846b22a2016c551807100ee291c52d85bb14ad01de038800322a2016c2a681f5143901c6001915108d6016c39080ef016a02bc4eb8a17143a161c06487150cea27a202dc05b0006064c1a3834922a211ac01c85a300e2274c4f089db0cfe075c4ea8b0900fd01c6001846b22a2168c02d819306ce1c8407780b5015e01c403b83c713e501c638a80c680b7000c0c9834706921c8406e915108d600e402d89d313c2276c33f86af10ae13743dc89dd031e2c244ea405b800611ac8a8819306ce1c8407780dd016a02bc06380bb0e2a118c062840100e204a433f805b05fa000c23580b50e4203bc38a80710b0e13a416d8003016a1c840778715015e45442358545007205bc010844908ca166414241298cea0dc2062ca2f13e6153424083950c6e11d43d887ab0fae20cc27484791dc20b6c1f885fb0fd101c633a89ec80b310845e3401f8c6e1972001c0030a9a016400f852d0072275c240856710321e140fb85b080b3000c03880c5143a157c569800300b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2400785bb12a500ce031804d006614b410e8060809b00cc29680610a9e013410c403380c2003c00f800904ba02ac0a4869300660494277815b170226720adc00f003e09740ad4033806626fa0a4c01f04ba00240078149032213ac1c441918012003c09241498abe00cc4c340ab89ca0522019c94f09d613bc01989bc80c30184296868101550186007800300122a7c4ac84e509de272c03089c282bf00244b0415b834226b20a6c0b11ec505260078009129504960d0894c81eb003c4d240df801e000c4e484eb00122562031d13d003d003e7ae80f522a2049403180df0322274c0078a02824b1c2c03180df03220494385806301be06442758a84824b13942778a8700b62a0a07ac06301be064403ec0031409018e03180df024a000c06f80f5028601f406f80030e4903d606f80f500c60496665855881eb037c001868880c703d4031410d97321b8c5c04063822e0dd408680df0df2153c27780af024a018c0e3868b14a9018e057801f00c60482092c11706ea04342a781d10c2e037c08b84eb003e18840578a5702430e2c79c4117a2a22872086c0e701eb11cc00f40e78006287a06fc0ab01be0e5c8a8854f0012028c00f80e709fa14ac4bf8369090212940d08633017625d458a828909e9039e06f821d0155037e385821881570024052c00312dd018e30b81d0809b07241af403380c226ea00fc003001200cc1b8895d003e26541af87850fb61cdc27589e913da1aec154848513e5007e001803313ea153c004895d06e21c2c4f48369060a2c54001801e806700240a6803300c6029402680df0a5602ac4cb84e513fe16dc0d840df809a0294019854f00120534055899714060aa40af89f88157013403180330a9e039c05580de81cf013405280e70552108a073c033073a000c00f86bc81bf03d44cd404d806600240a6870b01be27e4026870b0012053406f89f9014a00cc2a78a0305ae0dac63389d281bf029403180330a9e02ac38584e509de286402d8a14814b018c0198009029a037c05280e701eb0d7c39a878281bf018c0198009029a037c073c4eb13f9037e385854f09d6285c055c63b01e9018e0048033029a257c1ce800900c6252c296851480c7153c004870b01ce258a019c009000625bc0318a31006628f405589a709ca28dc2db86b08157000c0318a31001225bc2728a3700fb016c35840338006018c518800900fa269c29682a9006501f60018063146200240a68a0512de1c2c1c78a1f003e1cdc13884810fba20dc1f540638012000c2ce405b815e121c1074033829a000c4b78a05143e04d42e340038066000c39e855f00121602001c0090006018c0ce895e806700cc051873d015500ce0198009000601f402d842d00c6280c1b7895f1dce207c3ab8b3103d627da02dc07d00063d7402d407d824200ca031c0030e7a27e2019c00306e200cc004814d00c60c4c501406380060dc40198009029a09c41ca882113a61204230836b0a9a265c7e1807d0a5227f2019c0030e7a00240a689f88007018c0a180030e7a157c2ee8063006601c627f835e806701c401980df0a56000c773881f0eae045c0f5899881bf00cc0908003134900ce038800300662694295810c8067018c001872f1856340406f8807183e0d241a386230b2209a4087807b134200cc39385ef0fd5037e0a1828f0222056c6c240a589d6267a038c73d0006266a031c0030e7a157c03180ab0bb9018e03180030012029437c852b129606dc10a8ee7103205245e58393069201c44b040a58006002403180a502420852052c00900061c144ab84b50249018e39e82188007037c052819d1eba000c004915112da02bc1b48621080209cc42e875700fe258408489690cb618c40314109801213742718967038e0b6a052c0df0442087c0848019032a089405286c8844b153429583cd07b624fa0cac4e50441042610f822109d615143c4868b13b502961d4854507160654103810904c202948864221843e1be47ae81b6843f087c03e8019146a1394110421f81be0884182854522a21e242d1821f13c10886004915112d9037e110822500331adc2ad81790de6123c5b884d3088e11242ec801901be17bc78e8fb6844b1cf4268821884431cf450c873d09ca08660048962842b252c21c895c841f14742248b9907ce0ffc06f420d832a0424144420592be06644cb405b80b6274a001c00312b507de1d187332159071e2438226836f000c28d41b58f0e2dea0d2c1930bb9068e1a48f3282fb005c0d2416d85ee21ac17a81a306920d641588236825f100c03380c6824b002408b8439130607ac4bc406f890e01ba089c0090abe17744cb814d02da03fe05882ac81cf0da416b40278d86002600180ab06fe0ccc1e08353016208ec30b849712620b4c79f8009004e28a44f58a270a9e41d43d940278012000c055837f06660f041a980b10476185c49882d31e7e009c1f78f2510a23be41c8801f09d21c245184027800602ac1bf833307820d4c058823b0c2e0e441a8893105a63cfc18c800901ce12042a6817501fe0dec792885110b23be441b80270fee3be4376801f0e1227d450980630cc209e420b8781048a11e207fc175147a28444f98a030dde153c13c87b30c6a0dcc7a9886310ce1da43a98837048a198420b847881cf0e1434740ab800603fc0588025142a) (ReplayFast.packedGroup 6 0x77e001897283b3000c52241d7800625da0e8c00314f5073e00189cc8393000c27941c7800613da0e2c00309f106fe0018aae8377000c4dc41b780062a020dac003152906c60018a9a834f000c516419d800626320cdc003153106660018aa0832b000c55841938006298a0c8c003146506360018aa48313000c559418780062ad20c0c003141d05f6001898882bf000c553415b800629320a6c00312f905260018a90826b000c544412f80062a4a094c0031301049600189548237000c4c841178006294a089c00314b104360018a608213000c4e040ff800626d207ac003138903ce00189b281d3000c53a40e780062aa2070c00314cd037e195884e814b1b1459240a18dea1bdc03d405780ae2fbc596409183760e14797829d213902061a390a8802f33d42178de88023000c50d8005800602840478a390006028450080a101a2000c052800501420044608800300ee283c13c8bd9145a081c29983a9066a06fc6e287a1002e037407990d102821c5433b826722d101de0018a6d1822000c1a089de800b000c05089a30006028404880111b2a037c001853314da0dbc37689f1141e1f1417f82790d5a075c3ec87db031206cc3de8797010206d406e80e900ee001206fc0030a660244536836f146627c4507827105fe09e403f90fd0fb602c401286170f6e2894097823907e606cc1538d5c8023000c0508a01014a071400840978006277a008c003014a028404889a30006084457383a70d720c84165836f0dda36543878533001e09c406f87c508862d7c3ec87db0c2e186430e867b034e1e145f582eb168e398404680e101d20a6c3c081ff040608ec04b83490eda0bcc420801107a220c435483f91cb9037e00182710a660a541b786f3146618dc058802500362894097847f07e63bfc73b8d5d1ce6185c0c0871d047236340de8f09022a0d142538b0e8123000c4d1800315ce14cc048903913bd02460018ae706de3654569809113e1029600180a1011e029451c40bd800628cc51d8b2913e1029600180a1014a02f450040d18006268a05ec003146628ec50786fd02323712052c0031402000c047873f014602944d180031976314c059c00320de28ea052c003064202944e78bc710c63bec35789c501163c1c0a340a5800628ec5e388631df6202418e8ad28147000c61e86471d1209c44f84095812a0b6a050c07d0ae614d418580a280fb179c05080a5016628f4139880910ba1d5c2448a0500fe284c068827302ea0dac09a807d13e902ce05080a5016602ac51a40b38156154c139836b1406061c2448a111b8a03440bb89f306ae185c09440ab872e0cea052c9a7134a2f1c42f886308fe3bec4ce806f042502862f380a100c2278a050c0a106da14dc244856f0a2601844f089d30a662f1c43187851df60b4479286af0cee185c4ed84c7064620ea051c7a102fa3712050c06113250246231807d81a60d02030c48921b1016e0018a4d14ca166c530405980062892026c0b307160ef40c680a10af900e61c982e88067000c51d40278006280200fc0031471003e00189f08013286c001c00f0006066c0ce8009129600240078003033a206c4af800f00060674004801f00663d74013896912b600e44b3805b05b611f442f4039800600cc02c80268067003c8a88009000606744b640278012003c001819d0149007e004800f000606741d6855f0bba45440578f5d0211000e0018009001e00cc0cc896f0072009c1d0801f02fe013453c880910a23be403081cf0662401c1a4809100c71afc5604061806605fc004800f003e013453c880910a23be40cc8039000625bc27184a305b61c4c0af404d8072049c0134039801e0024019817f033225740138039003e24844318efb1e4a202430b804d14f100e60018009001e3fe4019c00f003e0024019802700c2018c10280ff0071018e0078061024e000c4d386f900c6073c24688511df201f4048ce591fe501f61d0831b0d7e01c676a83491581018e007894b0006269c030811b09c61c4c16d40618a56003c0898375001e252c2c28003134e153c29586f90f66218c77d8701091a185c026c0b1066242aa013c02700670134239800f1eba08644eb881b13f2064c1b380e7003e100442888571df21ee42728a1909d641bc2778163142e0cf4019404d8e163d744f480e7000645ac00f89d70e9a1eca019c10d05b5007e007801f0066002433c40338b4a007c013c027001d007e3858116801f003c00480a2801f003c019801f00c201342a7806300e2280c27589fd00fa077c23d848303b227ea03ec6170c4205344e9407180660134030800f0a5a1204319887b070627da031c0090066257a030c033001e01f4296821d13f10136019807c801f00cc0078996806700cc038804c80670134019852d00c214f42428091001202f2030c04d0066316c0048003131e153c296801f09021a2c10e81df12e202ac4c24033809a00cc2968681001225b2026c033009a13bc27580f506ea14ac007801f01be01842a7806309021a2c10e828b135202ac4dd40618a56003c00180611385037e07a83750a56003c00f80df0a9e1204345821d051626ac4de80ab8c2e0532026c03301ea000c007800912b2153c1ba852b003e0134031895109061544145894d0c2e053410e894e80c70dd42958061890e251c124404d8a56)) (q (ReplayFast.packedGroup 6 0x5c014815b025e00640794029811e005c0d0824d00b600644c940178656005c01480a500da00ee138800e802f00a4052806d0076005c04785972142007c2ee800306de0ee43ed8efb00061774068829d0193202404b40a580da01762cb8008807744d400bc06d011e165c35b80dd002e0bec01d80fd003e034409b8afd0cee2b1a01dc06d0b2e002403680170b2e00ec17d808f003e177400787c504061f6c1a78785034e10ec068403b80da005c2cb86b7030a040c17d855b0012023c0858179168a04dc05784870406007c007827103023b743ed8efb060609240d3852f165a110c19b86770c2e025c373853f0a1a152200bc0170053156c0528abf0c7a19c45a2811f0d6e181c373401780da156c2cb86b70052206c01d8bbd00ba3e2c7ce85690bba016400b820303020c0c004405d8d6e156c01d80291036017440d80290d6e156c01d8bbd0ad20e9c875865b0be204cc104904902ae18a202ec6b700b900ee01d8fb080bb176c26b4023804609ea01dd045091e0572014c03b0202041401486b700ba09ac2bd806d00b2165c30388e120f6076423f864c80bb1b9c88382ac8077016435b803b0dce0af4883805d03f100ee0368029020a03f4135855b0b2e1adc2bd86d900761cb41aa8f910552016447081d902d6091201dc26b005215ec2ad871f01921794322851f0c260abc0f9402980b201b45a2855b0b2e1adc379803b22be09a41a8834706aa06ac14985e500f6041c30881d916e2069407e82e5220e05ac01441a5834a379a0d5cf5b156d01b60d587310d6e1ddc036824b1e4e15f212fc4ed00b1096e25f84bd1b6109666d484c11ce908fe3a7851900f501b62ab828a809301247c58431019901267c5843103da01b412f804901b708fc30582b3051901262fb8bc500da096412d800b009216cc2e585f704ea1c5406d81cb0462177a06dc283055e036a13ac4c9099a09d2036c06d1f1610c40618085019d0ace30586530cb23a0a0a9c183027d008e0b28152803b008c00e80c28563063c06742ad8586110402c415382a633b2154c00b2216112c5b842a7827603ec6d542a5827603ec6d6426190622f14130426787e60162131c0af019d097618a8fee844304a417f814c83a710fc13180588343188413e409d812e11c404b80f1012e070c00480d106da025c047801f0a66027209bc81b0012023c00f85dd01a214cc09b809702e7003c1368201011e007c0018267077e212c8388426826f003c138808f003e0dbc04ec0b1004a0164133847f1dfe185c1e74059813a158c02c4119846a11a4365409d942a0274514910900b103de18882a4813b03dc04e836d05b618cc5e3855507c6218c16b89d913d602c412e8207144e3cbc5f589fa81ef0b6c0d0409d80b2267428391511e5a0b6c02c8eed03422f1c52f88631df60272075c0f7024a0534075819c81ef08840e980fe813b09cc13889a914861224390881b013a292407b86af14b9028619a81ef02321104154813707d2028209bc2e703de046421f8137054e1324266844108b6009209bd0350b6504660f781191f16098a08ccf8b055a0b9c03482a7039a046409b86a3099e016450482fd02e61efc3c282db12ca15bc29c8535144e131451042ad85ce01a41538137099e01644ce853b0daa15b2154c2a703de0b9c03483fd0bee17d41318137826e0364269855700b10a9e173833502750a8e007868d0065070e20f81c2820f0d4c083429d8a660db41dc8b5f0fb619dc3c285f90b290a6e5ee8f49073d0a5e29885c6852b0dbc1bc811283c70ea408f81e2830b0e1c0bc8281030a1b1c32d900d0be2184c076c67101da0b02147ce271c4501c60388317079101c618b81db00e21b4c0fd428d9cfe193c740407186360e94038428b9eea15c2144c2891b6a054468d428982a60594675428586060c140db415f826a057c0cc84a90369074e0728148821304d4084819918b6057a0cbc533032e40e2079c62103a603cc07f830504f9074e0cb81d284fb0e5410082d909e1038639f821f0c8e03820e9c53306de1c042bf885d01c61d5c3e281d2835b06b4792427b9b6e054468e426384c610ac21484131a6d09de2b4873e84cf18dc0074263857210bc20c8ebc84ab023c00f42538a1642ea0b5cf9d21e60074009816f02d60cb408a42498426002202bc0570dd5083e138820f01e60f2c0e941d98492044c13881d883af075c13781de84a3057c13881d081c33a2412481d901c20f54089424984de09cc07442479cb206d2122cd19084a106473242438c420de41c98273060643f2120c537091240a2097c12f0702052211dc0970c42007a11ac58916fd07de0a58dec8387009c0e1812303021c2c0688219016224a400f83750dda049c007837f047608e40ff81b30f2e1ed40d4892b0405070e093800f024606041cc870b01a208640588929003e0dd4376837f0c2e3c9442888571df21e5c3dc81ff046a06cc0d4820303ee02ca0d4c27901c631aa096c6e72136181c0d44091825a0242076c1c301d905160a2877f20e508fe15d860b0cae197c769423786921fc2113c00306de43f2112d02f080e1e7a001c00315cd088600187d4843f000c61e408f8006023a041c003010503ee00180fa843b000c65d42198006365210ac00316b5084e0018a6c841f000c528420580061f8a101c00312d5) (ReplayFast.packedGroup 6 0xe4c1e5406b80d606dc13f80fe80d718140d881cf07260a5a02fc125025206740a68501023501567368e770202345a029c563040501464b7804fa212080a025c10501e6343a01ac0a5036a0c0409a403199f203cc67b402d805a04740148d0e805b344c02c8e66801b00340fe8d03009e368c0288151005a38ac83280831c3e00d40998433101638743b2803100e500d6681804f1b4605440168e2b0106387c0068f8b03e500b63698e2c801b340c01680d31c461b5c681802d01a6388c0068d87009e368c715906503de051416e8e16805b013c6d18d0300a6387c0a880551a0600346c3802d00a6387c0278da300a2054471182051c3a10c416a803520ca01cc3b08f990256128432c809b1c5202ac71240359a0600346c3802d009e368c02881510266202c3b28072801b014c70f8d03009e368c0a8800d1c46034c01a84311c3a00c42d5804b20ca04cc4028f6f025d012e0068e231a06013c6d1815100a6387c0698035086238740a5815e806b0b548448d03001a388c069804f1b460544832813310161d946818e2302a2012a006c0531c3e340c0278da302a2093c5db805f023a016416a8e1d0b7a00d4023844b1c5243e483d8e17093620bc0068e2b20ca19ac2f082dd0392067c355405f80a6387c681804f1b46054402ac4331c3a052c02f40539a06013c6d1805102a2041425f8083026638ac4018fe3024217540a7404f9a06013c02a8e1d0c960162027cd0302ba340c02a8e1d00b2014c7118435019e340c02a8e1d00b200c4035804f025620147b78130809f340c0188059093e361c0c18d69009e01ca035cd0300aa387402c80531c4610d403587611f3204cc25c822c80ab014c7118d0300aa340c0298e230866387c06a8169010601e4715875b0ec219247cc80cb1c8a04ca02ac10521e6387a029c167014220b417c805500a502860b380a11a06034c1f385fb049e2edc59a85a90b4e38a47128acf08a609d4226845905aa12641a6809a8143340c06985fb0baa175c70f8e170862028202acd030056355c22a82d51b96058402540538fe60be468180d300a6385c0b4813300e612e441880551c3d05a60ae8d0280a7340c069805302ba01ca0b3cd0301a638740b380310b563f3c7ac812e82cf17ec68180d3087a174c2048e2a814302840fe415d82c2372a06ac0d50209053e36b8e2281ab03546d184bf02b903560a782d501aa059c23782b11ad1035602a81431b0e00b403987611f32035471484a10255035606a83f10d9e074a065c2cb05de032a0a7c14f1c3a10dc0fe80551c46057425f8da301aa050c0b38d87005a01cc17c882d104a057e3688e2882bb03540a78e1d00aa050c0af843702b9057e71683f10da6074a0aece230baa04cc84a812081ab050c06a414f828603541f883dd087a050c3678e29029712742c98f5f025503560418e2a8197410470b40ab8c1a032a03ec309019901860a581f719fa053c6ce404d99ea05446cc40398072285c2b181a68073057402689fd034e00e403082ff060a282c4b385cf080a01f2030c06113b605741788a30807301844ed815d14620bc402689fd00c2276c0ae8a31145e00e44f680ab133e0bfc1828a0b12ce0a6406a40398c4209cc1cb820104fa088c01c88630a061eca0aed109034d01360d3804d0ac6285a026c1a7009a4424518404d809a02ac40d899e815728bc03080ab13b5018603081a682b7188404b4137901a025a065c5ed019501d620580748267102c0e3413188160f7a097c40b07c104ae20581c48243102c1fd4079881601e202cc42500b1047e23f8058823b10ac02c411789ce0162085c4df00b1041e20d8058820b106402c410388260162080c41100b103f6207805881e7103402c40d3885e0162062cf9504c1029e140825c813739241474099811e09da031c3a500c501de19584b680db0dcc0d44005875a001202ec5410419016e0568120809b0264047403986f2034a00bc06d002d00a620e80588033009c026801e802f00640f58597002e00a412a80390012009c109804d84060f2c06840398b2e002400c811d002e00e4079818080730cd412a8029002e009c01c80f5037608f40f0403984aa01dc02681808053095400c80170b2e00a402d803900ba029c06a405d802e0064014859704aa016c01c833509f6026c06a4039811e01747ae80a50072009c10980c5022e0ba40cd40c58952069a01cc0a5029a077c0ce803902510296142822080bb057c0be405b957e18f42ad86b7018a41142ec8f8f05bd00a60f5801984aa023c014801900b601740c0812b009b005c01382ff04f21adc0d381e117b2037402680d080b71adc1d3865b02620c843a5858302da1ad200cc05d0006005c0138203001e0c1413883cb0b36034400c81a68053165c0048097014a003c00b800304da080412a805b05961884194814d050a00a202dc1810006005c047800f014a0954376820104da1adc1d3865b063e016c31080fd0f4a21440b48fe5053e009a07ec631204a1eac1a181f50f02073460e8e9f03f502962cb81d9066a050c00b86b701fa056c11580a505fe045a07ec0fd0456060207ec00f04da0cd40a180170d6e0b2c05280f385fe009a052ce611a1a020c72e8f7303e630642918059084a396a02dc017001e00a40a681a103bd00a60018597052a0ed43ed8efb011e))) (q (q (ReplayFast.packedGroup 6 0x1863a08055801601540ee812900c2050406b87a080c3002c0f7816e80ab002c0f785eb04ae3e22020c08f014a1cfa016c08f0e7e03dc01d80088037015c00b801101a2095404e80138012084c148400b805a006c00586df0026076400e83350141007668b80af019e031c86b8487020a39da009c2550016006c17e801d0c2e004c06880090a6600ec11340138b7207c4009401d83e208e200dc00b003607c411c808f003a007a016c3310015007604b800b0036188400e8e871a8e383c1398335066205840be401d8dbe002a00dc5b903e2006c1d4801d0a32078c05882370dbe1b747de401d811e08d423481e2803716e4047801b1d3e18bc30791490059006e00d833100ad006e7908c808017007400d81f3001616e43008041046608bc11881bd018e1c543128579043605ec1d480568083023c5908b8308d2183c0f1802d88da015a00ec01b03e6002c047801d0c1200b411980e0805b190c047873f019e031c86b845301e6032c07280e90c6a039a00ec01b005a440c00e402d803607cc00581d90272182400b81d5005a033c229801500aa455440d809901d604c2016c45708ba00b2018cad3101a003a00dc1f30016023c1e4801b16422e0c30791490e66023c38580d102722c8430b85fb0c12087c010847b019e11740c7802d03ae054c0304021811e06b400f401b83e6002c30b85fb205a3d041198edb0722033c23d821f0cc2020c4194013811e0f5c10586a0801707cc00981b9002602c406380cf090e008486b90ab0102006c7ae85bf001606f430080411e721c547a8834900621d3c11f8fbd021e2fcc786862b0e5100c6300848700ae190405181af00c6111c06c85dd0aba149422880308083007402b86470172122a00ecf5d014a005c00e4021816242ac7ae808f0e7e1b64052801707ca007600882030bba03c2009c6090026206c00e80cf019a010404f818f00423da43af87150bba3e7401880f922150086061802100ce04c409a8ef4803b004c40d85bf011e04ac00e807b01c2046400b822480f7023c1e4837d0da60f041a883530746087c32386150c0203b403d902f09220354044810b04de18840e8401da216115478780c721ae007409884451dea2dac09ac3a3043e191c0308052826307642ee8ddd020a33ca095c013038204ac8858455018e1c5407cc69b01f104ae009881b1ed204647cf90f304ca145c094c01700ad046604780d50062007c3108ad2802716fc0478523039604c4009877d090e3e7c09f817101aa046c31081de81e3015c04d8073002e2e9202cc04b00b23442060c855130d02e63598c88816703440478a1d0bba066414d8134814712ec1438c0c80ff0514278809680b7009c302803880af0024047873f014602e412a800900b604ac0c08057006602cc434875700fe009c0ac809d1ece034202bc00904e60604047873f00b604ac12a80b3012e218c15080f11df6034401385331e220bfc33b833500ad02e60c0808f0e7e0024051805b001204cc04b8255001204a402d81330296023c39f82730c4235ac74380c1046a04647bd80b88297061c0c9885f1ece11ec13180d0825304a40c84133854203c400241298176023c12a8009026604a413980c7029602c4070414b8012016c057800501e2025a099c03300120bfc02d86a5026609c41398027012e03c40074133811e1cfc7458ed71cf504a61b784950065016e004825506de052c13882730066003c099886310d23bec3ab8097029a016c30b8128829b03442ee8bcb0b920e1404d414b84aa00cc09988690eae05340a58008829b0dbc004414b82560ed41fa85810135052607d85fe8087010c7a34145860a009a099cbc7048d04c60f981fb008a4552026c16102ca013207bc64701ed04be73680591a2d043608e810300523492021c043019d042e086810b032504ae10e800882531c04293878881973a540658e9081cb01541d880e4822f097c08b81be824b00e427081908243049436a8120824b397425f8da68243096c12c410982c60584686403d807a09bc00740f39d8a03cc75c4031806201640828df4811339cc0798e6a810b022404284668203040469780f31a75040608280591d5903fe07f8d27020a3a9207fc05901e634d207bc21f1d1103d67c88ef481d70c1c0b740e59a0237ec0808e0081ab035469c80f31a55035602c81051d51034e18780d10bba379c12880f703b1032e0808d228157034429985c7004d029600481eb014a005c1908011082a02ac04881d8815700440688173013902960f5808f003e034404780a50bba0024001829101ee025a052c00900060062050c5dd1bcd01260e980490559023606680c708f60234114409b814a00d40be40839df202ca03cced5030101ce068808f003e0dec0a180fb00e6017c01c80e516a215fc3c186170c423be400b80970162430c151407383020344047801f028603ec03980331cb2218c3c2835d168e1a6401340738286005c07d406d804e0954035c3750dda09e42ee821901a21cf4019839b0166218c7b387b70ed200f403681ff06fe02c4706405f811e017c035802700720954254818080d703ac0288125025206740a6811b0dde0e6c0ba853306e609e40f0867f0d5e214442b885b0f021ee43aa81ff0556062c0d98217011a42040ef405f8bba0424052805f00d6065407a819b0292) (ReplayFast.packedGroup 5 0x3441528da70a5e08d436d81a7015e0afc817401b802e002e005801184e6025a005c3ad011e1cfc12a80331cf6056c00d4005811e002c008817d003a00140ef827300a21c3c15a40059eba001200ec0051eba023c008811b001605f40ef82730c420144387801b811e1cfc7a58f551d0d0046002872101de02bc7ae8545016a428c235802500020cd406381fd03f61c547f08e3922160212005c70b000b000404780050406002c02080a506c200448b980e080230044006c00101bd002e068822b011e007c0e182d300e2003405e40058016001402880530e1e015a002c0d100020cd40fe81b3000a006c0e18255026e003a00dc005066a00040fe81b30022037c12a81d901a200c400d400580020cd40fd81fd009206cc068801d00ae09541d48009000a04cc03b81c1012e004c404862104e621641db87a9106e2efc046848703fe19f483d8094803b06041698255038600740c98f67030d00761698255038600cc251800d90c63bec064400b8406005c02b8333038600042e884cb001600340fe81e701164052006c333000217446e281fd008a12b2005c0b700030004101801d0e1600340688021001607b4047801f004e038c2bf86170c4208e404b400d80420034000806d0301007600680570002008404d800b03de182400b840701f604ec00e8db48043008440d800d00ae1c3c00581ef0002177400b805101f604ec0268ce48043002c0f681ef07921b6407a401d820a33a2006c00d088a003400581db0002023c01080d3003a04f40ec4021801a0a0400581ed03de1b647788040803b003400581ed000202841c38609014e04ba006c00b03b60b2c010803703b2007400581ed001a07bc6f38ddb19e61b640178f771bc500760ec8001007200742ee4039801607bc000808f0e7e042402740379eba008400581ed03de000406885dd0082095431c80268043023c0108039006e007a01cc2e10016076c0f780010212048c01e4037804215dc36986d905c2034400581ef00023b5409f81a301ba00fc81081110afe054c02386170ca100860008202802b01cc6d040018072002c0ed8039064241b400580550c12101c000860700ca17ec78987a1031e0bb40f48037019e00540618449010e012c0108f791eba0244008404b88a6441c83d86e5025a20bc7fa861480430c840c780cf002a11ec3d081e500c2185c01081d900b2012c732402185c20b4c068821f0041018604285450a7a0464893811480ab00e419080c702ee05ba01cc00b0f42371406b806902ae002c02a83330bd6018436c8dc500d21e847c481ed01ea182406382c9017e05540a3804702020954013867f0071)) (q (ReplayFast.packedGroup 4 0x6001800500021ce4052801710aa0492000c0031db6000c0008207002e0ea406280050286002c09d808f000e177400680f10daa0fdc0c4818d06b602aa003cf5d0005000600b80010076001c001800502860302003c08f04a2002c002820f001100060028143001600d409d80fb000205241538da70db61b546d78db10b52174c00385dd1b2d001e0018005000e215408b4007800602b46a7817f04222cd46738829105a00ac3b782f90126001c03a400d802a0012005c00d0007000c0048013002200740058005028600040478071074200943998ef3002e0f141a580fb0276006c0628dc71b8636fc32a806f1b9203f40838e7d1a65004e005801300e20084012c025012d004e00880d1000600140a1808f143a044c2ee80a10082004a012c01101a2023c00f81811ece00ca010c00502861ccc00b814880231c2c008401d811e08ea00dc00b000600140a180b300e2017a008c0030011002e0018009012e023c38580d1003e20244288ef90e7a0a8a001c01b00060044002809706d609540cb800b01a20604007830304023f9c00e87da80170eb400580a5012e006c0018011000a003c100801d0fb6206c03f401d8c42088c40d80268037002c0f58011000a050c00d8149027603ec04b8213011e007c0c08191032e188418182430242) (q (ReplayFast.packedGroup 3 0x340664009801a0024007807c8023043407f400184a60002007c557000100362448000801715d400040098ade0002003c5370001000e00180058c120012001c0010482000424480cf0162014c0038001091201f40008003091239bc1338968800f1d8c4b14003800600160008489019e03340e980a9055a019c2ab845d2116036a001c609023d00060038001024e000a000c00f011e007c00082150012002c01380070e16000c1bf8005028601ac03c40098016009c003870b01a20004002835d01061e0a003c003000a050c0038f5d0bb9001e0048001005a000410e805704aa002c00180050286023c02d805d0031) (ReplayFast.packedGroup 2 0x1400680cd001e003406780070012074c021800100161b7c36c82b1098e000c0c182890206008a007c00d0016005436f800d0016004c0018011001e033c0a9802280270054006800f0dbe0ac2008c01500260034014811d002243a466c4015801a0ab2009c0bb001f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29390 : (runProg 6 (evenMask 217) (s29390,get4 s29390 0) p29390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h68 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z5242 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),Z6444,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7460 u64 64) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4095,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6586,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2969 u60 60),(R Z7674 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z499,Z4426,Z499,Z499⟩,⟨Z1416,Z6050,Z1416,Z1416⟩,⟨(R u45 Z2301 45),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z682,Z4997,Z682,Z682⟩,⟨(R u93 Z1529 93),Z6282,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),(R Z7199 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R (R Z5270 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1831,(R Z6476 u88 88),Z1831,Z1831⟩,⟨(R u56 Z2749 56),(R Z7504 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z281,Z4162,Z281,Z281⟩,⟨Z1323,Z5733,Z1323,Z1323⟩,⟨(R u44 Z2152 44),(R Z6626 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,(R Z7726 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z534 u15 15),Z4536,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u124 Z1449 124),Z6102,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),(R Z6835 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3254⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R Z5067 u15 15) u79 79),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R u93 Z1581 93),(R Z6328 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5419,Z1148,Z1148⟩,⟨(R (R Z1870 u68 68) u108 108),Z6514,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7542,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4214 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,(R (R Z5970 u68 68) u80 80),Z1355,Z1355⟩,⟨(R u44 Z2199 44),Z6682,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3037,Z7789,Z3037,Z3037⟩⟩,⟨⟨(R Z564 u79 79),Z4676,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1476 29),(R Z6166 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R (R Z6862 u64 64) u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3317⟩,⟨⟨(R u84 Z923 84),Z5143,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6368,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z7376 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z5489,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1972 102),Z6552,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7641 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z465,Z4316,Z465,Z465⟩,⟨Z1383,(R Z6008 u68 68),Z1383,Z1383⟩,⟨(R u44 Z2246 44),(R Z6760 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u44 Z583 44),(R (R Z4925 u15 15) u79 79),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1497 93),Z6218,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2442 44),(R Z7008 u64 64),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3355⟩,⟨⟨(R u84 Z970 84),(R (R Z5220 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1735 u38 38),Z6408,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2590 49),(R (R Z7430 u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3730,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1076 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R Z6450 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7479 u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4102,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6594,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u124 Z2975 124),(R (R Z7684 u64 64) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,Z4450,Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),Z6062,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3207⟩,⟨⟨Z695,Z5007,Z695,Z695⟩,⟨(R u93 Z1533 93),(R Z6296 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z7207,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1118,(R (R Z5276 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u44 Z1835 44),(R Z6484 u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2778,(R Z7509 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4195 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1330,Z5746,Z1330,Z1330⟩,⟨Z2180,Z6658,Z2180,Z2180⟩,⟨(R Z3022 u60 60),Z7736,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z541,Z4564,Z541,Z541⟩,⟨(R u84 Z1453 84),(R Z6122 u88 88),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2330 45),(R Z6842 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5092,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R Z6342 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R Z7334 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z5433,Z1154,Z1154⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6526,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7553,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R Z4227 u15 15) u79 79),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1359,(R Z5980 u68 68),Z1359,Z1359⟩,⟨Z2230,Z6692,Z2230,Z2230⟩,⟨Z3045,Z7803,Z3045,Z3045⟩⟩,⟨⟨(R u44 Z569 44),Z4730,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1485 93),Z6184,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R Z6878 u68 68),Z2382,Z2382⟩,Z3324⟩,⟨⟨Z927,Z5177,Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),Z6380,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7394 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5514,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1976 102),Z6560,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7646 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z476,Z4346,Z476,Z476⟩,⟨Z1395,(R Z6016 u68 68),Z1395,Z1395⟩,⟨(R u44 Z2253 44),(R Z6768 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4931 u15 15) u79 79),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1501 29),Z6240,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2469,(R Z7083 u88 88),Z2469,Z2469⟩,Z3368⟩,⟨⟨Z988,(R (R Z5224 u15 15) u79 79),Z988,Z988⟩,⟨(R u102 Z1750 102),Z6416,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2604 113),(R Z7438 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5256 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1822,(R Z6458 u88 88),Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R Z7484 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z264,(R (R Z4121 u15 15) u79 79),Z264,Z264⟩,⟨Z1309,Z5633,Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z6606,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2983 124),(R Z7696 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z508,Z4474,Z508,Z508⟩,⟨(R u84 Z1441 84),Z6080,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),(R (R Z6820 u68 68) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z720 u80 80),Z5049,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R Z6306 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z7264 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R (R Z5297 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1845,(R (R Z6490 u64 64) u88 88),Z1845,Z1845⟩,⟨Z2787,(R Z7521 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R (R Z4202 u15 15) u79 79),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1342,Z5845,Z1342,Z1342⟩,⟨(R Z2185 u108 108),Z6666,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7740 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z548,Z4588,Z548,Z548⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6134,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2336 45),(R Z6846 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5108,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1623,(R (R Z6347 u64 64) u80 80),Z1623,Z1623⟩,⟨(R u49 Z2529 49),(R Z7341 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1165,Z5443,Z1165,Z1165⟩,⟨(R u102 Z1961 102),(R Z6532 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2844 56),Z7588,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z406,(R (R Z4233 u15 15) u79 79),Z406,Z406⟩,⟨Z1368,(R Z5988 u68 68),Z1368,Z1368⟩,⟨Z2235,(R Z6708 u64 64),Z2235,Z2235⟩,⟨(R u124 Z3082 124),(R Z7816 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4911,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1489 93),Z6194,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6931 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3331⟩,⟨⟨Z954,(R (R Z5208 u15 15) u79 79),Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6388,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7406 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4062,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u56 Z1210 56),Z5527,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1987 39),(R Z6567 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),(R Z7654 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,Z4378,Z488,Z488⟩,⟨Z1407,(R Z6024 u68 68),Z1407,Z1407⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z6778 u64 64) u68 68),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4959,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6254,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7165,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3375⟩,⟨⟨(R u84 Z1030 84),(R (R Z5230 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z7442 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5262 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u44 Z1827 44),(R Z6470 u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2736 56),Z7493,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4130,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1316,Z5688,Z1316,Z1316⟩,⟨Z2133,Z6614,Z2133,Z2133⟩,⟨(R u124 Z2987 124),Z7707,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,Z4528,Z512,Z512⟩,⟨Z1445,Z6092,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R Z6829 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3237⟩,⟨⟨Z790,(R (R Z5061 u15 15) u79 79),Z790,Z790⟩,⟨(R u29 Z1564 29),(R Z6314 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7296 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),(R (R Z5305 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6498,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u39 Z2801 39),Z7531,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4209 u15 15) u79 79),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1349,(R Z5954 u68 68),Z1349,Z1349⟩,⟨Z2189,Z6676,Z2189,Z2189⟩,⟨(R u124 Z3032 124),(R Z7765 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4656,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1469 29),Z6150,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R Z6851 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z907 u20 20),Z5133,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1630 u64 64),(R Z6356 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2549 113),Z7349,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z5459,Z1186,Z1186⟩,⟨(R u102 Z1967 102),Z6540,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2852 56),Z7625,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4247 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R Z5996 u68 68),Z1375,Z1375⟩,⟨(R Z2240 u108 108),(R Z6738 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),Z7846,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z579,Z4920,Z579,Z579⟩,⟨(R u93 Z1493 93),Z6202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z6958 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3341⟩,⟨⟨(R Z960 u20 20),(R (R Z5212 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4079,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),Z5550,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2002 39),Z6578,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2952,(R Z7661 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z495,Z4402,Z495,Z495⟩,⟨Z1411,Z6034,Z1411,Z1411⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6784 u68 68) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4977,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z6272,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z7191 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3413⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5236 u15 15) u79 79),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1785,Z6436,Z1785,Z1785⟩,⟨Z2626,(R Z7451 u80 80),Z2626,Z2626⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1813 u103 103),(R Z6445 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u84 Z2664 84),(R Z7466 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z218,Z4096,Z218,Z218⟩,⟨(R u93 Z1286 93),Z5598,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),Z6588,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2970 u60 60),(R Z7678 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z500,Z4430,Z500,Z500⟩,⟨Z1419,Z6052,Z1419,Z1419⟩,⟨(R u45 Z2305 45),(R (R Z6794 u68 68) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3183⟩,⟨⟨Z685,Z5000,Z685,Z685⟩,⟨(R u93 Z1530 93),Z6286,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),(R Z7200 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5271 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u44 Z1832 44),(R Z6478 u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u102 Z2768 102),(R Z7506 u88 88),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u102 Z282 102),Z4170,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1325,Z5736,Z1325,Z1325⟩,⟨Z2156,(R Z6628 u64 64),Z2156,Z2156⟩,⟨Z2999,(R Z7731 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z535 u15 15),Z4546,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u84 Z1450 84),Z6106,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),(R (R Z6838 u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3257⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5068 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),(R Z6330 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),(R Z7308 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,Z5421,Z1149,Z1149⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6516,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2835 u120 120),Z7543,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4215 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1356,(R Z5974 u68 68),Z1356,Z1356⟩,⟨Z2204,Z6683,Z2204,Z2204⟩,⟨Z3038,(R Z7790 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z565,Z4691,Z565,Z565⟩,⟨(R u29 Z1477 29),(R Z6168 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6874 u68 68),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3318⟩,⟨⟨(R u84 Z924 84),Z5156,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1654 u88 88),Z6370,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R Z7387 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5494,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z1973 102),Z6554,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7642 u64 64) u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨Z1384,(R Z6010 u68 68),Z1384,Z1384⟩,⟨(R u44 Z2247 44),(R (R Z6763 u64 64) u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u44 Z584 44),(R (R Z4926 u15 15) u79 79),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1498 93),Z6222,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2450,Z7029,Z2450,Z2450⟩,Z3357⟩,⟨⟨(R u84 Z971 84),(R (R Z5221 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1736,Z6410,Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R (R Z7431 u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z6452 u88 88),Z1818,Z1818⟩,⟨Z2681,(R Z7480 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z244,Z4114,Z244,Z244⟩,⟨(R u93 Z1299 93),Z5611,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u72 Z2074 72),Z6596,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2976 124),(R (R Z7687 u64 64) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,Z4462,Z504,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),Z6066,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R (R Z6817 u64 64) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3208⟩,⟨⟨Z696,Z5015,Z696,Z696⟩,⟨(R u93 Z1534 93),(R Z6298 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z7227 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R Z5292 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u44 Z1836 44),(R Z6486 u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u102 Z2779 102),(R Z7510 u88 88),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R (R Z4196 u15 15) u79 79),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1332,Z5777,Z1332,Z1332⟩,⟨Z2182,Z6660,Z2182,Z2182⟩,⟨(R Z3023 u60 60),Z7737,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z542,Z4568,Z542,Z542⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6126,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2332 45),(R Z6843 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5095,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u79 79),(R Z6343 u80 80),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2525 49),(R Z7337 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3536⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3861,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1155,Z5436,Z1155,Z1155⟩,⟨(R u102 Z1951 102),Z6528,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2839 u103 103),Z7559,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R Z4228 u15 15) u79 79),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1360,(R (R Z5982 u68 68) u88 88),Z1360,Z1360⟩,⟨Z2232,Z6694,Z2232,Z2232⟩,⟨Z3051,Z7804,Z3051,Z3051⟩⟩,⟨⟨Z570,(R (R Z4904 u15 15) u79 79),Z570,Z570⟩,⟨(R u93 Z1486 93),(R Z6186 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R (R Z6880 u64 64) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3325⟩,⟨⟨Z934,Z5182,Z934,Z934⟩,⟨(R (R Z1658 u80 80) u88 88),Z6382,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z5516,Z1200,Z1200⟩,⟨(R u39 Z1982 39),Z6562,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2895 49),(R Z7648 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,Z4352,Z478,Z478⟩,⟨Z1396,(R Z6018 u68 68),Z1396,Z1396⟩,⟨(R u44 Z2255 44),(R Z6770 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4932 u15 15) u79 79),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2475,(R (R Z7117 u64 64) u88 88),Z2475,Z2475⟩,Z3370⟩,⟨⟨(R u84 Z1017 84),(R (R Z5225 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1751 102),Z6418,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2605 113),(R Z7439 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5257 u15 15) u79 79),Z1096,Z1096⟩,⟨(R u44 Z1823 44),(R Z6460 u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2720 113),(R Z7486 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4122 u15 15) u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1310,Z5645,Z1310,Z1310⟩,⟨(R u109 Z2116 109),Z6608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2984 124),Z7699,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z509,Z4476,Z509,Z509⟩,⟨Z1442,Z6082,Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R (R Z6821 u68 68) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z721 u80 80),(R (R Z5058 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R Z6308 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z7271 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R (R Z5298 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1847,(R (R Z6492 u64 64) u88 88),Z1847,Z1847⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7522,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z290,(R (R Z4203 u15 15) u79 79),Z290,Z290⟩,⟨Z1344,Z5855,Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z6668,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3029 124),Z7742,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z554,Z4651,Z554,Z554⟩,⟨(R u124 Z1458 124),Z6138,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z883,Z5110,Z883,Z883⟩,⟨Z1627,(R (R Z6348 u64 64) u80 80),Z1627,Z1627⟩,⟨(R u49 Z2530 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z5449,Z1167,Z1167⟩,⟨(R u102 Z1962 102),Z6534,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2846 56),(R Z7596 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4234 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z5990 u68 68),Z1369,Z1369⟩,⟨(R Z2236 u108 108),(R Z6711 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3083 124),Z7833,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4914,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1490 93),Z6196,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z6944 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3335⟩,⟨⟨(R Z957 u20 20),(R (R Z5209 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6390,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7409 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3595⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4070,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 Z1216 56),Z5531,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1996 39),(R Z6568 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),(R Z7656 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z489,Z4380,Z489,Z489⟩,⟨Z1408,(R (R Z6026 u64 64) u68 68),Z1408,Z1408⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R (R Z6781 u68 68) u80 80) u88 88),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z618,Z4961,Z618,Z618⟩,⟨(R u29 Z1506 29),Z6256,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),(R Z7173 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3378⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5233 u15 15) u79 79),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u39 Z1770 39),Z6430,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2615 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5263 u15 15) u79 79),Z1106,Z1106⟩,⟨Z1828,(R Z6472 u88 88),Z1828,Z1828⟩,⟨(R u56 Z2738 56),(R Z7501 u88 88),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4146,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1317,Z5700,Z1317,Z1317⟩,⟨Z2136,Z6616,Z2136,Z2136⟩,⟨(R u124 Z2988 124),Z7708,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z522,Z4531,Z522,Z522⟩,⟨(R u124 Z1446 124),Z6094,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R Z6830 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨Z793,(R (R Z5062 u15 15) u79 79),Z793,Z793⟩,⟨(R u29 Z1566 29),(R Z6316 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z7298 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R (R Z5306 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1867 u68 68),Z6500,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u39 Z2807 39),(R Z7538 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z300,(R (R Z4210 u15 15) u79 79),Z300,Z300⟩,⟨Z1350,(R Z5958 u68 68),Z1350,Z1350⟩,⟨(R u44 Z2191 44),Z6678,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3033 124),(R Z7767 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4666,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1470 29),Z6154,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),(R Z6853 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3306⟩,⟨⟨(R u84 Z920 84),Z5138,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1631 u64 64),Z6358,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2550 113),(R Z7352 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1191,Z5462,Z1191,Z1191⟩,⟨(R u102 Z1968 102),Z6546,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2853 56),(R Z7633 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z455,(R (R Z4250 u15 15) u79 79),Z455,Z455⟩,⟨Z1377,(R Z5998 u68 68),Z1377,Z1377⟩,⟨Z2241,(R (R Z6747 u64 64) u68 68),Z2241,Z2241⟩,⟨(R u124 Z3091 124),(R Z7848 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4922 u15 15) u79 79),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1494 93),Z6210,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R Z6970 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨(R u84 Z967 84),(R (R Z5215 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7423 u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4080,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1260 29),Z5579,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,Z6580,Z2030,Z2030⟩,⟨Z2953,(R Z7662 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z496,Z4414,Z496,Z496⟩,⟨Z1412,Z6038,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R (R Z6787 u68 68) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4981,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z6274,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),(R Z7194 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3418⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z5237 u15 15) u79 79),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1789,Z6438,Z1789,Z1789⟩,⟨Z2628,(R (R Z7452 u64 64) u80 80),Z2628,Z2628⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1057 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1814 u103 103),(R Z6446 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2668 124),(R (R Z7467 u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4098,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5601,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2067 102),Z6590,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2972 u60 60),(R Z7680 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z501,Z4432,Z501,Z501⟩,⟨Z1425,(R Z6054 u88 88),Z1425,Z1425⟩,⟨(R u45 Z2310 45),(R Z6798 u68 68),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3195⟩,⟨⟨Z686,Z5005,Z686,Z686⟩,⟨(R u93 Z1531 93),(R Z6290 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,(R (R Z5272 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u44 Z1833 44),(R Z6480 u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u102 Z2770 102),(R Z7507 u88 88),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z283 102),Z4182,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1327,Z5738,Z1327,Z1327⟩,⟨Z2161,Z6654,Z2161,Z2161⟩,⟨Z3018,Z7733,Z3018,Z3018⟩⟩,⟨⟨Z536,Z4550,Z536,Z536⟩,⟨Z1451,Z6114,Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R Z6839 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5071 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z6334 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7312,Z2522,Z2522⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1151,Z5426,Z1151,Z1151⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6518,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7544,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4216 u15 15) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1357,(R Z5976 u68 68),Z1357,Z1357⟩,⟨Z2209,Z6684,Z2209,Z2209⟩,⟨Z3042,(R Z7793 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z567,Z4702,Z567,Z567⟩,⟨(R u29 Z1483 29),Z6178,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6876 u68 68),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3319⟩,⟨⟨(R u84 Z925 84),Z5173,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1655 u80 80),Z6372,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z7390,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z5501,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1974 102),Z6556,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7643 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z472,Z4326,Z472,Z472⟩,⟨Z1385,(R Z6012 u68 68),Z1385,Z1385⟩,⟨(R u44 Z2249 44),(R (R Z6764 u68 68) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u44 Z585 44),(R (R Z4927 u15 15) u79 79),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1499 93),Z6228,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2453 44),(R Z7035 u64 64),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3359⟩,⟨⟨(R u84 Z972 84),(R (R Z5222 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1737 u38 38),Z6412,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z7432 u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),(R Z6454 u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2708 113),(R Z7481 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,⟨Z1304,Z5615,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R Z6599 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z7688,Z2979,Z2979⟩⟩,⟨⟨Z506,Z4466,Z506,Z506⟩,⟨(R (R Z1439 u20 20) u60 60),Z6070,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6818 u68 68) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨(R Z718 u80 80),Z5037,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z6302 u80 80) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z7229 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,(R (R Z5293 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1837,(R Z6488 u88 88),Z1837,Z1837⟩,⟨(R u102 Z2780 102),(R (R Z7511 u64 64) u88 88),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4198 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1335,Z5778,Z1335,Z1335⟩,⟨(R Z2183 u108 108),Z6662,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3024 u60 60),Z7738,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z546,Z4584,Z546,Z546⟩,⟨(R u124 Z1455 124),Z6130,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),(R Z6844 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5096,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z6344 u80 80),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z7338 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1158,Z5438,Z1158,Z1158⟩,⟨(R u102 Z1956 102),(R Z6530 u64 64),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2841 56),(R Z7567 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R Z4230 u15 15) u79 79),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1362,(R (R Z5984 u68 68) u88 88),Z1362,Z1362⟩,⟨Z2233,Z6696,Z2233,Z2233⟩,⟨(R u124 Z3079 124),Z7808,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z571,Z4906,Z571,Z571⟩,⟨(R u93 Z1487 93),(R Z6188 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3326⟩,⟨⟨Z936,Z5185,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6384,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R Z7400 u80 80),Z2574,Z2574⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4054 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5522,Z1203,Z1203⟩,⟨(R u39 Z1983 39),Z6564,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,Z4362,Z483,Z483⟩,⟨Z1403,(R Z6020 u68 68),Z1403,Z1403⟩,⟨(R u44 Z2257 44),(R Z6771 u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4935 u15 15) u79 79),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1503 29),(R Z6246 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u108 108),(R Z7127 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3372⟩,⟨⟨(R u84 Z1019 84),(R (R Z5228 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1756 102),Z6420,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2612 113),(R Z7440 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R (R Z5258 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1825,(R Z6462 u88 88),Z1825,Z1825⟩,⟨Z2731,(R (R Z7488 u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4123 u15 15) u79 79),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1311,Z5658,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6610,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2985 124),(R Z7704 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z510,Z4526,Z510,Z510⟩,⟨(R u124 Z1443 124),Z6086,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R (R Z6823 u68 68) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z722,(R (R Z5059 u15 15) u79 79),Z722,Z722⟩,⟨(R u29 Z1555 29),(R Z6310 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z7285,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R (R Z5301 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,Z6494,Z1850,Z1850⟩,⟨(R u56 Z2796 56),Z7523,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4206 u15 15) u79 79),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1347,Z5856,Z1347,Z1347⟩,⟨Z2187,(R Z6672 u64 64),Z2187,Z2187⟩,⟨(R u124 Z3030 124),(R Z7747 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z558,Z4652,Z558,Z558⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6146,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2356 109),(R Z6848 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩,⟨⟨(R Z904 u20 20),Z5122,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1628 u64 64),Z6350,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),Z7344,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1170,Z5454,Z1170,Z1170⟩,⟨(R u102 Z1963 102),Z6536,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2847 56),(R Z7604 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z429,(R (R Z4235 u15 15) u79 79),Z429,Z429⟩,⟨Z1370,(R Z5992 u68 68),Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z6712 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3085 124),Z7835,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z576,Z4916,Z576,Z576⟩,⟨(R u93 Z1491 93),Z6198,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6945 u64 64) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3337⟩,⟨⟨(R Z958 u20 20),(R (R Z5210 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6396,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4074,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5537,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1998 39),Z6570,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2942,(R Z7658 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z491,Z4382,Z491,Z491⟩,⟨Z1409,(R (R Z6028 u64 64) u68 68),Z1409,Z1409⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6782 u68 68) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4964,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z6258,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7188 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3382⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5234 u15 15) u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u39 Z1771 39),Z6432,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2616 113),(R Z7444 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R (R Z5266 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u44 Z1829 44),(R Z6473 u88 88),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2745 56),(R Z7502 u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4147,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1321,Z5701,Z1321,Z1321⟩,⟨(R u44 Z2150 44),Z6620,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2990,(R Z7711 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z528,Z4532,Z528,Z528⟩,⟨(R u84 Z1447 84),(R Z6098 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2323 109),(R Z6831 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3245⟩,⟨⟨Z796,(R (R Z5063 u15 15) u79 79),Z796,Z796⟩,⟨(R u29 Z1568 29),(R Z6318 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z7303 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R (R Z5312 u15 15) u79 79),Z1146,Z1146⟩,⟨(R (R Z1868 u68 68) u108 108),Z6510,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2828,Z7540,Z2828,Z2828⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4211 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1353,(R Z5962 u68 68),Z1353,Z1353⟩,⟨(R u44 Z2197 44),Z6680,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3034 124),Z7770,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z562,Z4671,Z562,Z562⟩,⟨(R u29 Z1473 29),Z6156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6855 u64 64) u68 68),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u84 Z921 84),Z5141,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1632 u64 64),Z6362,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2551 113),(R Z7361 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1192,Z5466,Z1192,Z1192⟩,⟨(R u102 Z1969 102),Z6548,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2856 56),(R Z7634 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z459,(R (R Z4251 u15 15) u79 79),Z459,Z459⟩,⟨Z1380,(R Z6000 u68 68),Z1380,Z1380⟩,⟨(R u44 Z2243 44),(R (R Z6749 u68 68) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z4923 u15 15) u79 79),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1495 93),Z6212,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6973 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3352⟩,⟨⟨(R u84 Z968 84),(R (R Z5216 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,(R Z6402 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7425 u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617⟩⟩,⟨⟨⟨Z194,Z4082,Z194,Z194⟩,⟨(R u29 Z1261 29),Z5580,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2035 39),Z6582,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2964,(R Z7663 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z497,Z4420,Z497,Z497⟩,⟨Z1413,(R Z6042 u80 80),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z6789 u68 68) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4986,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6276,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R Z7196 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3422⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5240 u15 15) u79 79),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1799,Z6440,Z1799,Z1799⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7455 u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,(R Z6448 u64 64),Z1815,Z1815⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7477 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5602,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 (R u72 Z2069 72) 102),Z6592,(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R u124 Z2973 124),(R (R Z7681 u64 64) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z502,Z4442,Z502,Z502⟩,⟨(R Z1434 u20 20),Z6058,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2312 45),(R Z6802 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3205⟩,⟨⟨Z694,Z5006,Z694,Z694⟩,⟨(R u93 Z1532 93),(R Z6292 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R Z7203 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,(R (R Z5275 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1834,(R Z6482 u88 88),Z1834,Z1834⟩,⟨(R u102 Z2777 102),(R Z7508 u88 88),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4194 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1328,Z5745,Z1328,Z1328⟩,⟨Z2171,Z6656,Z2171,Z2171⟩,⟨(R Z3020 u60 60),Z7735,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z537 u15 15),Z4551,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u124 Z1452 124),Z6118,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,(R Z6840 u68 68),Z2329,Z2329⟩,Z3259⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5072 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),(R Z6341 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z7332 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1153,Z5432,Z1153,Z1153⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6520,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7545 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R Z4226 u15 15) u79 79),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1358,(R Z5978 u68 68),Z1358,Z1358⟩,⟨Z2229,(R Z6688 u64 64),Z2229,Z2229⟩,⟨Z3044,(R Z7795 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z568,Z4708,Z568,Z568⟩,⟨(R u93 Z1484 93),Z6182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R (R Z6877 u64 64) u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3320⟩,⟨⟨Z926,Z5176,Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),Z6378,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z7391 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5502,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1975 102),Z6558,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7644 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z475,Z4330,Z475,Z475⟩,⟨Z1394,(R Z6014 u68 68),Z1394,Z1394⟩,⟨(R u44 Z2251 44),(R (R Z6767 u68 68) u88 88),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z594,(R (R Z4930 u15 15) u79 79),Z594,Z594⟩,⟨Z1500,(R Z6232 u64 64),Z1500,Z1500⟩,⟨(R Z2459 u64 64),(R Z7080 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3366⟩,⟨⟨Z979,(R (R Z5223 u15 15) u79 79),Z979,Z979⟩,⟨(R u102 Z1749 102),Z6414,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2603 113),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1083 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R Z6456 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z255,Z4119,Z255,Z255⟩,⟨Z1307,Z5616,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z6600 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,Z7691,Z2982,Z2982⟩⟩,⟨⟨Z507,Z4470,Z507,Z507⟩,⟨Z1440,Z6078,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z6819 u68 68) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨(R Z719 u80 80),Z5041,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z6304 u80 80) u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),(R Z7247 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z5296 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u44 Z1838 44),(R (R Z6489 u64 64) u88 88),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2782 u120 120),Z7514,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z4199 u15 15) u79 79),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1341,Z5838,Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z6664,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3026 124),Z7739,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z547,Z4587,Z547,Z547⟩,⟨(R u84 Z1456 84),Z6132,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2335 45),(R Z6845 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5097,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1620,(R (R Z6346 u64 64) u80 80),Z1620,Z1620⟩,⟨(R u49 Z2528 49),(R Z7340 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,Z5441,Z1160,Z1160⟩,⟨(R u102 Z1957 102),(R Z6531 u64 64),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2843 56),(R Z7587 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R Z4231 u15 15) u79 79),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1365,(R Z5986 u68 68),Z1365,Z1365⟩,⟨Z2234,(R Z6700 u64 64),Z2234,Z2234⟩,⟨(R u124 Z3080 124),Z7810,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z573,Z4910,Z573,Z573⟩,⟨(R u93 Z1488 93),Z6190,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z6920 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3328⟩,⟨⟨Z953,Z5186,Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6386,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z7403 u80 80),Z2575,Z2575⟩,Z3593⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4055 u15 15) u79 79),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u56 Z1205 56),Z5526,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1984 39),(R Z6566 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R Z7652 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z486,Z4374,Z486,Z486⟩,⟨Z1406,(R Z6022 u68 68),Z1406,Z1406⟩,⟨(R u44 Z2260 44),(R Z6775 u68 68),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4936 u15 15) u79 79),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1504 29),(R Z6248 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7136 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3373⟩,⟨⟨(R u84 Z1024 84),(R (R Z5229 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1762,Z6426,Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R Z7441 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z5261 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u44 Z1826 44),(R Z6464 u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2734,(R Z7489 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4124 u15 15) u79 79),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1315,Z5666,Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z6612,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2986 124),Z7706,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z511,Z4527,Z511,Z511⟩,⟨(R u84 Z1444 84),Z6088,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z789,(R (R Z5060 u15 15) u79 79),Z789,Z789⟩,⟨(R u29 Z1557 29),(R Z6312 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R (R Z7295 u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),(R (R Z5302 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1856,Z6496,Z1856,Z1856⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7530 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4207 u15 15) u79 79),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1348,Z5939,Z1348,Z1348⟩,⟨(R Z2188 u108 108),Z6674,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3031 124),Z7761,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4654,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1468 29),Z6148,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6850 u68 68),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z906 u20 20),Z5125,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1629 u64 64),(R Z6354 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2532 49),Z7345,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1172,Z5457,Z1172,Z1172⟩,⟨(R u102 Z1966 102),Z6538,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u56 Z2850 56),(R Z7611 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4246 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,(R Z5994 u68 68),Z1374,Z1374⟩,⟨(R Z2239 u108 108),(R (R Z6730 u64 64) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),Z7844,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u44 Z578 44),Z4919,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1492 93),Z6200,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z6947 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩,⟨⟨(R Z959 u20 20),(R (R Z5211 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6397 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7421 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4078,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1254,Z5545,Z1254,Z1254⟩,⟨(R u39 Z2001 39),Z6572,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2946,(R (R Z7659 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4384,Z492,Z492⟩,⟨Z1410,Z6030,Z1410,Z1410⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z6783 u68 68) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4974,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),Z6270,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7190 u80 80) u88 88),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3405⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z5235 u15 15) u79 79),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u39 Z1772 39),Z6434,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2617 113),(R Z7447 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R Z5267 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1830,(R Z6474 u88 88),Z1830,Z1830⟩,⟨(R u56 Z2747 56),(R Z7503 u88 88),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4152,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1322,Z5732,Z1322,Z1322⟩,⟨(R u44 Z2151 44),Z6624,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2991,Z7725,Z2991,Z2991⟩⟩,⟨⟨(R Z533 u15 15),Z4534,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6100 u64 64),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2324 109),(R Z6833 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R Z5066 u15 15) u79 79),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u93 Z1580 93),(R Z6326 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R Z7305 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z5418,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6512,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2831,Z7541,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4212 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1354,(R Z5966 u68 68),Z1354,Z1354⟩,⟨(R u44 Z2198 44),Z6681,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3035 124),(R Z7775 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4672,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1475 29),Z6162,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),(R Z6857 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u84 Z922 84),Z5142,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1645,Z6366,Z1645,Z1645⟩,⟨(R u113 Z2552 113),(R Z7369 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z5471,Z1193,Z1193⟩,⟨(R u102 Z1971 102),Z6550,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2859 56),(R Z7640 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z460,Z4314,Z460,Z460⟩,⟨Z1381,(R Z6006 u68 68),Z1381,Z1381⟩,⟨(R u44 Z2244 44),(R Z6753 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u124 Z3096 124)⟩,⟨⟨Z582,(R (R Z4924 u15 15) u79 79),Z582,Z582⟩,⟨(R u93 Z1496 93),Z6214,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z6991 u64 64),Z2435,Z2435⟩,Z3353⟩,⟨⟨(R u84 Z969 84),(R (R Z5217 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1734 u38 38),(R Z6404 u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2589 49),(R (R Z7429 u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4094,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1266 29),Z5588,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6584,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2965,(R Z7673 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z498,Z4422,Z498,Z498⟩,⟨Z1414,Z6046,Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R (R Z6791 u68 68) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z671,Z4989,Z671,Z671⟩,⟨(R u93 Z1528 93),Z6278,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z7198 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3427⟩,⟨⟨Z1042,(R (R Z5241 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1800,Z6442,Z1800,Z1800⟩,⟨(R u124 Z2662 124),(R Z7459 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29390 ok29390)
