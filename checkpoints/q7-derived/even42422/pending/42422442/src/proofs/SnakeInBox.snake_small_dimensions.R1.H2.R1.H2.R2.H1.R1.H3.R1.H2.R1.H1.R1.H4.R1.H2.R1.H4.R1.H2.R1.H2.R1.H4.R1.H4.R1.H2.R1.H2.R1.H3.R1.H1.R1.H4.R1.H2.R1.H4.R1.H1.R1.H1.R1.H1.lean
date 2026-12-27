import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s31734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694358199435294) (lf 127557845188676) (lf 57349)) (node (lf 57727112224777) (lf 100066027552796) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513262256791060552) (lf 9298023799943902789678) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980549813) (lf 16375832692) (lf 16980549813) (lf 16980549813))) (node (node (lf 110512261111941) (lf 1135001675037114412) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852171301) (lf 9297942726354516951070) (lf 7852171301) (lf 7852171301)) (node (lf 778267) (lf 7896071254737473241142) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 972859992011096072) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5704491029) (lf 918839888039215168) (lf 5704491029) (lf 5704491029)) (node (lf 2056363) (lf 9371729708147047514152) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 116561923440716) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 7674521155976508391444) (lf 3391789) (lf 3391789))) (node (node (lf 12953313437) (lf 1008923977362178134) (lf 12953313437) (lf 12953313437)) (node (lf 12027736550504451858498) (lf 7822230229749414133804) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449976939) (lf 698140415546802196) (lf 7449976939) (lf 7449976939)) (node (lf 3178869) (lf 17181212708) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1597579) (lf 918821190502998046) (lf 1044953874765250640) (lf 1597579)) (node (lf 15772000427) (lf 8265042150715703230492) (lf 15772000427) (lf 15772000427)) (node (lf 64327135158341) (lf 139649654702126) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 138004682096708) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293049483) (lf 1135002774548742190) (lf 95118293049483) (lf 95118293049483)) (node (lf 7986405415) (lf 9297978755151535980574) (lf 7986405415) (lf 7986405415)) (node (lf 9224371956932425629850) (lf 138550679928886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248821441) (lf 118756383162376) (lf 17248821441) (lf 17248821441))) (node (node (lf 954862087519248516) (lf 1144019866924638272) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559197) (lf 7896026211044618059816) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 139652204838996) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 118757188468756) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 7526983236581629083676) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 7896071249239915102252) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900154029) (lf 738675561106538518) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473789) (lf 129753513033766) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000375941) (lf 774711505823563816) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 9372080982320913285148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65427317907527) (lf 9297978767246163886132) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577798361) (lf 140754334302278) (lf 16577798361) (lf 16577798361))) (node (node (lf 1215988393071165446) (lf 954862087988478004) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 450613) (lf 9371864810638310735902) (lf 450613) (lf 450613)) (node (lf 8523604055) (lf 7896125303430559924288) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 1098997065461956616) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 954875284275494988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 9371846801737359360040) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 91269531746326) (lf 3391829) (lf 3391829))) (node (node (lf 8412490009117514285188) (lf 9297915703657241051164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044953874766045382) (lf 138550008840236) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1144045712696983726) (lf 1130538756467507222) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 878296495806578716) (lf 14497136710) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 7084324430306089467934) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076770979996205891734) (lf 9371864822732938641460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 1130538761970434152) (lf 2056427) (lf 2056427))) (node (node (lf 1712269) (lf 900827140072210486) (lf 1712269) (lf 1712269)) (node (lf 1007679) (lf 7084324435803647606824) (lf 1007679) (lf 1007679)) (node (lf 15101321433) (lf 9371954901322555981888) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 17181016076) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 9298167911833444024360) (lf 17248559295) (lf 17248559295)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 1044953870872936470) (lf 3440993) (lf 3440993))) (node (node (lf 127005875364007) (lf 7527055294175667142684) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 7896017207143898185774) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 1130538757541249062) (lf 16577880275) (lf 16577880275)) (node (lf 918820090991370268) (lf 130857722298476) (lf 918820090991370268) (lf 918820090991370268))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297595452440606) (lf 17181638724) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 9371765730346996776988) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206729) (lf 8265042160611307880494) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461525) (lf 2097307) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5033287691) (lf 1144021519279570988) (lf 5033287691) (lf 5033287691)) (node (lf 103915996881045) (lf 7527082316872943042590) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 109963377180726) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 8707601867903835865096) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 7527082322370501181480) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 139651667968076) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 90169885884436) (lf 3195187) (lf 3195187))) (node (node (lf 1581213) (lf 1135030262339436640) (lf 1581213) (lf 1581213)) (node (lf 127008023060679) (lf 9371756731943835041836) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1130493676355878932) (lf 16040943819) (lf 16040943819)) (node (lf 3162487) (lf 140748494766116) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1089541) (lf 13087522846) (lf 9076843033735778336848) (lf 1089541)) (node (lf 1417261) (lf 7896125283639350624284) (lf 1417261) (lf 1417261)) (node (lf 1531270608053633044) (lf 8265105211006091182126) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 17181139012) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758472325) (lf 1144021519413788718) (lf 13758472325) (lf 13758472325)) (node (lf 100617327796375) (lf 7822284265248361283614) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 9298113876334496874550) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 7674737322161552801800) (lf 3219847) (lf 3219847))) (node (node (lf 5838725143) (lf 13422362691) (lf 5838725143) (lf 5838725143)) (node (lf 16980091061) (lf 7527136365566029725736) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 138553498501216) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 8560181044298291658772) (lf 3293509) (lf 3293509))) (node (node (lf 88255274414891845003001860) (lf 8264852999531353325596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 109962706092076) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 16845553686) (lf 139104127393965) (lf 139104127393965)) (node (lf 3383707) (lf 891803990382641190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 900812295390167080) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 6715371534432717832222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248672278) (lf 7822284277342989189172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248887001) (lf 1130531063778312272) (lf 17248887001) (lf 17248887001))) (node (node (lf 11745222795) (lf 1008905279020367907) (lf 11745222795) (lf 11745222795)) (node (lf 4362510377) (lf 138549069316126) (lf 4362510377) (lf 4362510377)) (node (lf 17114603743) (lf 116561118134336) (lf 17114603743) (lf 17114603743)) (node (lf 3211535) (lf 1153049057083326472) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551422750854) (lf 1008918479804039244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 9298077839840896450600) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 74771354312712) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 130851950936086) (lf 3359063) (lf 3359063))) (node (node (lf 30239724216359) (lf 6715389547731715719196) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 9371900847131911159852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983726) (lf 16845668388) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 810733699330375708) (lf 14497218640) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 7895981169550786134046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441764553) (lf 138550545711156) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756220) (lf 1130538762373087342) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 7895981175048344272936) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 9298077857433082495048) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 140751985016844) (lf 3178789) (lf 3178789))) (node (node (lf 1279055281468424204) (lf 16913031292) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 666609718919331852) (lf 15503777959) (lf 15503777959)) (node (lf 3539297) (lf 91270471270436) (lf 3539297) (lf 3539297))) (node (node (lf 8486285992611741450374) (lf 9297942725255005323292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 7084369475098456277038) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68727329415253) (lf 13288824902) (lf 68727329415253) (lf 68727329415253)) (node (lf 954852741669879836) (lf 134156391448686) (lf 954852741669879836) (lf 954852741669879836))))) (node (node (node (node (lf 1335429) (lf 819744752982736926) (lf 8560226107782356140102) (lf 1335429)) (node (lf 1044928033423917192) (lf 7822284264148849655836) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 7896125293534955274286) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 138001997414468) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1155085) (lf 900815593925050414) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 9297969747952281223198) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827019) (lf 112162400469046) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 9127362568) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525670533) (lf 963875884313002048) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 9371900864724097204300) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 9932668948) (lf 3506491) (lf 3506491))) (node (node (lf 123158188507292) (lf 1144052852273938499) (lf 123158188507292) (lf 123158188507292)) (node (lf 963880284776317062) (lf 7822239236948668891180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478797) (lf 81368424079380) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342711) (lf 1044953871812460580) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1409392645) (lf 1008895937332641822) (lf 140753462034542) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 123155772080156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134704738771093) (lf 9371954891426951331886) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310323383) (lf 1130517868967493702) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 95118293049477) (lf 900818892459933748) (lf 95118293049477) (lf 95118293049477)) (node (lf 855784546461073558) (lf 9371810767442782191646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 9298167919530025418806) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 972891877848776712) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1008916274136809507) (lf 100615985488019) (lf 100615985488019)) (node (lf 9298023808193998979228) (lf 9298023796645367906344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778560549) (lf 9371954912317672259668) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 140751985082388) (lf 3227975) (lf 3227975))) (node (node (lf 125905692598437) (lf 6420223628153316507676) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 112161729380396) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930401964) (lf 936833944711200790) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539327) (lf 140751985229862) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 92369580261406) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 9371810779537410097204) (lf 135804250415303) (lf 135804250415303)) (node (lf 135256306680024) (lf 138004548747372) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 96217938911371) (lf 1135006070465912884) (lf 96217938911371) (lf 96217938911371)) (node (lf 1405158271735988264) (lf 9371900839435329765406) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 17114587295) (lf 139650862661696) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 6051207673089068548108) (lf 3375389) (lf 3375389))) (node (node (lf 172041) (lf 1144026466477916236) (lf 172041) (lf 172041)) (node (lf 12819292319) (lf 123156577386536) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 1130517864806744072) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 118757322686486) (lf 3359067) (lf 3359067))) (node (node (lf 88859811120685952352403462) (lf 7822194192156302082076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 9298167914032467279916) (lf 15772262603) (lf 15772262603)) (node (lf 7315726417) (lf 137999849914406) (lf 7315726417) (lf 7315726417)) (node (lf 878301993364799516) (lf 134154378182736) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 7305658333200028598407) (lf 11543273516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 6641611579735509680158) (lf 12282388627) (lf 12282388627)) (node (lf 14564384969) (lf 9298122882434240004148) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 666607516205088776) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 6641611585233067819048) (lf 1564851) (lf 1564851)) (node (lf 17248821465) (lf 138551887888456) (lf 17248821465) (lf 17248821465)) (node (lf 3326245) (lf 1153011674090078222) (lf 3326245) (lf 3326245))) (node (node (lf 10551960965571011592206) (lf 1008922875703066708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 85221546950668) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178857) (lf 11006410788) (lf 3178857) (lf 3178857))) (node (node (lf 2751782949) (lf 7527082315773431414812) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697804) (lf 7896026214343152943150) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13724904574675183108148) (lf 1769627) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 1008895937198424092) (lf 1044943972181000260) (lf 1008895937198424092) (lf 1008895937198424092))))) (node (node (node (node (lf 1335431) (lf 878307491057238046) (lf 1098997069622706246) (lf 1335431)) (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 116559910174766) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390070) (lf 14496784452) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 42334217805837) (lf 11678277678) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319459988) (lf 100066161770526) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 9298077847537477845046) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 127552476479496) (lf 17249067233) (lf 17249067233))) (node (node (lf 954848892909928580) (lf 1135012670153392192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 9371954907919625748556) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 134150351650836) (lf 3408193) (lf 3408193))) (node (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 68726792429645) (lf 1098963531162615828) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375485) (lf 11140628518) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 1135014319085289502) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 8265105201110486532124) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098997070630109332) (lf 7527091336166825705524) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577896681) (lf 1130531063107223622) (lf 16577896681) (lf 16577896681))) (node (node (lf 7527046286980775231620) (lf 918841538447507508) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974220062870) (lf 7822338308443889827870) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 8265042170506912530496) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1153035862943596552) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532423) (lf 13690830915) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 7822320299542938452008) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 9372081014206750490710) (lf 16443613413) (lf 16443613413)) (node (lf 3391821) (lf 6125057705276382412822) (lf 3391821) (lf 3391821))) (node (node (lf 125906229502117) (lf 7527028272577902870556) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668971721) (lf 9371864818334892130348) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735087) (lf 1044920335768289302) (lf 8523735087) (lf 8523735087)) (node (lf 878288799225069596) (lf 1769540) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 2617434119) (lf 1134999476013858856) (lf 2617434119) (lf 2617434119)) (node (lf 855780147877691534) (lf 9371702681051725103134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 7822338320538517733428) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 17181638811) (lf 1040507) (lf 1040507))) (node (node (lf 1171597) (lf 1144021519816441908) (lf 1171597) (lf 1171597)) (node (lf 1007677) (lf 9298167906335885885470) (lf 1007677) (lf 1007677)) (node (lf 193520556818512) (lf 9371900858127027437632) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490077) (lf 972867688861040652) (lf 3490077) (lf 3490077))) (node (node (lf 1286299) (lf 14228676692) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 9298113868637915480104) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 138003205914632) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 1153030366324899862) (lf 3539291) (lf 3539291))) (node (node (lf 100616656707719) (lf 9371720694350722990108) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 7084360467899201519662) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395)) (node (lf 900809546141335580) (lf 15839461484) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 11342520455) (lf 963864884029186092) (lf 11342520455) (lf 11342520455)) (node (lf 3557187621) (lf 95668115193886) (lf 3557187621) (lf 3557187621)) (node (lf 15101272265) (lf 9372080995515052818484) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 8559955857719852957704) (lf 2089087) (lf 2089087))) (node (node (lf 1946329107) (lf 1144014371850010678) (lf 1946329107) (lf 1946329107)) (node (lf 1466539) (lf 95668786282536) (lf 1466539) (lf 1466539)) (node (lf 827459) (lf 9298113886230101524552) (lf 827459) (lf 827459)) (node (lf 3260711) (lf 972886380693209102) (lf 3260711) (lf 3260711))) (node (node (lf 10671546511) (lf 1144030864524427348) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 6715425585324827770924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 10403037198) (lf 15638241481) (lf 15638241481)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391))) (node (node (lf 7046766631) (lf 9371756723147742019612) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395977) (lf 7527136368864564609070) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 15838961772) (lf 139104664576213) (lf 139104664576213)) (node (lf 1135014318951071772) (lf 1044949469739221060) (lf 1135014318951071772) (lf 1135014318951071772)))))) (node (node (node (node (node (lf 548869) (lf 774708756708950046) (lf 129756868476996) (lf 548869)) (node (lf 7046766601) (lf 7896026204447548293148) (lf 7046766601) (lf 7046766601)) (node (lf 123709085556937) (lf 9371810776238875213870) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 16846323828) (lf 16443547861) (lf 16443547861))) (node (node (lf 13490266249) (lf 1135014320024813612) (lf 13490266249) (lf 13490266249)) (node (lf 7852171285) (lf 9371729702649489375262) (lf 7852171285) (lf 7852171285)) (node (lf 12765696389844098957338) (lf 8265006136212335362102) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 115457101795695841518534718) (lf 8559964864919107715080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5704687637) (lf 918841539252813888) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 6715425583125804515368) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 117661435084876) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 972859992816402452) (lf 3457325) (lf 3457325))) (node (node (lf 15100797085) (lf 1135024766928781398) (lf 15100797085) (lf 15100797085)) (node (lf 12027736542807803314182) (lf 7896017206044386557996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 675621316220600340) (lf 16040960235) (lf 16040960235)) (node (lf 3195253) (lf 118758262210596) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1335443) (lf 918841536971112478) (lf 1062968273274765392) (lf 1335443)) (node (lf 11745452171) (lf 9371846795140289593372) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 8265096203806836424750) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783975) (lf 138005084799044) (lf 17114783975) (lf 17114783975))) (node (node (lf 112710479093899) (lf 1135014320159031342) (lf 112710479093899) (lf 112710479093899)) (node (lf 7986405399) (lf 9371765731446508404766) (lf 7986405399) (lf 7986405399)) (node (lf 15101305045) (lf 139650191573046) (lf 15101305045) (lf 15101305045)) (node (lf 1157564759124213952) (lf 1044909887320522760) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 8264961092519480180776) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 123159664394326) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 1044916484390289428) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 86871887822876) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 8265006130714777223212) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 747682760361295894) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506557) (lf 134151559610406) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074117765) (lf 783718705078321192) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 6346436652957855711262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 9371765743541136310324) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 118761215713360) (lf 17248985321) (lf 17248985321))) (node (node (lf 1215997189164187654) (lf 954870335466537012) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362526761) (lf 116558836432926) (lf 4362526761) (lf 4362526761)) (node (lf 6376054815) (lf 8265060184905422045248) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 1108004264716713992) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851410) (lf 963882476215304259) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 112161460944936) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 1130494775062216712) (lf 7449944167) (lf 7449944167)) (node (lf 3424597) (lf 972868789043773462) (lf 3424597) (lf 3424597))) (node (node (lf 8412526037914533249156) (lf 9371702679952213475356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 972891882211819656) (lf 139649520484396) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407344877742) (lf 747687708499165220) (lf 131407344877742) (lf 131407344877742)) (node (lf 783715955829489692) (lf 127556637229126) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13355786375) (lf 878300894926897196) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 116560312827956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 140754334580840) (lf 2072701) (lf 2072701))) (node (node (lf 1712265) (lf 918834390481076278) (lf 1712265) (lf 1712265)) (node (lf 417835) (lf 7379472340983537303592) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 9372081002112122585152) (lf 15101321425) (lf 15101321425)) (node (lf 3473695) (lf 7674737324360576057356) (lf 3473695) (lf 3473695))) (node (node (lf 10478020865789331144716) (lf 15033983072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17248559293) (lf 9371954888128416448552) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 1130538755527983112) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 1071975468637208598) (lf 3473761) (lf 3473761))) (node (node (lf 127005338427527) (lf 95667980976156) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162573) (lf 8264952088618760306734) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 140754334040102) (lf 16577880243) (lf 16577880243)) (node (lf 918841536836894748) (lf 134156257230956) (lf 918841536836894748) (lf 918841536836894748))))) (node (node (node (node (lf 1106053) (lf 810737553727979550) (lf 1108013059601662020) (lf 1106053)) (node (lf 128104447385737) (lf 7379562406379015110684) (lf 128104447385737) (lf 128104447385737)) (node (lf 123159329734856) (lf 9298059828740921819182) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 2097403) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9597722763) (lf 810743601377476654) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 98966650126366) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056413) (lf 7896107283534492270646) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 91268592222216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117108525670547) (lf 954868685058244672) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 98967321215016) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 7896161338824648720460) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 972867689397911572) (lf 3277113) (lf 3277113))) (node (node (lf 1843357) (lf 1144037461594194016) (lf 1843357) (lf 1843357)) (node (lf 118210990497927) (lf 7084369473998944649260) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 747682760227078164) (lf 16040943787) (lf 16040943787)) (node (lf 3211639) (lf 972886382169604132) (lf 3211639) (lf 3211639)))) (node (node (node (lf 872488965) (lf 954852741804097566) (lf 1153049061915164752) (lf 872488965)) (node (lf 24741897609229) (lf 9298077833243826683932) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304852) (lf 9298122879135705120814) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577781943) (lf 17180876868) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611119757) (lf 819754099167117364) (lf 11611119757) (lf 11611119757)) (node (lf 135801968418983) (lf 7896071241543333707806) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804045) (lf 8265105215404137693238) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 972886380290555912) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 13423370312) (lf 5838921751) (lf 5838921751)) (node (lf 12684992669) (lf 105564391079976) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 139653010145376) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 8560226080294565445652) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414894044026257412) (lf 9297870667660967264284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 7896107278036934131756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 82467935707158) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408255) (lf 118758396428326) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1006706695) (lf 918826693899681832) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 7084306415907579953182) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 7896071253637961613364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153056760913527000) (lf 140751448268880) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10671480967) (lf 1008905283517022260) (lf 10671480967) (lf 10671480967)) (node (lf 532533) (lf 139648580960286) (lf 532533) (lf 532533)) (node (lf 15101321375) (lf 117660629778496) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 1153052355618258952) (lf 3244303) (lf 3244303))) (node (node (lf 1543675913) (lf 1135019267223158860) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 9371864816135868874792) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 137997836648456) (lf 7986864231) (lf 7986864231)) (node (lf 3408215) (lf 135249997512726) (lf 3408215) (lf 3408215))) (node (node (lf 88859811120685952419553314) (lf 7084324429206577840156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1044953874766045320) (lf 8265105209906579554348) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449976937) (lf 1130537657895387172) (lf 7449976937) (lf 7449976937)) (node (lf 878300893853155356) (lf 127557308317776) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 8264916051025648255006) (lf 12282405043) (lf 12282405043)) (node (lf 14564384981) (lf 139650057355316) (lf 14564384981) (lf 14564384981)) (node (lf 1711436586065690684) (lf 140754334695542) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10134659219) (lf 954863187500105782) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 8264916056523206393896) (lf 1548459) (lf 1548459)) (node (lf 17248821469) (lf 116561655005256) (lf 17248821469) (lf 17248821469)) (node (lf 3195173) (lf 82472901722126) (lf 3195173) (lf 3195173))) (node (node (lf 10537312397) (lf 17046683715) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 698140415009931276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195235) (lf 747687702660694052) (lf 3195235) (lf 3195235))) (node (node (lf 8486322021408760414342) (lf 9371729701549977747484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 7527091332868290822190) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329300565) (lf 16845946950) (lf 68727329300565) (lf 68727329300565)) (node (lf 954870333855924252) (lf 17181818990) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 1597573) (lf 819741998096760862) (lf 8707800060372300988486) (lf 1597573)) (node (lf 1044928033423917192) (lf 7896071240443822080028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309199059) (lf 8265060175009817395246) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 114359611818052) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888517) (lf 900827139535339566) (lf 24740957888517) (lf 24740957888517)) (node (lf 1098981675319574676) (lf 9371756724247253647390) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056415) (lf 7822338321638029361206) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 108860778528776) (lf 17249067261) (lf 17249067261))) (node (node (lf 117110136348821) (lf 963875879145463872) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 9297969753449839362088) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 9298122895628379537484) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 108861583835156) (lf 3522875) (lf 3522875))) (node (node (lf 303139) (lf 1144052856904466556) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 7896026213243641315372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 137998641954836) (lf 8389501005) (lf 8389501005)) (node (lf 3449251) (lf 140751985213476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 1008893184392585246) (lf 140753998905462) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 138548935098396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1098999269854716114) (lf 9372080992216517935150) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 118760544624710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112710479093893) (lf 900827139937992756) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161190) (lf 109961766567966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 9371954895824997842998) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 8560226073697495678984) (lf 3416479) (lf 3416479))) (node (node (lf 118208171532435) (lf 1135017068199903304) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 9371810772940340330536) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 9372081013107238862932) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 9003074038853966594068) (lf 3293511) (lf 3293511))) (node (node (lf 99517145063557) (lf 6641584557038233780252) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906183) (lf 7896125292435443646508) (lf 128107668906183) (lf 128107668906183)) (node (lf 1135037413527748780) (lf 1130517865746268182) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 1597475) (lf 1153049059096592422) (lf 1597475) (lf 1597475)))) (node (node (node (lf 1543626759) (lf 1008898681950502947) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 7895963155152276619294) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 109963242962996) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999036632) (lf 138004682965102) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 96217938911367) (lf 1135014320561684532) (lf 96217938911367) (lf 96217938911367)) (node (lf 516157) (lf 8265105202209998159902) (lf 516157) (lf 516157)) (node (lf 1144037465621446814) (lf 7896161332227578953792) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391773) (lf 82472767504396) (lf 3391773) (lf 3391773))) (node (node (lf 153933104447496) (lf 1144026463994478659) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325175) (lf 138549740404776) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 118756382826504) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 1044917583901917206) (lf 3391835) (lf 3391835))) (node (node (lf 100617059377319) (lf 7895981168451274506268) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 202317522370664) (lf 1130512369261789222) (lf 202317522370664) (lf 202317522370664)) (node (lf 864780749122306076) (lf 135253889826896) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 6715398556030482104350) (lf 16308953267) (lf 16308953267)) (node (lf 123709622493385) (lf 9371909858729212428340) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345000124) (lf 7305577260705321746440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 1135007172595253302) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 6715398561528040243240) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 139651399532616) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 114358739402766) (lf 3162407) (lf 3162407))) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 137998105083916) (lf 15638257865) (lf 15638257865)) (node (lf 3211625) (lf 108862657576996) (lf 3211625) (lf 3211625))) (node (node (lf 22542605918217) (lf 98966515908636) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 8264961095818015064110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549875) (lf 2056408) (lf 16980549875) (lf 16980549875)) (node (lf 1008892084880957468) (lf 1107994367903711300) (lf 1008892084880957468) (lf 1008892084880957468))))) (node (node (node (node (lf 1597575) (lf 900806791725080606) (lf 1108004268877463622) (lf 1597575)) (node (lf 3154485291) (lf 7527172387765978988572) (lf 3154485291) (lf 3154485291)) (node (lf 16309182611) (lf 117659421818926) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 16846094404) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9887797121270128132100) (lf 13087653934) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 7822239229252087496734) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 9371864823832450269238) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 17180983304) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087519248530) (lf 1135012667535679552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107741) (lf 7527091329569755938856) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 9372081008709192351820) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 17181081620) (lf 3473729) (lf 3473729))) (node (node (lf 1351843) (lf 6641539521041959993372) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 7527136367765052981292) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 1130537656821645332) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391869) (lf 114360350015526) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 1144003926154002462) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 9298122869240100470812) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364884) (lf 100067638165556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896665) (lf 1130533262130511942) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 7896125284738862252062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 9298059838636526469184) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 1044953869933412360) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 13691805772) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 7896107275837910876200) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 9372081019704308629600) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 90170020102166) (lf 3457357) (lf 3457357))) (node (node (lf 125906229436549) (lf 92369446043676) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013001) (lf 116559775957036) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485231) (lf 1130531059885998102) (lf 140203773485231) (lf 140203773485231)) (node (lf 756694358065217564) (lf 15570108484) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 4765048839) (lf 1144006675268616232) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 6420241643651337650206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 7896125296833490157620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 17181925592) (lf 2072827) (lf 2072827))) (node (node (lf 1171593) (lf 864791194952532022) (lf 1171593) (lf 1171593)) (node (lf 516147) (lf 9371954882630858309662) (lf 516147) (lf 516147)) (node (lf 23623114846) (lf 9298122889031309770816) (lf 23623114846) (lf 23623114846)) (node (lf 3522845) (lf 9076536751577721241612) (lf 3522845) (lf 3522845))) (node (node (lf 1302683) (lf 14362001475) (lf 1302683) (lf 1302683)) (node (lf 9371810785588483047582) (lf 8265105207707556298792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 972891878788300822) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 6641611578635998052380) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 7527082325669036064814) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 1071947981182058534) (lf 16577896691) (lf 16577896691)) (node (lf 900805692213452828) (lf 16510550134) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 13490004103) (lf 1008900880973791267) (lf 13490004103) (lf 13490004103)) (node (lf 7852171315) (lf 7822203200455068467230) (lf 7852171315) (lf 7852171315)) (node (lf 1008925627905638600) (lf 7379562420672666271798) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14093884496544902529118) (lf 8707529810309797806088) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29139004465171) (lf 1144014369366499382) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466523) (lf 7895990182247599030312) (lf 1466523) (lf 1466523)) (node (lf 843843) (lf 8265105225299742343240) (lf 843843) (lf 843843)) (node (lf 3309863) (lf 972891878251429902) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 1144030862041055299) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 7084360466799689891884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 16845488142) (lf 15638241449) (lf 15638241449)) (node (lf 3408241) (lf 129753378816036) (lf 3408241) (lf 3408241))) (node (node (lf 57727112241161) (lf 7084369465202851627036) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448841) (lf 105564793733166) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 16846258284) (lf 139104664576181) (lf 139104664576181)) (node (lf 1144003926019784732) (lf 1062963868517138500) (lf 1144003926019784732) (lf 1144003926019784732)))))) (node (node (node (node (node (lf 548871) (lf 878296495940796446) (lf 134154915053636) (lf 548871)) (node (lf 92919941079177) (lf 8264961085922410414108) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432137) (lf 7527172397661583638574) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 16510050422) (lf 16443547829) (lf 16443547829))) (node (node (lf 900812293645844612) (lf 1144008874291871788) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 6715425577628246376478) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 9298023804341949300790) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 8707538817509052563464) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29139004465157) (lf 12885426211) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150015983770) (lf 7084360464600666636328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 123158993305676) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8707538824106122330132) (lf 3359023) (lf 3359023))) (node (node (lf 1581215) (lf 1144031961552699459) (lf 1581215) (lf 1581215)) (node (lf 98531217821732469624815622) (lf 8264952087519248678956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 1130485979774369812) (lf 15906726091) (lf 15906726091)) (node (lf 3277173) (lf 1044925280483311652) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1597587) (lf 10940039198) (lf 140751985573968) (lf 1597587)) (node (lf 15772016811) (lf 112160655638556) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 9298113871936450363438) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 138005219033156) (lf 17114783959) (lf 17114783959))) (node (node (lf 112711552835723) (lf 1144009973803499566) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258023) (lf 7527136360068471586846) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305037) (lf 7896161326730020814902) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1107960283043233800) (lf 3162371) (lf 3162371))) (node (node (lf 2080563219) (lf 918844288233209928) (lf 2080563219) (lf 2080563219)) (node (lf 12685058221) (lf 9297978760649094119464) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 138552827412566) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 7674737328758622568468) (lf 3195205) (lf 3195205))) (node (node (lf 29140078370853) (lf 7822131141761518780444) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9298023798844391161900) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 1130494776001740822) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539325) (lf 135251071254566) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 810740302842593320) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 6420223629252828135454) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12618104422856248672326) (lf 7527136372163099492404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985305) (lf 138003206504528) (lf 17248985305) (lf 17248985305))) (node (node (lf 1215997190170861574) (lf 963869287243235380) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 532535) (lf 117658348077086) (lf 532535) (lf 532535)) (node (lf 8523603999) (lf 9298077853035035983936) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 140751984984072) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 963882483530252364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 7896125290236420390952) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 10402988040) (lf 7986815079) (lf 7986815079)) (node (lf 3473749) (lf 14496743446) (lf 3473749) (lf 3473749))) (node (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747592) (lf 7896161321232462676012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017663150) (lf 1130494776941264932) (lf 139654017663150) (lf 139654017663150)) (node (lf 878297595318222876) (lf 129755660517446) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 10134610055) (lf 819749701120606252) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 117659824472116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 1130534364192292972) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114358739894408) (lf 12214255651) (lf 114358739894408) (lf 114358739894408)) (node (lf 94905178124558540946620442) (lf 7527046293573482151976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821471) (lf 112163608428616) (lf 17248821471) (lf 17248821471)) (node (lf 3490079) (lf 8560226075896518934540) (lf 3490079) (lf 3490079))) (node (node (lf 1279038238836817932) (lf 16912769148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140750441922748) (lf 9372080988917983051816) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 140747891343368) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 140751985098774) (lf 3490145) (lf 3490145))) (node (node (lf 127005875298439) (lf 7895990175650529263644) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 9297969756748374245422) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 1269828) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 10469531676) (lf 135255768875116) (lf 10469531676) (lf 10469531676))))) (node (node (node (node (lf 1138821) (lf 810734798842003486) (lf 140753058463812) (lf 1138821)) (node (lf 92919873962120) (lf 7527136358968959959068) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728595) (lf 112161863598126) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 108856349327387) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 7896017198347805163550) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 8265042165009354391606) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 8707610875103090622472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 7822230227550390878248) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 8265096220299510841420) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 8707601874500905631764) (lf 3359035) (lf 3359035))) (node (node (lf 15101075613) (lf 1144037459110920259) (lf 15101075613) (lf 15101075613)) (node (lf 127008023044231) (lf 7527091331768779194412) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234301610) (lf 1130494775867523092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3252619) (lf 8560181053094384680996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 954849988058832926) (lf 9003074071839315427408) (lf 2483101701)) (node (lf 59926403915789) (lf 9371864809538799108124) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530389) (lf 9371909855430677545006) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 17181925444) (lf 16577650871) (lf 16577650871))) (node (node (lf 13758603405) (lf 864790095440904244) (lf 13758603405) (lf 13758603405)) (node (lf 135802505322663) (lf 8265006123018195828766) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 9298122883533751631926) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 954873085252239432) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 7896071247040891846696) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 139654889193596) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 9002947938064399990804) (lf 3162439) (lf 3162439))) (node (node (lf 99517413531813) (lf 9371657643955939688476) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 8265042159511796252716) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 137998776172566) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473791) (lf 972886382303821862) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1543577607) (lf 918841537642201128) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7379454321087469649950) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 8265006135112823734324) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753999134952) (lf 140754334384208) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11745222791) (lf 1008913530995081268) (lf 11745222791) (lf 11745222791)) (node (lf 434217) (lf 8265096195010743402526) (lf 434217) (lf 434217)) (node (lf 17114587351) (lf 123158187999296) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 6051198665889813790732) (lf 3326231) (lf 3326231))) (node (node (lf 188437) (lf 1135019264605519939) (lf 188437) (lf 188437)) (node (lf 17114341567) (lf 116559507521576) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 1130512367248523272) (lf 7449927751) (lf 7449927751)) (node (lf 3424599) (lf 17181098006) (lf 3424599) (lf 3424599))) (node (node (lf 88859811084653856798556166) (lf 7527046286976412385308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 11141341222) (lf 7449976913) (lf 7449976913)) (node (lf 819744752848519196) (lf 129756331606096) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 13355901063) (lf 918841537910636588) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 9297933719155262193694) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 8265096207105371308084) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 7674476113383164837896) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013707411) (lf 954863182198366262) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 9297933724652820332584) (lf 1548443) (lf 1548443)) (node (lf 141302345441489) (lf 117661166649416) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260709) (lf 90169483231246) (lf 3260709) (lf 3260709))) (node (node (lf 8117414155484147122316) (lf 17047249022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 10403020812) (lf 1908841) (lf 1908841)) (node (lf 3309923) (lf 8707610890496253411364) (lf 3309923) (lf 3309923))) (node (node (lf 8486322024707295297670) (lf 6715425576528734748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472298815690) (lf 100067235512366) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727329169461) (lf 13959913552) (lf 68727329169461) (lf 68727329169461)) (node (lf 963859940924637212) (lf 936857579513495620) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1138823) (lf 864780749256523806) (lf 1153035867104346182) (lf 1138823)) (node (lf 127554691580040) (lf 8265006121918684200988) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295916691) (lf 9298077843139431333934) (lf 14295916691) (lf 14295916691)) (node (lf 69826975031351) (lf 138002668585028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143932933) (lf 918829992434565166) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098977826827436180) (lf 7084369466302363254814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826971) (lf 7896125297933001785398) (lf 1826971) (lf 1826971)) (node (lf 141304359002337) (lf 114358336749576) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 117110136283269) (lf 963877535526600768) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 9371756729744811786280) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 9371909871923351961676) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 14496727060) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 6198817663272125448220) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 8264961094718503436332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 118757658886164) (lf 8389500973) (lf 8389500973)) (node (lf 3187075) (lf 1153049058962374692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1134996726899245086) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 139648446742556) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 990910679573217428) (lf 7084369478396991160372) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372058511608756486326) (lf 138003206422598) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 112711552835717) (lf 918833290969448500) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161174) (lf 8265042151815214858270) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 9372080996614564446262) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 8707800026287440527368) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 1135017070347386952) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 7527172394363048755240) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645)) (node (lf 3293515) (lf 1153052356423565332) (lf 3293515) (lf 3293515))) (node (node (lf 125906229469349) (lf 6715371533333206204444) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125705) (lf 8265060173910305767468) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 118757658902550) (lf 1957999) (lf 1957999)) (node (lf 734173611149213724) (lf 13288128580) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 2617368583) (lf 1008898686447255592) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 8264898036627138740254) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 8265042163909842763828) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753864818904) (lf 138005085618292) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 783713206178758790) (lf 1144013272338382900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499755) (lf 9298122870339612098590) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 8265096213702441074752) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 6125057699778824273932) (lf 3440925) (lf 3440925))) (node (node (lf 237595) (lf 1144026468625399884) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 139649252048936) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 118757658787848) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 140747555242006) (lf 3440987) (lf 3440987))) (node (node (lf 96218610196615) (lf 8264916049926136627228) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772246155) (lf 9372080991117006307372) (lf 15772246155) (lf 15772246155)) (node (lf 202317522370640) (lf 1130517866820010022) (lf 202317522370640) (lf 202317522370640)) (node (lf 864776894858919964) (lf 17181573200) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 4899282953) (lf 954857689941966892) (lf 4899282953) (lf 4899282953)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 15101272277) (lf 9298167918430513791028) (lf 15101272277) (lf 15101272277)) (node (lf 9445872513899808129212) (lf 7674512142180183867400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7748434236364146507923) (lf 1135007169977540662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 7379481348182792060968) (lf 1564827) (lf 1564827)) (node (lf 9445746397716005191888) (lf 7896161336625625464904) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211559) (lf 17181032462) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613777399822) (lf 1135023662652096579) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 9297942734051098345516) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 1130517865075179532) (lf 15638257833) (lf 15638257833)) (node (lf 3309929) (lf 114360215797796) (lf 3309929) (lf 3309929))) (node (node (lf 57727112241189) (lf 8264952078723155656732) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298815628) (lf 9297978763947629002798) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16443662549) (lf 15570526312) (lf 16443662549) (lf 16443662549)) (node (lf 1134996726765027356) (lf 140750776483908) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1204363) (lf 900827138461597726) (lf 140751985492038) (lf 1204363)) (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 8929188018558074372242) (lf 123156980039726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 127553751547972) (lf 17114783987) (lf 17114783987))) (node (node (lf 11610988683) (lf 954858789453594670) (lf 11610988683) (lf 11610988683)) (node (lf 4228309031) (lf 7896026205547059920926) (lf 4228309031) (lf 4228309031)) (node (lf 2056395) (lf 117659958689846) (lf 2056395) (lf 2056395)) (node (lf 17249050849) (lf 891787497708224520) (lf 17249050849) (lf 17249050849))) (node (node (lf 954862087049461892) (lf 1135014321366990912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 100066832859176) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 123159530176596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 891794094777991188) (lf 3506497) (lf 3506497))) (node (node (lf 1368227) (lf 6715326497336932417564) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639757) (lf 140747891441684) (lf 139104127639757) (lf 139104127639757)) (node (lf 3416479) (lf 14496874534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 1144001175226966046) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 9371909845535072895004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854716052) (lf 7896026217641687826484) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17249001705) (lf 1130538759688732742) (lf 17249001705) (lf 17249001705))) (node (node (lf 25840603750411) (lf 12080144436) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362526773) (lf 8265060166213724373022) (lf 4362526773) (lf 4362526773)) (node (lf 8523620447) (lf 112163071557696) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1062968268442927112) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145159) (lf 954875282128011340) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 8265042157312772997160) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 1130481580922486792) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 738672806824542230) (lf 3490125) (lf 3490125))) (node (node (lf 6641602578041397330052) (lf 7822176177757792567324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035209) (lf 117659287601196) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452463) (lf 1130534358420930582) (lf 140203773452463) (lf 140203773452463)) (node (lf 774708756574732316) (lf 2097220) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 9597689991) (lf 1144021519011135528) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 6641602572536254922782) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 8265060178308352278580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 1130534363923857512) (lf 2089211) (lf 2089211))) (node (node (lf 1712271) (lf 878307492667850806) (lf 1712271) (lf 1712271)) (node (lf 516139) (lf 9372080983420424912926) (lf 516139) (lf 516139)) (node (lf 193520556818512) (lf 9371909865326282195008) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359007) (lf 91268860657676) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1130533257969762312) (lf 15638257831) (lf 15638257831)) (node (lf 3375457) (lf 8560226081394077073430) (lf 3375457) (lf 3375457))) (node (node (lf 127004935774343) (lf 6715398554930970476572) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551710733) (lf 98967723868206) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 1130534359494672422) (lf 16443662547) (lf 16443662547)) (node (lf 900827138327379996) (lf 2097368) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 11342520453) (lf 1008900885470511148) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412517) (lf 7895990176750040891422) (lf 64324987412517) (lf 64324987412517)) (node (lf 778323) (lf 7527136373262611120182) (lf 778323) (lf 778323)) (node (lf 14093884496544902529086) (lf 675614715459846152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1946329093) (lf 1144021519950659638) (lf 1946329093) (lf 1946329093)) (node (lf 2056371) (lf 8264925063722461151272) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 9298167929425630068808) (lf 942147) (lf 942147)) (node (lf 3326247) (lf 140751985033230) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638012073) (lf 137998239301646) (lf 15638012073) (lf 15638012073)) (node (lf 3457393) (lf 130852890460196) (lf 3457393) (lf 3457393))) (node (node (lf 2751766537) (lf 7379517370382741323804) (lf 2751766537) (lf 2751766537)) (node (lf 6510223437) (lf 7896071250339426730030) (lf 6510223437) (lf 6510223437)) (node (lf 16980549861) (lf 15973179502) (lf 16980549861) (lf 16980549861)) (node (lf 1144000075715338268) (lf 1107999865461932100) (lf 1144000075715338268) (lf 1144000075715338268)))))) (node (node (node (node (node (lf 548883) (lf 783715955963707422) (lf 135254426697796) (lf 548883)) (node (lf 128104447402149) (lf 9297978754052024352796) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206733) (lf 109962840309806) (lf 15101206733) (lf 15101206733)) (node (lf 16443416757) (lf 16846340214) (lf 16443416757) (lf 16443416757))) (node (node (lf 1006739467) (lf 1144008871808360492) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 9371810780636921724982) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 90169080578056) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 7379508369780556333096) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 138552156323916) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1153003977911222292) (lf 3457327) (lf 3457327))) (node (node (lf 1843359) (lf 1144031966183538774) (lf 1843359) (lf 1843359)) (node (lf 12027736550504384708614) (lf 9297969755648862617644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 738675560972320788) (lf 15906726059) (lf 15906726059)) (node (lf 3309941) (lf 1107975676206022692) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 8707908152260916215888) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287650685304900) (lf 9371900848231422787630) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114783927) (lf 17180426267) (lf 17114783927) (lf 17114783927))) (node (node (lf 11610988677) (lf 1144009971319988270) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 105563719991326) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 8265096208204882935862) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 140746615717896) (lf 3195139) (lf 3195139))) (node (node (lf 3691241495) (lf 13423108168) (lf 3691241495) (lf 3691241495)) (node (lf 12685058205) (lf 9371765736944066543656) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 139652339056726) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 972886381095862292) (lf 3260741) (lf 3260741))) (node (node (lf 88255274378863047984037892) (lf 7895918118056491204636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 9371810775139363586092) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497500845) (lf 10403102742) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359103) (lf 17181229094) (lf 3359103) (lf 3359103)))) (node (node (node (lf 738671712145571973) (lf 819747502097350696) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8707709974640019669132) (lf 6641584558137745408030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12617996332616565440534) (lf 105565196386356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443580633) (lf 1044949473161969744) (lf 16443580633) (lf 16443580633))) (node (node (lf 10671480971) (lf 963869282075697204) (lf 10671480971) (lf 10671480971)) (node (lf 450601) (lf 123155906297886) (lf 450601) (lf 450601)) (node (lf 15101321431) (lf 9371864829330008408128) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 9076842994153359736840) (lf 3178765) (lf 3178765))) (node (node (lf 963870386419851398) (lf 1008918477656555596) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 8265060171711282511912) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 16845438984) (lf 7047274567) (lf 7047274567)) (node (lf 3539285) (lf 129752439291926) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258696) (lf 8265096202707324796972) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139654017630382) (lf 11007123492) (lf 139654017630382) (lf 139654017630382)) (node (lf 810737553593761820) (lf 17181491270) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 7822194193255813709854) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 123157382692916) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347516) (lf 1130537662861443182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 7822194198753371848744) (lf 1564861) (lf 1564861)) (node (lf 15101305049) (lf 8265060189303468556360) (lf 15101305049) (lf 15101305049)) (node (lf 3522847) (lf 1153035863212032012) (lf 3522847) (lf 3522847))) (node (node (lf 1279055281468424212) (lf 16912449603) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1597507) (lf 6641611587432091074604) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 140754333794312) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 1153052356557783062) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707362447522) (lf 8264925057125391384604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249124497688531386436) (lf 9371756733043346669614) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007157) (lf 2056260) (lf 2007157) (lf 2007157)) (node (lf 13087506460) (lf 17181802604) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 1204357) (lf 878300893987373086) (lf 972891882009526342) (lf 1204357)) (node (lf 127554691580068) (lf 105563585773596) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839167571) (lf 7822338317239982850094) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 108862053597252) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7453250302387237781643) (lf 878307492130979886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 8264952079822667284510) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827027) (lf 9371846809433940754486) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 1153012773199069192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626117) (lf 963875879145439267) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 7896017203845363302440) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 9298113888429124780108) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8707610881700160389140) (lf 3391803) (lf 3391803))) (node (node (lf 1843393) (lf 1144052854756982908) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789314) (lf 100067101294636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 10403086356) (lf 1941613) (lf 1941613)) (node (lf 3277175) (lf 1153030367264423972) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630585349) (lf 963857187447791646) (lf 1153051260938453072) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 117658213859356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510599237781) (lf 9298167915131978907694) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310421687) (lf 936857584546742342) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13758734477) (lf 878307492533633076) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 9298023791147809767454) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 9371909859828724056118) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 1153030365385375752) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 963880284506996808) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091037) (lf 8265006128515753967656) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 9298122900026426048596) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 1153035863748902932) (lf 3211591) (lf 3211591))) (node (node (lf 95119098552453) (lf 6346436651858344083484) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013063) (lf 9298059827641410191404) (lf 119311039013063) (lf 119311039013063)) (node (lf 1067481769849749676) (lf 891797948437413910) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3506559) (lf 8560226090190170095654) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2617319431) (lf 11275624488) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 7527028273677414498334) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 122610110881943) (lf 9298023803242437673012) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753999134936) (lf 138004280311912) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 11745353871) (lf 1135006073083625524) (lf 11745353871) (lf 11745353871)) (node (lf 532521) (lf 9298113863140357341214) (lf 532521) (lf 532521)) (node (lf 14967038111) (lf 138551351017536) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 81373255860236) (lf 3424537) (lf 3424537))) (node (node (lf 188425) (lf 1135019269370642508) (lf 188425) (lf 188425)) (node (lf 12819292335) (lf 117659019165736) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 936833943771676680) (lf 7449927719) (lf 7449927719)) (node (lf 3539287) (lf 936831191234412566) (lf 3539287) (lf 3539287))) (node (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328511995280900106) (lf 9371909854331165917228) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944145) (lf 16845684774) (lf 7449944145) (lf 7449944145)) (node (lf 819740898585133084) (lf 130855843250256) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 9371720695450234617886) (lf 16308936883) (lf 16308936883)) (node (lf 15101272279) (lf 8265105214304626065460) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131228) (lf 972855593964519432) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 963870386754863158) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 9371720700947792756776) (lf 2056381) (lf 2056381)) (node (lf 15101272273) (lf 123158724870216) (lf 15101272273) (lf 15101272273)) (node (lf 3309861) (lf 972867688995258382) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 963886874261880899) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 95669054717996) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 16845471756) (lf 7047028777) (lf 7047028777)) (node (lf 3342691) (lf 1153012775078117412) (lf 3342691) (lf 3342691))) (node (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 990906280989769868) (lf 7822239238048180518958) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13724936101522781798452) (lf 16846028880) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 963856087936163868) (lf 118760543928388) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 1204359) (lf 864777994370547742) (lf 1044953874094161990) (lf 1204359)) (node (lf 127554691563656) (lf 9298023790048298139676) (lf 127554691563656) (lf 127554691563656)) (node (lf 16309215443) (lf 9371864819434403758126) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 14496071707) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 42334217674757) (lf 11677319203) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 8265060179407863906358) (lf 1728715) (lf 1728715)) (node (lf 141304359002305) (lf 14496628744) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 810733704834072708) (lf 1008911880586788928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 7084369471799921393704) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 9298167931624653324364) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 130851816718356) (lf 3375425) (lf 3375425))) (node (node (lf 352291) (lf 6346391615862070296604) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 9297978762848117375020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 1130534358286712852) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 1153052357497307172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 1134993975838007326) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 7896161312436369653788) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 7379517383576880857140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001717) (lf 1044943975603830854) (lf 17249001717) (lf 17249001717))) (node (node (lf 112711552966797) (lf 918833285130903604) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107986125593821334) (lf 112160789856286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9298167940976408625308) (lf 109964048269376) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3482023) (lf 9076734907762302648328) (lf 3482023) (lf 3482023))) (node (node (lf 100615985488007) (lf 1144024269602144328) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 109962437656616) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 9371954913417183887446) (lf 15638241445) (lf 15638241445)) (node (lf 3375437) (lf 1153055654958497812) (lf 3375437) (lf 3375437))) (node (node (lf 99517413499013) (lf 7084306414808068325404) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 9298077842039919706156) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735147) (lf 138003206029334) (lf 8523735147) (lf 8523735147)) (node (lf 711654507528044572) (lf 13959299140) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 4764852231) (lf 1008913530189774888) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 9297915704756752678942) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 112162266251316) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 138005219836022) (lf 1024123) (lf 1024123))) (node (node (lf 9597722761) (lf 1144013269854871604) (lf 9597722761) (lf 9597722761)) (node (lf 499739) (lf 9371909846634584522782) (lf 499739) (lf 499739)) (node (lf 193520556818512) (lf 9298113881832055013440) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473693) (lf 90169349013516) (lf 3473693) (lf 3473693))) (node (node (lf 253979) (lf 14227767363) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 8265096200508301541416) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 118756383612936) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 972886381230080022) (lf 3490139) (lf 3490139))) (node (node (lf 127005338443943) (lf 9297933718055750565916) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 6715425586424339398702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317388120144) (lf 138003206160422) (lf 202317388120144) (lf 202317388120144)) (node (lf 878307490923020316) (lf 15571026024) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 9740205152082650513412) (lf 954870334929666092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 7527055295275178770462) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 9371954894725486215220) (lf 14564368585) (lf 14564368585)) (node (lf 9335178535360133824700) (lf 972858892499451912) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 1135014320695902262) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 7527055300772736909352) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 8265096218100487585864) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 118756785815566) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 9371729710346070769708) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 747682759824424974) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342697) (lf 14496858148) (lf 3342697) (lf 3342697))) (node (node (lf 2751782921) (lf 9297969746852769595420) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 9371765740242601426990) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 16846225512) (lf 16443662517) (lf 16443662517)) (node (lf 1134992876326379548) (lf 118761215098948) (lf 1134992876326379548) (lf 1134992876326379548))))) (node (node (node (node (lf 1335435) (lf 918823944785068062) (lf 1153049061244076102) (lf 1335435)) (node (lf 11611234443) (lf 7896107269240841109532) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 138550143057966) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 138004279394372) (lf 16577880279) (lf 16577880279))) (node (node (lf 13758472331) (lf 1008901984982138926) (lf 13758472331) (lf 13758472331)) (node (lf 3691307031) (lf 8264961087021922041886) (lf 3691307031) (lf 3691307031)) (node (lf 1663131) (lf 123157516910646) (lf 1663131) (lf 1663131)) (node (lf 17249050817) (lf 936823494653018120) (lf 17249050817) (lf 17249050817))) (node (node (lf 7822230220957683957892) (lf 1144019869408149568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559213) (lf 7822239234749645635624) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 138552693194836) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 936830091722784788) (lf 3522881) (lf 3522881))) (node (node (lf 1400995) (lf 7084261378811794538524) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 7822284272944942678060) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 140754333892628) (lf 139104127639725) (lf 139104127639725)) (node (lf 3441021) (lf 127554489745446) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 1144021518340046878) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 9371954881531346681884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 8264961099116549947444) (lf 1761367) (lf 1761367)) (node (lf 17249001689) (lf 140750777180230) (lf 17249001689) (lf 17249001689))) (node (node (lf 9961448981879698046982) (lf 13087703092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421737) (lf 9298077834343338311710) (lf 3691421737) (lf 3691421737)) (node (lf 6510338079) (lf 7822338327135587500096) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 1071975467697684488) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 954875276826345539) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 9298059825442386935848) (lf 8523341879) (lf 8523341879)) (node (lf 1099008067021611172) (lf 698140414741495816) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178833) (lf 7305649325995941199894) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113757855906) (lf 8264898035527627112476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906121) (lf 123156845821996) (lf 128107668906121) (lf 128107668906121)) (node (lf 139654017663206) (lf 1107970730551590934) (lf 139654017663206) (lf 139654017663206)) (node (lf 774704902311346204) (lf 114362497499206) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 6715389548831227346974) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 9298077846437966217268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 1130537662458789992) (lf 2056435) (lf 2056435))) (node (node (lf 1155209) (lf 900819991971561526) (lf 1155209) (lf 1155209)) (node (lf 516123) (lf 6641602578033813061672) (lf 516123) (lf 516123)) (node (lf 23623114832) (lf 9298167925027583557696) (lf 23623114832) (lf 23623114832)) (node (lf 3408159) (lf 108861046964236) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 9371909852132142661672) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 1130534357481406472) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 1153035863883120662) (lf 3408225) (lf 3408225))) (node (node (lf 100617059360903) (lf 7084333436405832597532) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 7822230230848925761582) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 1130537658029604902) (lf 16443662515) (lf 16443662515)) (node (lf 918823944650850332) (lf 17181769832) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 13490004101) (lf 1008913530458210348) (lf 13490004101) (lf 13490004101)) (node (lf 3557072917) (lf 8264925058224903012382) (lf 3557072917) (lf 3557072917)) (node (lf 778315) (lf 105565330604086) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 7674521149379438624776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3557007381) (lf 900825489529700416) (lf 3557007381) (lf 3557007381)) (node (lf 1400987) (lf 9297942731852075089960) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 9371954905720602493000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 82473304375316) (lf 3375405) (lf 3375405))) (node (node (lf 1302685) (lf 1008923970718318659) (lf 1302685) (lf 1302685)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 1130517865209397262) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 7046766629) (lf 7527091322972686172188) (lf 7046766629) (lf 7046766629)) (node (lf 6510223433) (lf 8265006131814288850990) (lf 6510223433) (lf 6510223433)) (node (lf 16980549845) (lf 16846274670) (lf 16980549845) (lf 16980549845)) (node (lf 1144021518205829148) (lf 140751447654468) (lf 1144021518205829148) (lf 1144021518205829148)))))))
set_option maxRecDepth 524288 in
private def p31734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14941bc517580d242528b9c523223945c62c186850b7d1b0e3ad86c300ed42460379090834f069c362516f8dfa13fc38a876ea26301b4898442d885a12828b6c4ab086d1dae0fb804f0aa61daa86ac4bd21a945ae29684250be145a601e80848e1b1ea438682e48d9b1c5436651678a9a0e0a8b2c5130b850e4e1b8855b076e0e4a842c19d21091dae88685d90c361dac37e50cb8c5a0ada21ec19d219510e621c84870879458e18f823ea2c318b4230515f8706030c3658730a2bb140c2e1515b892e124422d515985d609628abc2a30c35455614f81cea21b065488651318ab60dc41d99130a2a7114c3bb51518a1e1444013513ba2761cca866c3710ab20ecc86642ad8c3a1472155c2ab055a0c123b5c7150f211ca63cb876b09fd07ae0ce81ea8d5f1abc394514f8c361e063c087898f2a1e228a6c195009e44362a9910ca297160c2d7514986d200bc1bd51478b06170a8a2c5570b85450e36986dea20308941824725a2021c928a0c1950aaa073a89fc16b0082439a89ed0870e5d44ee3ad86fa889f12441f64379805e0de2226c44f089a128289cc571070644de879877088c705e40a1446188c2123c23145df80de177a89ac41108bd05ee0bd8776a2671d6c361478d80be021215cc56500c60e5215bc2b705e20ae205fc0bf0def1bdc365c78d0d9544c62298394a25f003c005813ea25b002c0a0438f86e20e3a895c06907250a660d98115052b0a641748294a253055c32c84bd068a19fc8248172a10b01bc8425127a24e313c18c8b7aa24f0c3c184830b170d051e245848506a61a320a1c147002e050a867c627219d44960cd80430379448e19c84bf21b116ce07581168b6316cc28185b0a243100c25283f4a23f1e84381c77f0e0544762a38570a2370d3c158477781d605020d3c7150eed00ce0c98033045a069a88cc1130525445e7e68fcf0b963f2a3cdc2e50f361e6288ac19d03db159c0f65113869242623d8c7b10e270b943908712a223104c2f247838f2e1e0a887c19f043e009a396c0510e59443615081cea217006428e51098aaa0e0e1b583828f0b1de43c2510784d60c12882c19d0ac61472881c5c70d7d44063cb86c0a1ff171c3b8473fa1e61cfa396c36b070601dc39687950d7d43f61d683a11a9943ee10e82589b3709fc6cd4793884e1e7c3a1c7930e85178628e865f0bc212823cdc7a90e191ace3cd86b321f31d7c26d50f7861e199a87ac36906f10e061b58380a1e71e5439650f1891a127c1f750ef85422c62333c6570ccd43b632b83150ccd177632f85dca1d70da429283a706f117762ee84a0a1d3183433950e781d60462872c4d106b21a3a86cd0d909b5438e25583eea1c3197426686330d19437e0ab833d024e05ca861c3372185437618c859b0cd5436e26e90d986be1d943b3871ca0a3196c25685ff0ced1b862c990508d530d343474449889219d635a86e08bb712c433a41218cb619cc33a85db0a72147208dc11b001e0482353c0090d521a9a1cbc06d072d435e32e861d0d1a123c2f250d589ba1a04367c7a70eb911663c986ce872f0dc422c8565072d434e1ab8690a1a314dc103857e8a4f149c0d350b586e242d2867c3530d1543362288394a19715740f550c984e60c12863c6070ca1431613582b2a1870c3c1af50c1803a050285fc0eb02891a4632e86908e171de4385439186e20e4285ec41109411e1e10e823e8d5f1abc3c350bb8dd61dca85cc75b0e511bae3cb86ea8723114c1d78390a16f156c85850b588a60ebc1ca474d81da0c12378c0eb008a0a3408e46b18d621bc2047c15f011d1b763a686dca1670dc41c850b186e20e4a853c19d2161177e1b890a6850f0a1c29e85df0c2142c60f5855d0ad20f1a84ed09d0db942be2da825e8d7b1af436e50ad8a7616ba332c6570cc942ae2c185bea15319740f685630ace1a42853c569072542962b381eaa14706740f650a181e204fa84fc0eb027d42763d4875ca13704440858026a133087412f5097895610d284ac371072d424e83f84dca1230dc42b48396a11f06742b481eca11b129420183eea11712941f750898cb619d2843c7970e4942162b481eaa1071d743a4c7a90e914206369875e8e031e7438046bd8d7a1d7426e507fa09e1d7a3a6c7a90f311ad635a874ca0fb12c41f9507b863e418a83cc57d07951a2e32e868a80030014000852506f215c439287970ee541de2c185aca0eb157c2df5073843a096a0d8c21d0b4e06c412050718a1a144c2df506f8a02140c2df506d8d721e8a835c0910b1e418a3bed0590b2a1e842ea86b78d6e1df282cc31720b141a63d38798a0cf0aec17c8262a0cb067c0d08304a0c7087412250618cb60cb42d486768cd3195c334505f8e321b4e3ce86d2a0bb06b4192823ea0b70dcc1ba84a08ef7103c22445d78ef6175a82cc5950cd5415e135871f843a0c94182416782aa059a379d04f0e31103620684a08b8f1e5437945c58b8a142c2e346bb8d761c7a383c77f0e0d1c163d48704a0ab104421b50538406175a828c5d50cd61dee3bd904f8f3a1e6a826c71720971ea436e50498f5e1b963b386e48f4f1ea43d3504781220912822c2e90565410e3d386bd0f3219aa820c327052140fe1928240a07b0d7c81dc7a70f521c5a35cc6b90db140e60aa830d02cd40de0ab84bf067205ca81ac3d107d9) (ReplayFast.packedGroup 6 0x42da881c54f0056440a8ccc52f0351465e015872c8b1b0f442c6519584d60ad28c9c069216d440e126807722060732363c54d0e591a962b481e881371a94363809aa323114c76a50bb8a7a070a01cc039073a06a485d911ca31f09ac1a782b4a31b121422f518b8a0242c28c4c03f0109461e05783f0a2e7018404251558aae15fa8a0c6070a55428e29b81c09f1b157429b8ed983d607a40e1905703810e4e031839287eb00fc0de43f187e212241fa4ed184ae158c851477f84ae1dfa2f1c351056910be20d85e301e910b6217842c8d4f17cc28e40c181823bb2061c75d09b503063538ed10412018406f855d03d2092c06083bf07323dd47c680571f063b6404383e1006a030a7c6ced1018215b47c6513d868e0d92833c4db0d561d7a768cf7501820e64768805720cd44ee135828ea273159c0f4513784e614aa886c2250a393e462a3852522713e367c8910d1f193e461da83b71f211a9e77686a71ed11ea630384328d4f3b4406083990f523cec7b880df22121cbc0ca805706d644dc76b8087006a049435347a9a2121cbc0ca805706d6017c06f91371dae05bc043877702823c2407387a89da33dd40608ed11ee544361df8f8a9da30edc0318f790b9e3b447be50e989aa064286ec35306093e1683886349e7f1b4c81c4f3d80be1dda768c56121291db602c91548e6712941f640c19dda3dd406087331f0a01843b790dd04120214014803b0aba07a41258ed1007a2cdc3b68647052a0b346294ed19e7e3cf47688057010e0f84061d141018543767ba80c10e663e1479d805300c21dbc8338f72a153043407a50679ef2151c06f83831dae1cbc8438f891ee1416629185709f1300d48744f859f0a3bc47bb4f878a5a0dea7c2c733041e1e3c59b4f6b99da04ac6444f0b967604a4526476d829a3c2a399c7330eda3bc63248f8080130024061476d9daa3e147ba47338eda3dd21c3c73302520e1a365cc1b025a2fb2004c6cb00113bbe01a854721d244f41c24edb886a1df624b83ee8edb1df4031876d1f060e9c7c84ed580c642ca398c0630ed91b26268817c8d5b0f4c04744f7869e419a062c6ad0df503067ba805f20b2003c014803b21523e240a0816f221a44ec0608eef0c923bc2060c057226e0304852855d03d2092c06286c90d96421c398838309ee15447c38edb07c243d2060c0571daa3dac86e80870182450636486cb210e1cc487a84f7070544ee02f90a90eda3dca7c7c5330afd3e2602f90a90eda3dd43be86491eea3e3c1cd8f88a153443402f9059001e05047ba90a9166e06141678cb6a26f015c88487310d9603040438ed6a21b01f482c50dd9daa0f847b54f859f0a3dca82cc05f1eea42cc82c8f770f1a082489b910d0c9207bc86e829b1ede442489d912aa26f017c859910d07363dc2822d04506c944363248f8ea0b3017c042805f216642a47bb8f7303de4162874c3e121d543760a18c89030a0b1465b50a9a1523e161d0839b1f0942a602f90b31ee541667bc85471f023bb432280571efe410e1c1913722e51ea601886a68f3b15ec32086470bca14723cbd04f0e411e562ab90aa8def030c37b81cc8f1f3de40fc8f688eff158c0f4477d9f160e6c7c147798536050a3b7c56907291db62ad83948ed7195c82145dda0b61772370c6570dc11d9e32b877c8ecb1524886475b833a42a23acc2a10ed5149e0c985268eaf195c86e47558cb643a20bac15702e906ae0c981aa8353064c0d4416982aa05a20b1c15502c505960aa816486fb0da41be417782ae05da0b9c15702e505c60ab817083a306540e8438586d60e120e6c1950399072e0ca81ca8cfb196433e46838cb21a0a33fc6590cfd19ee32c867a8e43195c82c438786d60e1a335c6570cd51a0632c86808dcf1c8437346db8e421b6a384c7670e111cf63b387648e2b1d9c39e46c58e2a1b121e7c75b079d1ab63ad86ac8e671d6c399473b8efe1cea355c79d0d550b963ce82e48e731e7439c470f8f521c3a3a9c7790f1d09a63cb82688d4b1e5435244ff8ede13fa3a8c76d09fd120e3ac84828e6b1d54241470f8ea2120a384c75709051aae3a98482879f1cd41e742e58e1e0b92134c70904d1002635580088d4b1a9400446ad8d5a0022895c05b22810ae61b882b8a2230dc4895452b8cbe4442019c52b0065442602d91088bb7196c2ed46a98cba1aa21c8c06d072142d603690b4a1a3157486840f582ba03d22f2c65f0bc9089e0cf82268d131974344468d8cba1a32347c65d0d1d07a60ce81e883cf06740f343d786e60f5a0b6c15902d907160cd81c48387066c0e141bf833606fa0e0c19b03811636330858c8ce7196c33946718cb619c2337c65b0cdd0e561b88394883b0dd420e41bd833606f20bec15b02f919de32d8676a30b0c6c33450a580d64292870c35321c1439632e90e4a11f01bc84750618962418287fc2f905e60aca124c41108b5073e2a4819521fe073a121c24305d609228c1c561216146061da837108a20ae28bfc5830b55415e1a790568e2303c40a246d98db20b943b387108dfb1c5437e515583f245528bec4cd21a544360fc910d21ff43fc2b850a5833a0abc8524c8b8546110c645517b8ebe1d063ce87408bbb177425080f308390dee1b4837aa2f306540e75155832a15248aa41ed80d6067415781eca2ef05ac08b437986d2)) (q (ReplayFast.packedGroup 6 0x127c6a2927d029e369a93ec49f03de49f493d8d45000201ac0fb8dcca4f7010c93d527d893e35140fe8dc69c8f01ac0a046af8d5e45aa70ece1d1c8d49ee29d823d038138de03d926e893f038c06f849e8d9709343658a789c3b387471b527982ba057c28a8517004d49be06f8000893f127c24683ef0002018c6f68d6d1bca49bc6f45277807a046293ac39f070549ce0708000a4e305740af819d00de009a937c3e1073601ec67246f7849a153c37b526d898a05d292bc04524ad49ae2b28394a4d30c6c33552679bea0e946f446a580de1a9238dc7030e3549960808c18a4bf14cc00c801b05f6126c2ab925ea4c70f6c38752618d361a3292ac62508b545c627986729c1f0e841d38e0ea28b160c8a2515f8d2619ca70ec39b1c3942e617f82f5217143c629985831aca16b285cc25b24a935c6015802f1ae13806719839f1c313596176848d24a5353e2ab85be943719246b2484b81ba353a424c55f22e11c9e02b915e835705740ac8045023100a62c19104800342e46fa81ab0002080c6a2803f0e4d000685c8df5000200a46a2808187563792026c50b0b5d00a66f283a701c637b2000d0b91bea06ac2a280291ada127c0ac848d000200fc01e80e31bca371c6c78ded07de3e241f0872b0d6206a407f89b90102286a000d0b91bea06ac0148df11ada3514000804d00ed15162928de4829306dc11f404da2661dd436090871bca14947c48ded0ae2150c2a38dfd24c237a2000c15d02b60144027804d1bd237346d38569216a114c0a482af1bca37b470283e10a8a0002393c1ff1b8d06ae0af815d1be2212401383711bd206ac85c8df51bca0e740718d4500a214946b680350e4e107c1bd872b0d8a080c03b47279be21c9c0d548498356379485c8df51ada0bfc176819b047e21241d580e31a8921266fa819b1b8e06746e681f502b2038c108884910821eec04c840510951c9e0ae815901c635140a881191b1d06ae0d5815f02ba1c9c01385090a2e0bb417f819b047e43c2393cded217237d46b681ab093e0bfc176848d06e2141c28a8de507de37a47c483a70a8e1c9c84387850ee616bc2d58e09047e198c3368e0124c607bc82c52639bca149428381c304ee17bc31f85d91c09494e3239252a1e343c42d7515182ba057c8a850b9a17237c292fc5830f3a15fa929c6490ce506ae0d58de4a173192470441ab9ada37e492981ab045a42e46e341aba4a606ac85cc03f008a3514294c1511b1d06ae246849f07e635b46fc83e50a52494c01482ed05fe09140d58d451b8e0f9429481fd00662b943778217217243d41cc839f216e37a20d5cdc702b22734014803d1b1e03fc0ac81ab0dde42e492f837ca4c30ebc8c1525f8202273292ec0db04bd3fe625f8ff8a4b715740f4525988a20ad292ac15f02b60352929c2ed05fe091424f848d1bf235b492983f31b8e08b492a83e51bc9494e6b68df905da0bfc122849f02ba12340af819b24ae009c1f98de503de0dc41f28529006a37a492c892521ea020c3958d450d8a494a92cc39d073e37d41058d44a4af05740af81c10336141c013525582ba057c435886d004d069e0d38076a4a7014403b5251825205c23aac4ad06521d52927c09902d14936267862d0276117a2c4c6610b121282925c19f033a0962924c115248f181c21c5245826604e401352438446097a920c37307d9182e2fd860b0a3948fe36784daa47b12ec25e8cdca4770f2c1e1855b212948e684084daa46f427426f40b3816605b27fcc175046b427426d4231846a0b541184eb39ff23acc1cf9010a46b0ea41d38ec8a4673ffc75383ad201948c6257869d0bfe48be1978672a45b103c2154fe18b723f82904c4b5241148ae185920aa3bb0bac17381d523b948a61ab82618c4a1334346425d84c20bcc12e522783a60ada912c34f03a6488e87f825aa4431a74844521f8a6e071290ec4c90d320d5c347503ba07619fa90dc34904b548660d1822ea42f106407a5203864642223cfd2030f3d48562dc9213868a131434051d181ee47428d0c21b234142be05d90ae8dff1c3437f822ea42314ec0df520f8c4e1a32906c53d0a7619da905c21b046548261979088a40f1a74902c6010ce5480e3a1842aa403184c15b51ff83be446a8fec33b0cfd47ee18a85ed0cd147ce05391f2a3f308741ab825ea3ef06b414751f58b721a028f9c09d004d47c60d6820ca3df09ac14951ed8bfe479a8f5c61302460ada8f4c6f30cd5479e196869d23cb129c33947158e2a0f9a8f1c7a70d0147860f98f9ea3bf077c8eec0cd04b1476e36d8746a3b308fc8ebc53b0385175e2eb8664a3ab0c6c2c7866aa3a706b414851d18bce0a4a8e7c067004d473639e84d6a39701b484f4f858abe3e128e4c5950e42447c11751c7a09205d28e2c0ff02cd470e17c8240a3830bcc12043e988fe0fa28dfc6150cfd09f613e870ca37b0c4404c810702c546ee067825ea37341bc8aa51b78aba079a38ac7150f4546d611f82210b5546ce0918613056946c60e98258a35f14dc0df50b380da42ca8d6c537235700fc0e04731876e1cc28d4c0ef004d3b460338ed0a34f132434651a580d2460a7c3c4251f0d468e36186fa8eff019c3bf51a18e1a1bfc11941a7834e15c28b2c50d22c9467e022853d051a070a8cec58b044d3e361038f8ca3330a048cc519b80da) (ReplayFast.packedGroup 6 0xd3c33090cca58706b4121527f8b7a16ec93f41478d26189c0a38672a55718140da8294a45748ac185870125553b4682d812083db07b476891c4a583048c15852bf9b8e4af68248172a367371c8d98172a577121c24b83f2a573068c14a52b783424a12857d213215e49b295ac66b20da37e2959c66104420c12958c3250372181414842a5854a093a957c595043608ba93cc0b724f14ab694c8166a5571c641af52a9835a083a953d04f0cd54a8e0ae826d0e3d034e18d92a302cd034606980d0a54b043c05952a3a0da4612950c7030dad4a7e03581e8a53b04240878026a53712140b65299a0be0d7a94bc337067229fa94ac58304811d6e19282f9050a08fa0f6c1ed0eb6019c363515d8a024572768ced10eb601ac0be52938b4e14fa948c2f905d60bfc886528f85f20bac14840d181a2009a946ccab02522a7a357c26f0bc900de3578036a5170a441499289808a070243fc87d10fe14725dac59517694a1e13785f721ad45f6312917ca50b09b401352838c0a193293fc3250e3e4194137851ca21712ac8858432a4f312cc0b651b18bce0a5a318c631236149d60ea80d304b9497e12d925f04bd49c61e883d3044d4436832910d0609499e02190a2a4a30cdc928525f80ce07aa108c1ad0421494619a8bf2a45f09bc18251f5860a4194110851ca3a706e412151d1803a05128e7c3cb0782018c84a51c9836e090a8e2c4d106b21a428e1c11302d946fe2de851ca36318bc28e51ad882610ca8cbc2210b19454623b8438a267461407b85e7087144c62dd858ca2370d441825119825a130c0b9510b892e0fb2878c325022602dc0b650eb8b2619aa86ac1b5042d433628e8f9103c20aca85cc26b1c09091e14282468bd317a43944f918c4218ac28e45e384d6178a7c3c1ad042d3c2e18d91c88def196486a453180aa1bda01cc53100713bbe1d08eee9c6f0e747c84ddb8c0e376a719c34323e9387625d877a870f0e1c70e4e2f80a249d270cc4c324a1383e18991c49c0b0c948e94269833209a21e7c36d079d37f618b924e9b8f13146e34d71867e35c2396c3290e5937e618d8168806f00dc7c34df5896a48ba6f8c20b23591dbe037876e9bdb0d1482587a7098a371c0b986130246117a6f4c3fd09b93796088816c9bb709ac88c4dcd8f4a1aec8614dc7868a19fa6d3c31b0da6413c0b391d12309363e0808d798636059a6bbc1d3223535c626091be9adb13241a9868c9ad712f426d467d824e40da240c4bb09b511262248172854b1e9c340867d09020a943864d65898604a40b94a1b897e196426e90d50eba16d48259113017605d244cc4db0d9e19fa3bcc34f23611dd626883590d191cb630086708df70be417481ad0481022e12d825f0116473a377c32523860a42375c325035a470c8e946c98b52176a156c62305591b1e1ac86c88d8714e4014455580be42fa1c2c15d02be0e122a2c5610b7d127e2388652839f0a7c0e741a98bfe19ca038c06501a900ae01580711aaa06a4937806301c601c422ece331c320e6c72141a980e2127c93784950936056c031807b00be01e422e8f0b1b4d01c60d4807100c649ba294c0af0b5501c60d4807124dd0e1e7078e2f073a384a038c0e300e20e1c24f8de91bda0e8403c8b3680e301c46fa43879c6e06a60158d4480e300ac03883bf143501c66fc8533005601c42ae857f0412286a038cdf90a6606a42ab807121e215fc000823d039b037c10641a99bf214cc015849f05fe0bd412d82fb093635146f48dfd1b9a06a40e68001217200ec6bc927922a209342bf889911361e720e6cde900b637f40ad805d00be35e40e68da7049a1bec1c38a7887d7006c88541a98a9a15546ed40718032006c29985830aae14742df849505ea0bec24d861d0d1a190c2f2402b9bf200ac0388dfd0aae160c24a82f51be216fc32086490d1901c603881a91bd20fac24f86c687d70e7c6f241a99be214a41cc83eb00da369c0d4802b0ab605740ac814b1b1e0464235838e8a530fac0348371035249c46e6804f0056127c6fc8df10766497c6fe81cd0df601c436143eb86e206a4938802b1bf205740af8001004e49e46f283eb1be2373417a82fb219a44c41d98e050576369c15388de87d714cc1d48ded1be20fac6b285aa8353002c0d480008a4f03640004081892a0bd434a868e805702040158df4870b066c021802683530104294402b805601c41c280430082127c6e38de50a8a363c06c8d79009601dc36090870dd606a41bd4385805601c4293872d06e249c424f87791bf21b0484383848a4f1cb41b8927100e200ac24f815902be02e411487750a4e1bbc899877980ee013c02580d91aed1dd66fc815f02b202e411e8dc68353040c0d4472d893e37a4028807100ee44cc3ba854522390e161ec83eb1bda43ac6f24071805e3792015c00100e2019c6e6800100e235b49338df500ca00ac2a4849f0e5a37a2015c02b070901c66b68de91ada000424f8df5074a151c038806b232e0e160a78d6a80e335c41d285470002012424f80770d7e43cc1c2843f0b8e01cc038815b1b9a1de489551038a4a43d2040c0811be907362a781cd049a35e26b6cdf51ada00040348d7900de3734024849f0102440c93f8dfca503424c335527f85ea000403482ff00de09646fc85830ac2170a24fc49f1bf149f61018df4893f))) (q (q (ReplayFast.packedGroup 6 0x512797c14d1e5d502e2d285fd0ce15026140827f1e314d0e0ad865d20ca4d0aa03c1a5165d50162568432a80709fc7c05279865649e26f2c4af065602c46f2540182da467c11f5359867e4d629d4c4cf22691c4e1a793a884570c44115828104f21c4a9ffc62d02814ff6191834727914fee19181a8a7f309347d353f7808a08fa8b7d1fb1a39072e0ca916f03954fd6187866a8bc315942f053f3820648b29f8c33d068a32ca9f7c21b06220b9295fd04f21d513de05d84f6a54f0d3c0e98345098a35dc95f82b29a2f165418c92a6976b18b4235864e8d931b2468b859717a11b262c98bb4835f0cb436440b5835e02d29f6c32d0be619ca9f5c32d06094fa612a86dea7cf14ec2d553c58c4a4f129f2c6270d214f8e3a98618a7c3163c12140b5816a08fa9efc34d0d360d929d3c349063e4e9a9eec27305654f6e0e9834f25c94f660e9834f20e5106e20d85e4a7af0d5428885170b7e4d7a9eac65f04ea0c129e9d04b0f4e42ba9e8c57d08ee0f2a9acc4c126b14ed60b3918501ee4ed29e7c31521d54f369ce906d23f54c160cd819d041d06a625681a885c70b8c1329304a7974f1c69553c98d3e0d929e3c5b918394f162359134a7870cd419d8cb2a7830ab4964c4b1259113de09186130b6a13da9dfc5b504c54b262d185fd0cdd1a9e1a992c88bb712c42ed86730b3a168c35353bd8ab614729ddc5ff0cdd4c8e2bd8214a5431a4c96d524f86a24c8a905d20b2542493a36cc2670db2493a9dcc1d309ed4d5617c9354a76f15f410a5223869e074c9db86e50f5e371c90986130b6a488a9dbc345098a49b40b980bb02464e5e9cb8778a4c30d4c3139260a76b179c9965045868e1a6c3139044a72f0be46bb425586364e5a046c25501194c1615981c7838e093a389c71326094eae29d93aaa767077c12c42a9855209629d8c27106094ebe1208043275b14dc0e1452b8bea14aa9d5c03f03854ea682587a723660be485753a7843a41ac3d586df215d4e9629b8242a747173433553a18b1e0fc29cfd097092e438a9cec313020e059a835c31b0da6413c83550af868a42ba88cc33d223141ae6fc906b0cd54e6e311857ea7331b4c0b353978da6413c0b3828323094e561a48364a72746149c8c7a30d72383a301c6030a394c7e18d931f1bf14e3e2628172a71b0dd4219538b808601041475389861608ba8dfc5bb237d4e1e09b86c6a70b158c2df5383801604629c0c329266a19da9bfd0e726b94df614980450521412682492d2a6f700f41065379852206d42d75377898a0d140b95375865218342568676a4db0d149365373822a425a9b8c4ab07e6125c21d536fa6ba00fc14752cfa59e320c1638b2e9d1f07e474740a38446028c356536d8a6e14d414a536b8256049c569536988d2104484b5367826e47fa9b2c5390b594d8e087936183760a529aac68526a94d7e0cf819d04b5174e35b85d2a23f447c33351c7a4260d1426291c6a6bb0a3c99d81c0a5bb4b74969535b8a7616b29acc6150d054d5e13586050bee4332880c66122014d5612982b2a6a710442349351895610ca9a7c50b0b594d3609b8131004d4d2e8ce806b04b14d26255932ca45f197c91753478082010c14a519d84be09642b181eaa2bf0ca4300915ea17b12ac85e408d811a4672768c4b502b24824768858321c94d1630086931be94d0e25885db0b3a3b42952c4b3064e4a929a0c41909414cfe185835ea67b179c07b922ca5ab0d4496a4947928e252401353378c0e12bc99b51b3898a0d1482587a72365483e1a9920ea6770a3c29e8292a6730d44159511b84d6446a10cc291060a068c10c822e8893130c224533782264cb299ac2910a764a2a938d27106094cce9508232854b0d0c38282a4a6630cec1af532f80ca04fa996c46b20a94ae607b92b8a657133c0be53298c4e0ad2379c6f306bd09461a185b904a14c9e25583eca64b11640a95323899e04ec0be532183fe3e7a98fc6db26094c5e0aa86d8a3c3134482d420184023de48f08e9884034c5c0fd82011ed14c76186931b8202059a97dc1a325f54c6602e806104b13b4632d877521ca13442af8ed0a38347041b253179d0e07d474553158a1e14542df52e7864a06dc9735313898a0d1413582b326164afe3098123257d4c462f38290a61f157410b52bd882e187c2fb86ae8893103c224527d868a131495e92129a8b49f46a2530d873a3aa2972c34525c94c2e13582b0a3630c6c8d852f381224bca984ce9b1e36052c7a65307a0964b4a95ac31b25694c163d28666a6071e9c6b853019a8e080c6fb403983fe00e297fc05f027d4bf617c823ea1e312bc8784e639cc6080c6b352fb81ee0a3a97cc6e50f5e371a096c4c3068a35c409692bca5ef0a1418252f58f461ae46c752f38d7237e2978c67f1b4e1eaa977c325036e043c14752ed9eca053c76252eb84d6189c15952e980be0512973c03b047d4b9610e825920e602ec2da92dd24d94b8e0dc86eea273018489c52e180c207aa96fc03d05294b768249212a4ff0d5c93f52db8c4e1dd296cc4c11c654b5e1aa871ea5ab18b409d82b4a38712bc8e152d3898a437a968c3e30cd54b1613592b120ae197c96251b182ce461407b91b0a59f0b3c1628b2283db13441ac81eca59b09b4075828ea5970c3c33452c98c661a42963c30d06162752962c26b20ae) (ReplayFast.packedGroup 6 0x13c31e8e40809f374c0278e3d23464532497c49305ee197417e84991afa0e7c6bf82b31c0e15f449b88e1054218546f1892f0c92116a6bfc63d0c82396a6bece1b0c9238b26bac0591a8d1db6330865f06e24ef228fc55b042911460278764839f013c1b886610cbe19740cd851d0a3e1db46b981cf0c6a11446ba41cf839e37026bac04f039e36da6b9c14f1b751db632f865d0eda398431a84511c9d1db632f865d0756389470d875388a218d22e3c3a50a630eac70840e79c8238b41cf8d66818b356471a839f1c3501662e3912b00b237cc8c094cd073a464202cd4d72256171c102849309320164a65846529a2534c0628deb07320e746d68dd10eda0a7c22184ef0df2053423d87531b26186c21885d91c45031671e839d1c490166a6b912b0b8e08140f780e300c60dc401f86610602127417b865d0336037c06d8259011e009c0738059221214c202cc369074e36cc6ea8d751afe01643b68195006a021c06245319ba235cc6be8e21010e14c2a6bc5c70732535c6f990b388a642caa6bd12b0b8e535607194d3a9a60e841d38e10a9a738c41ce8e14a9a338d41ce8e1aa99b18fc72051918c7e38b22e3c5c72257082c6fb45c7a99a08140f785c6a21315842e445c78b8e373c3b68da92212381c150912b1bd637cc1da9190a21337cc8799181221237aaa66c205041607bc3b88df7299a373aa67cdff0b9e37baa66c5490ae214946f354cb8a8e15246e954c99c72387c1cf8d5aa98f14942918e22a98b0ff42c99280a98714941ce911c806f0a0c01b477d89561df421d42a985f20aa2a60c5b90ded52fe19c84bf21b552f618c8595250149fe32e927ea84f12fca1354bb897e4a02903c329094e481aa5cc1011af252de8408480a96b0c9438f92b30b8552be02f9168a03b52bc80e54b39d8a054479854ada95a4072a58c27f05023cdaa57cec5073e4022a56d00907364092a55c0ad07e152a60f88fa6a94f0c3c956503b8676130481d9330a94b1b4c6bc51cd897a47348fe54a3894610ca367c4bf09ba1b3c6e34489892e12242194f6d894610cc746c48f09e93a267b68e8903e23a327b6c1fd03ee3db2a50c0e301be0fc2a4fc06103d15276320863d1fb93e4e7c981fd1d894e0e00b9382a3830c7c8e0549b815e090aa4cc31d28de0d92a4bc407094a113c27a5495864619c2a49c127067a50ba82ac4a308ce41529d0c75f0da6413c6fc926901224e828a1cd79228605caa48ce0f22863592a47c30f0b2a47a499f548d8d3e480aa39c60128e54f062ea86b70ec54eee34993bb0eea16749e053fb8d3e4feaa45c3570d1551962ad838e8b1b16742c654578b46182433b47b18cb2086c3d88e328f3f47ec2f6879e82ef0d140bb540b868622629ead45707560e947da535f861a5192898c32d2815376e112913088370c9c6ed42ff84ea106a176c2ff0056163c176824494370d1450d408ba6be022a3cec5750f394b8e0ae93d48a6b14d4971480986862022924c1691479478e25e91e309b546a6303938d24921ea48d48438a863405ca1894899d420e9c75d453f862e05a20ddc1bb0a7d521e17382b4a90b1d5c4e55465862e5192a41c4bd097e12ec56b4e959f6e3a541cf8fbea9031b4c6c7547fa0da1d5aa3ec3391ac951ee0358776a8f31b4c6fc8091064a091417c8da6a08f369c6fc82f9208d427684e84dca8ef15a428e54579f760e7c7e14e93a02e3a84a2b8eba9d233a64748839d1d2551d618b8166a8e70ca433b51cda39a1eba8f1d1e30eb951c625e91fca8df0bc41738290a8db12f419d90daa8d7181c21d40ef81de0462a2dc19b28b551a625a8676a8cf0cec37b546586362e92a31c00f04da04349ae51c3864e470a854c415215145061379140a8c30eac7fb511b82b6446aa28d30128a1517e3228292a8bb369c3af5455861a05a280bd45520020e7c80b545b833e0902a2cd4551d42515e1ce8eaaa8ab0e941d58feea8a71d5c54054519bd6351c6fb944f1bcd4cc61879330a89f014471b5423864e4a7495b9422a89b163c015544b8a6a14dc148544986761bca305c3290c1619da44cc4bd113107ce7bb8f9d03e63a5aa23c4b107d9511619392b705260a440cd929ca8870d04a175435833650d235ec4bf0d7a05c2a20d119122150fe0548026a15309b485451ab8a7646aaa1ec4bf046a05c2a1dc33906bd50e63078290a3eb0c948fa543785ce1a42a1ac19d041950ce3698dfca863403c81083a51d6118be1a9862f27b9275e186830b061e275a84ed09d02e550be25f823502e5437632e826b21b950b617c82eb052d3e7ea168f9f04063a2aa16c1f703f23a62a15c06500ce4c2a942d065250a0c12a14c4bf09b91bce18786f32595509e26e909d02e9509619b90c3267e29b2a11c16d004e121c07a54219d2e054478a4445897611128e8c01523a142be3d3904b043a0d3c85746038bea180a82fcdfd20be4cfa9a1c35926854eee25693baa83f0cec19c8adaa41702642cb920aa83b0d046b245d38ba61eb2908c5390b5d4496908912507e14f8618d86d3209e37e4335809127c141a6719906921d5506e9c88720a833099c9f7541782f60ada9b5c5330a721932946d36b251950562999076a827074c87f87789fa73f4c1508f9aa82312bc21a540f8ba23f52768c35902b2197419790651da150361ac92db04c2)) (q (ReplayFast.packedGroup 6 0x149401790f50e4a012a0fdc5830b0e097a026c5010099073e08180ff1379065658681011365012e02583ad00ed039e0a88f2080b3429c1a7925a809f4f54748404986321654335403787fa339201ac037006a1d4c6f54035809200dc01a8e3901ce174471d4049809237dc02c80e70cc2013c73240e7806a0fdc073819480b3173c01a40499bee174401ac0490ea600d46fb404f8cba151201ac3791bde00d4330865d009e0e442a28d5e809f00dc0718d4c806b00d4024c0371bd500d61bc8def006a14841d883af03f60ebc2b68049009e0bdc17e820308a242d402c82b11b7a377458c82a3039d11462b485651bba114473443b186f2198432e85451ca50de61bc8dee872300fc03183b10ed90de62e58035806e37ac3a98df70cc219742a2803483f7177c6be4035833600d40fd86bf0a7637ea0fdcdcf03f6038c6a340359bce00d429280491bfe150c2b840358092013c3b990871bf649ec6b7803522060f640ca403786f2198432e83911a9e37dc01b80e7032a17446fd44638cc20c0417b865d0b7e17142b1825887db158c2e443eb83f2373a1c8cdff0b9a00dc07381951bf50de601b8dee832b198432d93e6806f37cc1f5839100920fb41dd8037032a359c2a390590ee243cc1bc4195806e0fb41dd81951cc50de62318e2c806f0fb41dd83eb006e18fc7128379289e358a1f6c3eb006e0fdc024804f0cb619741f684ed091618fc1bcc20303f2358c1bc8de089172cfc5a08b3d097a135c3ae875f0f4e413c33f867b05a6172c33543ed87d606541f681f91cc60de46f143ed87d60e4471685230a8e01242b8877121e6118c0718d66872300dc1c883ed1c05118e2a38e2e87db00dc322863b1cd50e4672b8e550c6e396a1bcc04f091500de02486610cba0e4470583ed006e386c7108645298e4e142c0403787da118c7058391032a0fdc024804f01c600dc2a684ed0cba196c98094c316822cfc59e8773097a421c37b82d3298a0de201bc5250092196c32e8e531abe13b432282030a821a8c7338ddd006e36cc6bf43ed88c60e44309819506fe0124027849305ee0bf424c8e4f1cba15ac1f68dbb08ca0ad4645456b8c260bdc17e8d5b1b26376415981f721dd118e70583910c26065402782f70cb6197417e856b09da19141dd86a308ee0d742318e5d1cbe356c6c98dd9056607dc2a482a10df22c9458f870b0bda0b42231c56b1c1611dc32e865b09da1a8c1dd8645072219842318037270a388201bc6610cba4e140248e671abe176401b8d97008a053c6de818921cd118e705856b0c8a531c23883bb0722012423185c70a8237722e3c65d0b8916062a08dd088c70bf417b861305660c042a08d43029e369423182588ad70e440ca8e4f1c36394c2a6c5250092198432e8541270a375a2a0c05b0ec90fb601f83bb0f190e467058df307d6184c2da819506fe0e442b585010c8a531c1f685cb1bf50fb60ca8049009e198432d85ab07da122e01f83bb22e50fb61ec9301223a1dcc84383799a8e0de46f343eb832a37da1c8cdf30722013c0cd865f0cc2147400983eb032a0dfca2883bb01090e460ca853b1bf6172c6fb4195809e198432f848b033614dc1c8805107da0ee420281950ae614741f5802100264eb48d485411caa190c72d45418cba19842df8e530336197c28e854d06d6012432d85410b6e0e0c4b489590f661cbc2f585e88ab3116c4ae454983ee45322a0c65b0cba25544c985931ca10fb606e83ec8a7b16e467943ed81c235bc027853722aa01242bf90d10a8237fc6e78d7b010e0934393439181c6359c3248d58832b198432d85aa81cf013c24e848b07de49ec1f64049832a012406283910c92039a1c8c391032a0124a6444ff8b8e13fc6a64531a1fa35441d28e30872306541c883a509ff0e746a54391809206542988d4c832b01246f581950092038ca69805f00c2017400d86610cbe066c1c885370a3a13fc6d4849305ee0c0412c865d0b8a05f417e84991bee35ec6e78dff0ab20aec23286ca89ff0e846f743919c3e0e6c724419587320652153ce1b1c6a0e6c72240499bce0dc43308301093a197c181849305ee122c17e819b07220eac02486bf0bc214742b084ff00da01a40318d410576098c69e8d431ac6357c153824d17d913fe1c883ab0732351c0cac04f231101261c883ab073214f429d85010a4a0da417b82fd2222462c024806d00de018c6a08d431ab235746b08d3d0a9235f46af8581049a06546b182b10de106560ca85d9054e13fc37e81d08edb013c0424391809e1d4c1c88d5b0732018c8c44753833614dc3b643918752392472783911ae51bc632f865d0aca1d4a02cd08524b21dba027c0591bd6066c02786bf0a7615a41038df71bf6198432e85cb0b7e37fa35fc6610cbe0dc4a3b405980b2351c1bf804f040e016437894c9009e081c378805106fe387c0178d750d7e43cc6c991671cb935d602782071ae9364e330865d27091bc602881ef1c6e1bc26bfc41f1afd1bc66e98e2302a2053c70d8d931b5a10c43784dd3874a151c02881ef208536ce1d28547210e1dcc82c4d7f8a4a0eac8a44d7d8cc20c0417b865d0ac2469412c85c8809f016402782149aeb01640f794c900ed013e2ba804e925f13cc722404f833614dc3b68d7500b2198432f851d125e3844017804f018a1924720404f83de) (q (ReplayFast.packedGroup 6 0x10cc24284ad0b563af42e3949d08b51ac6321901c8b8f25142c989828847133421144eb86e203142e385d106e60dd427545d186e217447508eab07363ac22e8c3710ba20e8c1d48fee8ba30dc47fb839f201d171e1b88e011aa9146625f833d2139124e39e8de888bb098434d82c50fad0f76252924080670f7401982a789260dc41b98375054e1c9427884e109ce0e6c71f8e4109410a9e1b882a70a321bc422e42a786e20a9c1fb86ca8a330dc41b983750ba252b4275c4e909c61282249c37106e60dd424983f70a3252b427584e5054e1174250451989e213842738e2d1c52416a1bed46f218900ce1ee884d00660df41d3839b06e23f1c3248fc286fb21341ee8033073601d61b88fc08067213403a872f00663f2439783dd06e20df406f84ed1d6614641cf86491d71146639783710c924052276c3ab26190df639783dd004a006c009802106fa0ddc4a383f10b1e1afa1bec72f00ea0f7428a850f0a0e0dc428c85c706fa1b6c3d292690eae163c1f2887f1dc60e7c1ce82431cda082c772437d8e5e171c03a85150a1e141c28c8d791bfa03dc43f8e0f10ba2332019c1ef07ba0dc426f875f0da6413c2768d791bf2461493480310a5a0df439586b100663dd47df8e95073a082c7e5484d909a1cbc7db484d86e23ed47de83dd0e5e0e841d18161004a004c1b9884d1d46037c4b183f912760fbc255895902320404791484d8c923ee203ac3dd0732006c00980850e5e0f7403a8371109a3ac474f8eb91d520e7443b484d86e221341cd83a71d563abc3248eac909b0dc47538ea11d3a0e843248ea280eb1cbc1ee837110ae01d43af84df07520e8c1d68ff51fde19247f8407587ba1b4c82788e11bf249a4048858f07e201d4426485787ba01d442b48e187ba0dc42b884ed1ffe3fb41d28ff710ef1924759472f8e5e038c1ee83990a1e141c1b8857f009d217619281ad20ba0be414745458a8a35e23b2c26b064a47da397c72f0eca25cc28a850f0a0e146442e8d790db61e948c292690bce163c43b88cd0dd61c8443f48779af21b6c3d291850bce0c6c0b080250036004c1ba802104ee045c21d84ab21d6251a42ec72f0eca25cc42e860701fe233242ec0f70a2a143c28380250036004c28c8375004210ec255894701fe233414a81ad10fe1dcea3f8dfc8ee30c7c9ef476587ba0e6420587650ebe413c934858f0e5e0384369804906e60fcc25588771c1e230c3b6d04f24d2163ca3c476587ee137a3a9c75f09bd1cbe1fb89630e4f156426f45eb8e2a49a21eec3dd12c6122e24585eb0e4b13bc27884e109ce392c726905a8bd7122c49584090e4e1b2c39285eb20491c9e24584e909d64092392ce430de313cc72c46cb925e396a35fd2f524d117ae272905a8a9b1b7c18e854384d6369a23fc5e701a5108e1b8837524a90f76245892b08fe0f74211892b0ebe1b4c8278df924d202442c784b7880a0fc21eec3dd096e1d7c276c6d3209e37e41f29268896f122c495847f89ba12e425b44238916137c1ee892b0ebe150c2a6894087bb122c249892b09da0f742a6875f0bd6258a1eec3dd0846122c249847f12e517ae25b84dc8b9312ac9c643dd87ba1014495442389da122c4958423096e13742acd4810ebd13b624584b9084613743af86d31b1e0dcc25c848b090a108c26e875f209e49a42c786d31bf202441f9892b0a9a11fe23f89408847122c249896287bb122c249896309163ffc495842307ba13b424284b72742137225bc37106ea12ec25e895d0bd625b2211c48b12560dc41ba84770a9a0f043af863d09ba12e425d855887bb122c7098e15092605840aa86630cae12dc82d84b909ba1d743af86d3209e35e46fc918524d217241ee870f084625622a6c4770a9917ae238925488ff0c6ca6290eb0b2611fc38a44938bd613cc27484928bd73ffc70a8e130ba1178639d83e68a4713c47ff448b92560c6c24585230bc211c423c8477130225cc207931b020217a636a87430851178624585e10ae217a22f0c48b0bc217a63af84710b0117861fb86d31bf2024482792690b1e0fc42458d8f0bd5148e495848b07be0fdc29185e10b8e17a43af904f24d21b4c6fc80910b1e0fc42f5c477128117a62c0846912b1178624583f708e617a44a045c792e6252425584ec8a470f7c495848b07ee0c6c28a850f0a0e14642a1875f0a4611c42c089490bc24c6a2c0c58109b5148e23c848b8b8e0fdc24585230bd31294276452382c20094009852302320c6c2f486db0f4a43ac4a081011e2917a66c7895889170fdc33185150a0e009400d80130042122c2d5894707be164c801448b8a2a143c2838519091625cc6c785e18db61e9493487210b1e461c43f45d189ca13ac82d45c787ee171c26d875f0da6413c2a685711bf249a4048858f07e217266c789408b8f12e41ba83710b02116c25e83f70786020c312862d10ba0b1c47e4581897625722b8c31b0da6413c9688df88ad70ff449d454d8da6413c8998d7887bf0f841ef92b48a8b41b493445438da6413c6bc84252309148e1ba84a30a4610d42a0c5e701ee034a291c3752945148632e84c920b513b61b9924107de163c24cc0912569124e7148e2d09c6416a245c37306ea12ac219932707de179c2c78091263d114640e90df11c10df6212837c87633f6c2218f448723038c7e44379875a) (ReplayFast.packedGroup 6 0x134426a8371004a006c2168693095a503423d817d01ba2382216c1ab0846260422e81ab130216043af904f0da613440ad865d0dd21fe43f582c523f61f4437a87cb085a1e1222ec5810ebe413c25587510fc510b6322801b004a05141b986d3209e117421684ab0fc600cc18688d302d2253c135809905260c9444147e38ff21f8c2e4c30f21d5117636986e90fcd108e0d5835909a20dc41ba84230c4a11ac130847108ca1a4c09d85c9079e0ffc26f875f0da61ba422e87d08dd31ba481c45c982fe06ae6c981ab0a2a143c012801b06a6189c2e482610d1605042e1922710a20b3445f43f3915e20e44078033062a1ee4a6283f3104517260d588f70d26172441488af92d223a4496830f062a22ba496cd4d07e653144a2890291d300cc3f343f386e602b425983f307de163c1fb92808b931a4c3138353035623dc32e84d5099a108c23584710d2219240c88d4109aa1454287801b002635342e1856b0816136c3af904f0b92356404280db28251726459893523f624b20d5c8f709aa06ac1938190835723dc6cb88e90cba14542878507004a006c009802106a6189c3c290c504d60504211846b0c8a0a4c14881ab1db2172486e4d9791ee365c1a988e89b5341348614d97804a006c13081410f0a364e47b88e89aff4d140c848e992120b1447448f7869a1a6c645818911ee1f9a6bec405078523de34d834d06ca0c8c012801b04c205046b9803311ed35ee34d8d75869a322a6b9c34d0c4e0ad41748d629acf0c3ca5f4d638d3644f26b0d2bf0e31260e195898291471f1401988a29abf439431f91c49ab30dc46ac8eb3073a35761d28e9e9ab7192432087749ab30dc47f684ed2021355e1ae8190928b0ce44a28d55825250ba6a9d4330ebd26060ad89809aa3420498d4d4f8da64c6a469c033207203fc46948cd8226233245cc35904c1218e45c88631bfa1f2a672cce50f71353625f882891ef23dc16088d29a9713646a1d0811c1d35060ac84b320b534f61a6836499cb00cc41c4c8b863a0d92586c31f06c9261e300869f1be9260e0559062930319748f04977a73a476c2154973815a0fba4a4c6132329251e05691c2928309ac3d9492f84363c2a470c0db078923361ba84af28d521fe25980ad02d921de1ba941090bb0cbc0b6485786ae41ca426c1c10529206618e91ee8fbb12c48af47b38c021e2619482928f0b09ac1a993288f070dcc2d480af20f91d6632d8159096a416a1f2cfff07ca3b9a3a8c4ad0d7d1cbe135872b868e0ac2385c1ad05291be684084de8deb009400981190fce3c6c378c10112b11bb619d948e8dd300cc080897682e302ec0b846cb8fce1afe01989688d630d0c8f142a7854e11cc1e7461992ee00cc3f545ef867622622e8c1230c2611822e4c1ad03a6089a2a8c35325d5110609190368387082c0e140c580360dcc1ba84410cb6129c062869d240e13ac29084a1098e063c0c585510a920d143f3895d292222fa2a8c987107e1ffc49188d9067252422a4c80f05962062296c345292113ae24a927309e90316253865b06e60dd406244cb894e132434a84f4891705642548520888300b44b4848b03161f9a212c0af07dd1086263845a879f24d401987dc818b056c06243b18b261654436436787623f02168cfc51ee608b476f40898066247203ac34921f500b603a802d0111039e06d8efa818b132c250402d81c600b2044cfc907363ee2016c3990a1e141c1b88089202e15fc1b88089202e0f3c321863d018a19e4073820703de108c016842481cf02241b882d1203640647d685d90a920a842a980e685a30e7c80390051f5615442ec85490542039e9f186f8805b039c33c8089004a006c94782d1073e401c8028f830aa2176401691990dd21e2430b861908860a6c0a28f5085a3039c13b837101123804012801b00263fbc80d90191f1600bc29685d923321bb43c285f1083e046419390dd028a053c21040c586e2022480b83cf0c7a190c0f784eb004a006c00980c5005e0e7c80d90190a5a17641b38fad040e3e2c8cc828108821bb4331870b0f0a1a8c8b585f106ba3c9c20f82d10232053c14d85c908410d9e1b890190bb2152415081510dea1be479387830e16039c13b85ef05a2198c1ae86a281cf0094009837506cd03161b88089202e18f43218e01018a009400d801306ea3fbc803900501ce3e0c7c68fab0eb2054421f84431e423d440a2814106a243141b3c3670239039e1b88089202e18f48038643200a176427580250036004c01691990a5e0a0422086ed0cc61c2c3c286a30be20d7420f82d1029e039c14d8f51023217260c0813e8b8f45ec2144441805a466429782810dda1e142f74425811205441b880e7073e3c9a210c08906e23d5c1cf8f50879f0dc480e41778bfe05da1b3c433095e045a044c371011251643588eba811302241b385c912b10d9e1cc85d109d6102a0bbc375280902261b8901d1d823a84212837128b23aec0448eab0ba20fdc275863d1d86110c220896309ae4c943b0408992ba171c28783710ba20fdc7608eab1aa6355c75084eb0a2a0dd435f83d90d963b0c22d84610972133426781230b7e3afc4b189590bb21544296842112da0d9c2db84d70f6620a43a8875d20961c3c0bb8089079d1b2e1b89459293a3aea35fc3990815171e283837128b23aec28a83750b92))))) (q (q (q (ReplayFast.packedGroup 6 0x122c016801300420644062801b054d00b6040801308d6004c01080c5032221dc089802d1206248a016c3dd004203140c889631a9a0204155801310ee044c0628963005a0dc41f9875d03560b2c45941ab835615aa1f9d04b0f4e40dc2e891fc87bb00840628191002621dc0898548810320a44ae84c30102004c1ee847512c50f762618013004213540c884d30eb223341f940818026008406289630322134c43b875902260fca012c30d1aa1004e1ee8013004a031427884e709c2148417a868e804b143c009401b87ba02044574013804a004c00d80c5031613c427384e10232113437887e6889b367c6ce905a8037006c155437386aa46ea00dc96d0676218c01086bd03221d644b185811ad61d743b4904b0f4e1aec8fe86131c66134c3e286e908e2006c3c1933f10e5006e0108191096a196c1b98159089a258c495840b065e12d492985150a0e009400d80131faa191433b85af015608740b6823f023a06b48c780851ab2114235ec96302fe1ffc25e86bd09b51ffe0bf87ff107240e4369803921f1218e155886302fe1b2a431c9630b0225a44148339061e43623e2c5810f8a030a425c30f224500ce0198161004200940098375122a248c48e865b095a10ec07b81171ae2059c96c88dd062e223c82b8868907304044be480989921a223dcc0df07dd1ba61b891fd0c261184091903710511af63af86d30fce4c744ac456b8ad613720d5c40503550aae48480218312218c0c78963030a23842c084dd0eba1e9c01087b9055600cc37488391c66286c45142ab830a196c4148863031e258c0c288e10b0213743ae87a705561f14719896c8557218c0c78963030a23842c084dd0ebe1b4c3ae904b00420c7c1ee8349222608743548a1b01761af40ba90df1c1e048c16988fd11b2059c8ca82ab0296036c42547c58f4e22a444d88088f73218c0c78963030a23842c084dd0eba1e9c01087ff0f7238cc50d87c490c700840c789630ad606243c186ca90470d1491b8d648ff30d1c8ca47eb897a38ca3e0c34329811afe77a93f91fd51aa61a490728c3302ac11f44d9824e146222ec0f702cd022634b86a88043117401093fb0d7d00860c4818f12c6008404487fe8043063c4b1818908ba1f0401083f7097a52f49fd87f888bb063c4b18089031e258c0c4802107ee208c01c845d0c321fac258869f1a961f2c461445d831e258c0c4802107ee00e426c875f0da61f9c22e931a9047063c4b1802107ee1be428a85070b5e063c4b1818900420fdc3f380331c1e218c44188058d3e1cb23d8c3451ac91e3e7bc81fd1d3114f63c781f1264110b61a187b087cb0c8c9e443cf869a1a2a010c873004206ac01083cf031e258c04881850fce353418b923902d10f3e1b983ef085a0fc21d8c317263500e625e896c8043063c4b180211256145428385af1f9a00e42c783dd222d00e62c78021031e258c1d8832301121a7c9ca93c9292a0d2c32383cf005a14f444940218a0e0dc4009894f07ca0f140108f7501060702010c5150a0e16bc4a7803900421a7c01cc37107ca0f0428a85070b5e253c1d8882320263fec8138645007240b21f2c5150a0e16bc4a7880507ca0ec481143e5929e20141b883c31be23dd428a85070b5e1a7c010c0130042482481780b907ca21b477348238a2a141c2d78888900b208c0c4880490470efc28a85070b5e253c4118889876240ba411c01b00420c8c4a28365030a0d2406a4805877e253c0c78963128a061405d84df0eba1d7c82586d310461a5c40287ff12aa37f444448238a2a141c2d783b119ca3ad40a7943c900b49b441187b91bfa20124a7c18f0ad6258a4a2c013004203940c480b89277036412f4039850200e2359c6b30cd521b6116886c907f0c0441f493787420eb474e489b8b72226a49ac40f02061e7a496c0cf249d202690988090d0124ae49d83f91255249625a85ff023a05b2486c31d2279240e16588d891d30cfc37b48d38df2383a441c94f13261fe444184bd11a51dae75388e91d5d1c963b5921287bb0dcc98a872507ee0f744b1890d124a12c4a23898107de16a404880ad1a9a240c3f349258d7e243439283f703561f9a486c3dd12c615ac392490389b61d7c369816908bb0c5c43941ab86e606aa1eec72507ee4c5422e84a507ba5134290445d88ba11e4392892b07f624ea47bc339267d23a61ce8ec891c3063c287442d8a2a141c21685ae91a7354c26b43b18762220c2cb894e8917122c28748bf815605b2392d3150e4a143a457c4a70a411c96392845c90a34f0426f483f806a090240ec3491619203e1a291e28fc73ffc80a839d20551f5e91a92328fa303dc04881648f970ca49024751862e482a37ac697064634f2374c99300661ffa2c0c4bd097e20fa287c08912c51176062896301124c52216c4b10b590f3e0628963005a24dc40e8925068a0ff437b41ab896625ca044c1ab030a06ac1ac83cf085a24541308693011205fc3f3442d83560f3c4c0835909a2009400d801302fe1f5c0448693254212c4256940d11ba240c486811902fa04ac1fe810101ba3c02211c1511e050f3e216802d084606ac1ac84d10a2a143c1b88025003611742e190e5238a1a4c313863d028a05f40bf80db01ba0f141e7445d8356009400d80cf0d8e05fca0686930d9510b60d5817f0356356c211898106b2) (ReplayFast.packedGroup 6 0x874142804f02b60bec176828f0526066c0d683850556190c98c8d45031e2d4452894931639013e03380af12120d2410e8387207e06e403392a30086022c35085b5009e415c0c286fb07fa324455b92dd1a111bee10e890900ce0d2418e906525460a1406f80d901c2145412c806b09351aa625f94c48937126c73f81511e01126e0a6814f1ce90e1e0338349043a0c749178285047a0a5429c80d900c3097c0148258809f0d2418e83650d3e019c1a489090e3e0c7483292a3043a0d9424d903f0df606e4021808b009e455432480df01c214541c383c2809f0874033890906924a8c18e9065009e037c0708515070e0f12027c06701b206141a4821d1212415c38f806709361bec81f81b92546010c04586a1031e09648ce806100de06240278cfd19fe2ad49d38a208937019c057828500ce08f414a8539069216ac06c81fa80cf242482b83490e3e087418e905d047e06dc033875901924672033c31d043a0d249178067019a224a033d11300ce1aa2142c21d12120c741a482850eb60bb4182438780d201bc12c42858692087448e903f063a24241428305070a4c640d6828d091a126ca2d82ab00824a8c0b580d9031e038412c8119086642140ad8349063a0d9423b8649070e35144a2491d81c224242c7802b20ae08f41a4821d123a140429980d904b2248c49592e1210a0f1c3c7818f030a50c44a2cb19149a524c59e492b923a14cc4954923843a0d2418e891d0b4e036412c85330a0224242c7802b20ae0104951808b06ca08f42da89231257037c7c3492389e24b8484283c50f1e013c59a8b3d07fa21423c7c78f03fe080c743491d869224242c7802b043a0c7491780412546022c2c183eb01b201d248ac20f0a7a2102484c349063a0d9417e8035052219146f94903a926272247ec26b0556197c01a883f0b020a42470c4bf1a95237632b86aa91b30cdc82f48cd8da64c72461c561081242c22c6c2250b1922ce6ad8214824304843464419883204cc22f48af803a005c3ce48a981224172451c30f23d20d7a059c32f096a0444059442ba2f610aa449c21d1125226e10e90991127096483181ab047d223e369904f2769222607b94a4910712d49048df51072484243bc10712ed11260948448847708e411d830490e70a8c14f8fa490db3d2c1508f408ad719cc242848d0d1a4194156450d8a1609ac28685010ad521a68d583f090c7165439087a10f461c0c35c9389257235e241cc32d27da44c4844859f05ed04862af90890b060482414c6271ad91ffe2c1856105ed1f9e187943a8f8b40cc1508fb08493131c124401380264eea3cec01328891e0e00991f48c17004c305475980264ada378c01328451ba600992848d97004c94e46038026180a361c0132699176e00985da8d7b004c9ab46b3802646fa068c01301a11a86009927e8d1f004c886468980264a42318c0132589174600986308117004c04542ad80260ab21c2c013070900a600980288b03004c361456b802643322a4c0131f2114c600992448a3b004c84d4515802647ca27fc0130f390fb6009910e87d7004c88241218026048217bc0130a39009e0098026842713343128688838700fc0e1405d8426017428a82f701b6351c1d68dee85ef0374109c05d0a2a0fb41f58df30ada382c01a82f705fa18fc32282b3041e084c6e7803505fa0bbc14884ff16060b2c58b421386020bdc12c80350ada083c17e82ef05220acc1f586a1042613fc6e28ddf05022c441ff853089ff0a847034213806a0bf417782910a0e2c0a02ec3ed0a2a15b401a820f0a2a0fb41f58df31c1613fc32e851507da0fac5a0865b167e37cc705803505de0bdc17e84bd09b61d743af87a7209e017430982b3163235c459d864508d60a442a4405d8cba14541f683eb168212f426d875d0f4e017418082f7281619ec9df8af480bb197428a83ed07d615b401a805d04262d0432d8b3f1be6382c18082ef01b208fc571848b0632163c23184ff89e22cf2231c4bd0d65017628a83ed07d637cc2b68e0b006a0bbc17e805d041e45a41478b070c8a0a0a1f6c5150ada00d41f68217260213fc59b43ed8a2a0fb407194ce87db118c1f644ff89fe14542ef94d487db198432e83ec89ff14542ef84fe8a6319745788b150f822c42231c56b0a621dfc23145318ad614542ef856d06020bdc12f80db260203742988b368ad714542b6803506020bdc10b925d0026197c330819d03ae147432e906e81d703ac8bb4549960e47ec59c45218a4216542c98b7c8a43317c2cb8b868a2b37dc70586491be5143e32182908a0f00d46e482811c050a0e01a85071b960a0c6c445078502366a269c5330b59122e01a8dc91ade08b46fd445180c208248b4444d8aba082497043f381be08fa1eecd270b72306a1bac41108ce10ca1b8c10102c90aae009834f043a09ac82b92a302be0bb49c5802728564eca153c2f905d60a3a118c1a50461073e009809f287d06560e781948357004c29d802882ef004c1c28000818b003c896403787fe00da040c0130c5e46fa01cc339285d00ce07b90388043184c70e401b9e7e1d7a009c01b02fe1f9c00d818712c6143c01c923f0036061c4b1817f00260084287803902b60dd436581770bfe11ac21d84db01ee1d7c3699039006500b606783552131008600d817f002612b4365401b805a)) (q (ReplayFast.packedGroup 6 0x4400f81f505ce19cc25880b900464fec08f8349068e0d341a58333091a09f446a88f9107622944a887fb12f20c441338157043646f404c81070da235a4386427d8046004408f827d101622ac45a87c701320c8429f427d8cb20c4413e881f1056204440387b5237a099c10d931684fb0c4432c815704fa1fa444e88eb127a086c36c427d82ae0c4432c819b0a1e223447187cd043646f404c81070da209f4766450f8a0e1f0c44a810701323b3a283c26702ae19649f786df25a512360fa8347069a0d2c44288611006219443a87bd273a0c8698386d083eb123419082ef0cb6145c28483650b5a141c0fa9305070a21642ca8dfa8a0f145c284865b0b5a01740ce81a10c8618f42be82b30a1e196c28386fb1bf5143e4308841057e2192246c32105de06840cd848d0a1e0d92246d305064207d4177865b0342066c42c818905220a3c2a087ba83eb06740cd8df71b9207d46e74321833e06841908323060a1234015858f29190c86190886e870f1a042e684dc870b06740cd891486430e1419083868ccf16542cb894a870f067c00c81a124de0c12190c363070a0c8406f838689d7165447943879dc2066c1168f80870b0e1c18e9435070a13aa1c3c365033e06841b1838706090c86015832120c9146e067825886430c741908385859a06141c282c711550c8628d84eb06420c7418385170a120d8c982872b0bce06342be85ad10ee199c3f888550fb1199e982857d0fa64e44333475ba72249a2395d3050e56145c284818d0afa16b43ad8877919622c442ac0e307fe40ba3e9c989126606141ff88e110691d6e00880230336045c07f87439e660a04786472b8fea020c0c2818f0fb21ed43f883ff2975146e0ce819b041a13ae19087bb063a21140c2818f1002215470784bf0da2412c86f8385108d11fe07f87e8886b067400c80230342050499c8144870b067400c802303420d1c1c2819d03421caa20ec6991171103619c833b10750f360ce81a106a204ec31682ba831b06340c7818b0fa603fc45d418d8316063c3e9818b031e061c1e680230022045c0c6840d0596246448588151af2128c368904b083a1a64069891f0bce0d1499694911221107623a841d0eb624444148d65068a247a20ec4a3082210d2206c18d118222b440588cf094635e4368904b28fa231423f932c879b06340ce83cd0d321f4c20688ad1016233c46a8339098a450c14f8123025222ac86588c4881b4f3417d43cd8046004408b88bb031a0f342f682fa879b142428d818d083e184479b418d831a11d42378479081a13ac00c8511072a004428d8023083a0474253865b0336062c27084ef031e061c0a0866f086e037c06d80c1000212841e687d302aa1d0c46288ad1016103c98e84c302521b446c1870e8e874e7436a82cb05021d0c91689108fa71f4c3e3466f8202040c3e344eb9162063c16588fe886f10dc2758f2507523c72275c39f07463c7a21bce731ce20e6c73a440d831a11d427588c0831b062c0c680110046045c4a7843712aa1034275c18f0596242a206c69d094e0064275865b0a2e007c0c78959098e13d433784070bce0f5c206887692b3041c0b78019004605047818129059624424aac955031910de34e84a7086d25560c787d385961f4a4a7c94f031910de2ff84370cde3a324a7c1870596063c40a4945880613d23add44111b506360c6818b033a0684491862d05664b543ad880a924722ac14e8323053d1d6e34e818d03160b9c19989550da2412c4a7819d1052432c46a8123271d063649188c1033a006401188c5030e202c4a2875b031a0ccc0a0829f0892480445549458f8e248c460869d101625144aa86d12096446445588290f6223524aac7c71246230432d819f03420e1c182931d115a0d1c4a7c29d115525161738307064622b419c89451a9e1b7a4a2c4c3033a068488c8173258222aa491c011004648c408b89228cdf1a7425385170a1219bc8f384070b5d24ae2ff932c924717fc23a8438923b13349e2429d8046242400c829d027e061414fc2c1058a22b214ec0230022242408b8387033a067c0d0829d053e0c1416082c5115a0d2c40581271dfd0a7e6c6829f1b090a76160838712120a7448e82a1053e144428d87c7058a040445688c10696248c832846b0cba18d46e0491d833a067c0d082c1058a05344568da506960c1214ec14d12120e1c0ce819f0342066c14e8da51e720c1413f833310161f1c0808f43123a230214ec2c1053a24241c3880b0f8e0b1408088ad11822474491c19f034236dc18283611ec924762358475118a35544654387833a004400c802302b605644848117070e04fc48e892310161f1c0938da31b020a840a881011b7e34fc6da88c12302038c32084771b5e36c46dc83a11161248e011801902b60e1c09f819d0336248c13f8da1053e370a491cd8b053e360248ec023070e00440ac8909022e0bd40cd87cd115603fc6c382cb0502236c6cc8d950c8a0d921c3c2f502b6067400c802303420e1a484c011004606840cd8291051e181c08c475b82b2196c19790648df716544674527897e1314695438785620e169ff82b285f7233c165891881630b9c15840a1869e087412f815906560c141388273112602840588026850b156c8ba408b83a64312033c15d02be009c293924a809f24241a4831d06ca) (ReplayFast.packedGroup 6 0xf8c172926887c71e648258481118a0f34405814d206d0b9624088c5276a0f34255880b07c60b9214fc35d053d0f8e1f19428881b143c20684350596233a21ac2cb118209f481c94b90da623143af82c509b622ac25f83cd1015103614e850f1312232c9e68970853b0a7423789650a1e0a740c6890905ce0c942eb818d03361a643378435066a10341e688f88baf0634263819b04c219bc2eb84a5080e13d21c2c5e70709175e4a88773110910d60cd866f0ccd0ac634c8260853b0ac434c84c9241e061c2eb818d12120c9421a835d291e0a722ebc2b10d320ac441482c511e50ac60c68909064a0ac4167801f10b10ac6158818d12120c94287801f059e061c16288010bae211a337d4492662179c38c888905290ac60c6890905ce067400c802303420b1415888f88ccf523c33381a103360a442a0828e8baf131419d830d033a068498985d705ce184c97845d7833a06840cd85d68ccf0c9444245d7856e0acc09182e702e60a3c36f80f727310ac61588187028117369f481728a1f143c16587c68a1f1fd40ce81a1058a24243e682e705661544309862d0ff640ec3f645078c924c12275c643260912363698e0e88ff12fc86f42d182b60b42221cec51eca052c798443586720cd44084391898e119c27a438581ee415217dc24d1f350b963ef8e0f11690b4632e835920c909f6337847f118107d625a885c803f4c142be81f50c92190c31e9435033a006401180e301b6007c13e813f05a2061c7e982e507fe249a172c0b9058a245a13ed30503ea18f42be8643286a038c0ce81a103360acca37818d04fa249c1ff895e84fb066c7ba827d1fa10b4600c8023027e237c0c388f107fe0e4200fc0b9033a00440cf80190342066c00f82b704ce236c432829f0f3a0a44a3787cd06520964479888d0436218a0fad305286a15f40fa80db01c602e428b8509033a004401181a103360b442d685af1bea12c433987cb05ce0a7c08b82b30c5a0304a0488ba85a34c14a1a857d03ea038c06f80b9033a004400c80230336007c1728641070a123414f879d052a1cb408c846b07e210d4398866704ce3d1c1688fe5088623ba14fc29f05f512369828641033a004401181a103360acc15b82e706a251bc21a8671031a2ed40c8811d10fe22ec33394091ef50e160ce81a10336219c14e82cb056651bc43042e5a60a50d42be81f5293a193a13ec281117507d607180df0172145c284819d0342191c31c81f504fa242430082e70b5a0acc1f8829d0cce3f6214ec867058a219213ec5e70032000405c819d034206340c88775070a196c14e82e70566248c14f827c853b145c28893d70b82008c0088117033e06840cd830506a20a74455888d11f216e417243858a2e14449eb85c1017214242d68331091a217c1c28884891b0064000819f0342122c14f830506a20bea0fac0e301be02e40ce8019004606840c5817f03ea0b9c19382b3027e099c17dc8ab04fb0b2c46d41f58172145c284827d091a16b417d83f103e91236008802312490bee05c85170a1216b41f8866710ee0bec18a82cb122e2054354890084fb02e428b85090c0216b41f8827d03e90d2e25f82bf8632531213ec6671fcd07d64338803110221f4435830f0d5102e60fa834705ce02e40c4829c84cf21cc43640b983ea0b9c05c81a103360d1c4328291069222341a688f90a2e1444284860109d5047e0ce819b29523e0205cc27d03ea0d241a6850f023e221442f80b91081047e287827d03ea0d241a6811f11aa2294246885a823f143c13e81f50692047c44582bf1085047e28782670173072405c819d1f4e047c7d142678a1e09f40fa834b1002141c422411f8a1e09f408f80b903ea0d241a6834b0666145c288819d0336190c2e0853d04ce2002287c27d017207d41a3819d033621944558847034a3e047bf86430a7909f608f866303ea0d241a3834d0a2e1444284827d10ca23e444684eb8b8213ac2d68fe086430c642ca83ff250109f61908157023e02e40fa8349068e0d3419985170a2206342e093050ada15f413e826710be227c287889084fb235413e888484cf145c28486630b5a055c262838504ce1bec7f0426784ce17321c2c3850b723fac3218fe88b9b195c9f787ab1c65141e0fa83330a0d0c860fa834706960c84405450f87fe16542eb411f83ea0d2c08f880b06960d1c190c2c11021047e08f8320891b06740cd81c9034a3da2190c1f5069a23541a382c111f1047e0fa811f06921b6208fc11f0da619640ab81f5068e0ccc190848d11025064467448da7f60624369865902ae07d4199848d0a1e5064460450f8a0e0ec43e3432191e622ac9fd88eb273a06243e6411f833a07d426287ab06661b7c08f817485cb3df413f8f16823f02ec199868106c2173205cc1f506920d1c1a6834b066602e408f8881131e233c41a88f30a0e228208fc11f03ea0d241a3834d0666195c1908157097e143c46a888511f2229418a821b04ce0b9436f90de8a1f07d41a4850f0db3222c1a3834905822232287c11f064212fc2878e328b9b16d435f450f864207d41a387af0dca143c96988aa8a1f1eac36981f5068e41240c48e0f0f990c860fa834b104909f618c865711f22294133804904361e6a08fc18d03ea0d241a3834d06960ccc43e898b106223c444f8507119502e62f3869f1bea))) (q (q (ReplayFast.packedGroup 6 0x12242c7849921c5120e3e484a9090611e420484cb10551f2624184790f921f5620484ca8f930ce420484a90906129c23c87c91aca261426387cf8d3a13d23e4c4a903161ff424186df0da64c744bd869d0eaa235c07f90388e971aec47b44a988f2120c2548409094e13d4263818f03161f2c3a587d505961f223a5c4c5068a19640ab836f06da1c3c42a86d10252383c46344a98d3a120e204848312ce256c261815706de0db446e874a8907200c23c84c709ea12a42438391098e259c32b847902ae0dbc1b6885d10721c3c24186d10dce437c3e7862d08be048c9bb897b1b1e1ff23e7c7cf1b1e23b242ec80321c2175c42cc907058a239a42ac15706de0db424186e702e5200e4b386991072063c34c885510b2062c3fe81571005216e04193d090b321540c587d490ab195c0ab836f06da0c6c38786ab0da21e6436f8d791c1e19a486f85e710aa05349bb81730672248242ac0f7029a4ddc46b881911f51d2e3a587de909f163c83d4847894a2512421c33909fa13ec3d586df1b8e455c0b94839898a25aa415c18f1241202e2c992689013164c2f548038cae0dbc1b684830d764cc23ffc4c90d3213d23efc36f06d604a4223479f863a441a0a3c3290c02051a3c4c16b27ee0472378c18d23291bbe2f3904f25951b2e2ae801e83ef3b240fb8fb284b70d3c0e9825b05f24a9a1d2c3a5201a0e7c80f43a587560e947fa46c39a6234ec51f93cd18ed1ace13587888d030c6c94046318956034c8c280f70f464bcc76d460b8b3a007a23ed1fb0f3e1e8c23e86038e7a136a29ac575035a40fc29a86ef044217dc00f45db9d3607dc7d345d1808a4eb21c3c71d0e7a1c5c3d3833b097a0e1c4514549819e09721e7c69b079d14c634c88088a3b164c4514517840a202a28ac5390b0a007a008c0111055144600887de8a1b0044401408980220222284c0110ffd141e008883889ff004444140a180220282275c0110a190aae00882aa839f00440e7408180220202009c01100251036008860a879b004437842f780221b2a156c0110c050a7600886c284fb00442ed41cd80221a020d0c0110d65034600880d0833f0044318419d802217420cdc011055906360088548823f004429840b980221472013c0110a29008e00884fe803f004417b4019804e004613e811f033a068400882b3039a02e434f83cc8023067400f819b0a7a047c321827d0032008c173946f031a0a740e6835106a60adc0a08191033e066c1f1818d033a007c29e811f0c8607bc28b85110a120044011857f0d4620542d7887f26a6047214ec361023d09f60ce801f033614f431e811e839b007c16782c711b5047e08f801f90aa213c00f8011033e008c0cd81cd1086417411f8117065a0a7413e819b28063c6a13ec84f033e007c421905d10aa07340cd823f065a0a740088023022e141c275843904fa103478c89190bda242a421c847109d0736427819d033607344214855909e007c0cf819b07c5211e0ce819b0399211631291c49087067c0cd91630171094610d82508faf48cc3eb902b07563ae2420c335291d20fe0f88fb2906b1e9c82584c5106a05ca41dd09323f520d68f58dc690631044233845e9057180c257851d265919de25886768eb306dc3ac4829842a00fc107400980a6021c004482584e2485a40fc64f293a195240ac32f28d12046007800b0289202e01f9172900f0ce4a47480382ba145417647e9962a270c5b18b5f0fb352dc70745d3869e492c10e825903be1fa43f685d305da0c1484c87d90ef20c7c59582cb1615200625d8b4e8ff71b443fac14d02cd1fc659982cb1629174e1a7924b043a09640ef87e90fda14540ae8305063e02bc04880a121321f643ef87790fe2174c3f887f50b261f0a3fac7f1256a0b2c4d947f196622ca44db859325691fb61a7865f0cba4264330821d04b241bc1f547e9869e0ba413882730a2a226a3efc34f043a09640ef865b065a1f7c28a815d27611f7e196865b069e087417690c911351f6619288fc8fa70c3486c468d899a189434983570d191f3605591c28f8f0d3c17c827300c11f0e1658b088f7b02dc93c85a920c2467c12147bb86a64d5211dc03504751ed60ad92d689db0e9c27642a985e20aa21c8c4a307211e6e256892a8493119c1244419899e1062395c00f115d1bee1a390c486eb128c1ba40eb808203aa228c3bf08a11b66258945686030bcc18046bd8d3220a20e1c53703850b8e177883e845b16848cb422b845a08aa16dc2db05c50a9632c82a48d130caca004681869e1af2337c3372455199e18c92ae8a6b14cc29a430186021a222f2c41108d610ca044c323069a0222090c2730bc9022634b81210111186634981a88baf0d3434d82608ba70b2c58943cd863e0f32294c65b27d510d621a80748a1f0d5c182443581b208fa1f1c32b0c310f3628b8509033e066c11f852928b50b9618692ac85a316e493e429f8ba6484a14ec8ad081a0a74287835d0336232c467829f05ca1d743af904b0f4e1b4c8279039259603dc2f383cd118a12eca3e880b06a20f8c46a82d127c20cc21f1c19d034247f430982b285cb0a7c21a82e50bce034c1f192ca886b0044011811685cb0a7c18682e5086a05a2172c29f05ca10d6368904b079a120446243cd879a1044235932d0c5a202c242844108bd0b9614f830d2072) (ReplayFast.packedGroup 6 0x12fc001841b09b60b8416c875f285e1b4c3fa44538bc2000c1b7836d0cb2055425e9066888f181c9a944458c0e20621cbd095072e01a436344338c52187c00f44319006000a213c2230539105e026914687cf0c8c34b867285bf4df414e42d7882e1aba0d7d1c508221344363846908bd052e19588be825f1014871411f899e047c0be4077895a10ca003c405000b12241f7400382961f940d785e100060624002865908361cdc1b78369097a136c3af8741084e179c32c85c701ee17b420d82c502fe203438a8812800b196420d873706de0db432c84bd20ce0b5c26d875f209e19a416f889909fa13ec27c82cb058a453c2f84003835e178432c814b0006120c20d882e80071f940c481af0bc212f432c800312361114165883711a20b1431888f4800706bc2f084bd0fca052c22980f7120e000c00285c712ae0fdc1ec836908620ffc2234005800a12bc16588bc800b137c07b875f0e82255c1b4836f0851000e07b84bd0cb20da41b7836d0006001426b875d0ebe1c3c39c83e70b1e482440a86451c2d000e07b84bd000600162e3893f095e0b2c45b400387f212f432c844509fa001c002800309f6136c2f78761058a0b3c22c861b0f221b143668077025e054a229c1af0bc212f432c836906de0dac1b690671c2e38346c88453029a36aa2e3c36906de171c26d44af882212bc3068113087511a623284692349120e0bf87e4888f24e44ab9353125106be3f2814b035e259c241844712c117862418960888f111c0bf882688370dbc1b68157097e419a0d7c41b035e1a4c2f08953130a1c24197861712f64cdc3df46178906263425f836906de136c3af8741085203dc43f41af883612d43e5861712a6235c0d7888706221b9c0c489208dcf120c4c691230e11185e6fa85e7065e06a420d836906de3b44373861712de250c4178427035e1d1c3a588788c2f37d430b92088dcf1b9c0c489128dcf175c48345e18d3e1a4c490441b865e120c1b4836d08361a4c4c683fd0dce25ec828858f0bc20f9a373c36906de0db42f083e70b1e20542f3842722f6137a2f0c7390ea5106e1978483241237d40d4858f0bce17847688617105e25fc25f841a8bc3120c1b4836f06da26344bd842707fa17843a246178be614e427e8369000a13ec1b5862504c2084c1ab85090b0245147f98fa91fe2185c3c886fd054207e48bc4447897e111a35ac0cb018e0062223c15706da0dbc32b9066888b0dbc1b6815720cd052e3f2817f0295106e1b4836f06da38ac71390668297052c2228189025604a4416881710260b2c20d880c886310c4a55866d2011111622284bb06d60dbc22386b50ec2136a044c4ad01111a5619786188297052c222c4830d2a20cc0bf87f282971114260841f087e120c1b4836b0dce385c706847b076a352426d836906de0dac3ae875f0e921d04223814b08511cde0bf88168dcf130432c836f06da419a222c6950fca1b9c4b38737107a120c4c684bb06de0dac2f684450902235c309875d0e92111c091812b0bc623ea39bc48306de0dac0bf8833097617b4240880d0eba1d24223812302561e14409444586de0dac2228735a1061202373c6e70e1305fc41e46e78d263b44413469586de0db40ab84c302521f7c3a786b50dce05cc17087348907120c0c78906870b413c3698d79070a461233ac4c7106117ae13592a6890717ac0c58709030e19d434a87370ffe120c4a947378bd6128c252893f10061f8234ac4070d2919d623784750f6e1cda241c407094a062c3848187107a0ce43fe830d0906200c33a897b130a0e4434e805d1322223c165948f0e32235c44390c3058a0c9445382ab11f51c263e4818b0bd6061c3ed88210fc219d44018709128624fc4a6869d07211f6e3e4818b094a21843f787b7098e11bc27a869d0fb6217a3dbc67512de200c3db47ef90c21f2423a87ef098e10441c8869d1bda1c5c3f389668fdf19d44ad47db8fca1c2626281570cb20dbc1b6870f0e121b4498e47c98bd6101c49c44338bfe10ca3c0c69d035d1a562f5869510411c26187836d06de19640ab87090f4619a419d86ab0dbe13f427c8d650596210c3c085f08f27053481c45ed86d20dbc8fd85ed0f251ede33a87ee8e6f20ac3db4715864e47ba2f5c18b0e2a0f6434a85eb0fca200c33a84f105961cdc463875512dd1cde23389568ceb130c3ef867528f917ae24187150fca17ac1ec869508ea217a2f5c3d90b2617aa38ac1870e2a062c3db471589061cdc38a818710b91cde1fd818710351c561b4836d10111a5638a89390e6e1f944b386950d3a1d543e488390ff51f2632c87bf8596235a39bc7370fca217c2628695100625ea34ac3690d2a402239bc7bf02ae0da41b7836d12ce129c265869507ee38ac384870f0e3a1cdc47b83e70b1e422419688708f7f1efc4c887f70cb21fea3dfc15709060da41b7836d094e1f243ed87fd07f61964387873707ce163c2cb87bf065a48823e4c7fb0cb225ec3e48855861a50ea3fdc30d0672055c1b7836d0e1e1fec42a4715861e120c1b4836d10c61f6c3f090eb0b260fec38a4863890617ac2c989388bd724a449c836906da0fec2f5485d90ba20da241c48310c3061c413485f8fee200c4ba485da40e0b2c406482b905a200e1b4836f020217a498e47c9919a1c62318c26b25a912a631885e72216)) (q (ReplayFast.packedGroup 6 0x13743ae904b18fe437c5534095897e13743af86d30eba412c1b8931b012a0b4ca138173024a000a09ec86b10e9043e0ac83530c661334353865d04d643740878109296a0fb42b1813d057523664cf8e0f150d23460d690c503b6234243ac13b102e13743ae904b18fe437c87484b522be219e1608a86902f12fc55342e182020b92123cdfd1c1e2dea09dc87511ce0b8409d8d09102e341a09dc2e110ea239c1238c15058a2fac09d8c0f08fa18c45ed424785c221d44738337048e1a1e5d8948f1a0d091e170887511ce05fc47584cf02b6289468382cb0e4e315c68083250822189445c88450c0e11ac22d85610d0e451c123843885c3239c43a817f05c2219c489891b11b223fa433c2e110ce246e51988171469219e165891b0e4e219c26e84bd18d618c448fc2c51945219e165875f209e4fd4162858f28f2318c4338c3a923731a448cc631122f0b14650491598f218c465a491396de307c3b989e285c30b8460f89e30e4e306409d8911858a2fb2170c8450b6a24441708a3292230c3446e833706bd242e8618909858a281a483c2c513b921d60bf887492030cdc99f48ff8f822f0a43ac86311ce21d447f8900804b009426d490193c6308425e84dd0ebe1b4c81c931d01ee1e6c60c48ff91fe1f0451a48ff91ea12f403b88fd85ca040469048f391e64c747078bde91f718c447cc2c5141123d618684f891e70b2c4ed48e782fe239c65e88f1941e333c18d90eb0e4e1e8c66486b908d635e470780f7248e311a477c46b248d23b6a428a1691d70d64053809d01b2047a473cbfb10c6238e3e08cd091c331fc1608c469077333c664883b188d237e0248d1a91bb1b1438e41c5a57a181400f41af85ee07d2021c1c5008a010c0fa413b827618cc0d74791a09e1e4246dc03f007a0a9c97348d7863653123c8d1d50f211ac62dc86b091ab16e440748d1816a170a467c3ed047d17062c185570b8106c629c8296816b088494a40a5843a02d410e81b103aa068497180a4814301d40ef80a0919b019485048cb8a664e92227c485089d231e7cf86a5079123161ea808e90b3451c42c48c1899a1a9a45fcac12926326a45ecb651b4e270a42cc8590b85209609a8824907f4ebc12241f9907e07e40ff8f6e91773dd40ff81f11f5d20fe41f8f94916f087418f91d920f522d68c286650b2628b2458d2bd104d22be1a4821d063e41ec44e81fb0b551d360ae874c915b46d412148ab835a4a3c82e48a7a11e445423048a59e2a05347a248a194b21f04522489f890e20cc8e5845a913b091429d823e91371ce440d489583be04f48654891a6a20a3484b488d882211ac3d4488b87fa1f022acc55909b5221e30088870f652226135862d069e46541498887a6fa439a442d12f21cd220e3f0872c9103043484b487d8822116c036913490f30cec19a8aa290ef206c8e9487586760cdc61048738bce1baa438c1011a2121be0dc86050af24a4a206c4b1081921b69a9854126d121ae2668693241d219e208846b249901de235841100ed219623593a9104311ac314882090c71a4c45c486198a2234c50c485f950e2aa423e8aae907b05749a047538c4a20f2052c753014a006242ec30909f1216611082448a1f197410e850e90870914121804507d91a1e32e868725660c1410e85c2907b11848e291a50d8d20e609e813500311dfe3bf82ba906f4a3c11f4833890e4632123c2f9048d0aee13582ba9037169c2d0801e8ea7206c00c41f78ea607da418c60120c120be31b8292905b00d497b482b9d6613b46ae8fec904f15cc2bc801e8ed70b141658c4288fb040c23e43a5874a1daa410c411055a4d4240dc3ed0d59205e187946c902706b482e82430cda4a3a08ec01700160472406c55704b903b60ac821d0f1203b42944809880611cc1e14803858a0b2c61e47fd865a06a2257c4af04b11fee0cd948a8fef0c2c86c47f584e200623f9c6932262439430e87748fdf1a4c898850727da0684311948a8fcb1a4c283461d8c3a06823f0c5a50b3e007a3efc6012171159e2b386348fb70c4c0b442a58b72086c15287988dcf0cec37347c98092274a3dfc4bf15891ede26e907f0ead1e4636990468ea7080c747474f8b2616545d94747880611cc8854745858a2e4a39cc65f2191187e19d833915ad002619c861e8007000c00441cb8006072a394c0030e511cde10f829c8e2b437c501470f867a049c08091428e13129420184790ffd1bf616782cb161d1b9e19b8c2c81a34a94193826b23de4d9c39582f701a2028a370d2a320ae0512366c31529891b1639e84de8c3f0cd454e46178cfa32b22f8ca031c1e30f22f6c1230c261fe45f045e18e261d722e3c7f928f61bea27ec541052113ee19d903d1c6512be07884ae870f0e1c86144f9866e436a257c06b0289120e135945c88d3014c05e809b8da6413c001831b1af205a487580e90062026a229c31d04d6369c1b444318c021a7ca4c441b870e4cc21cbc6130ff10dbe6a98de886db0bcc8d9436b85ce46ca1b4c6df0f56371c9bb861302461fe2170c30f0dc1000e229896b0006255c218841b120d000e1708003123a04ec20d885880070da44b38657000617840aa836f06da419c23485e086d30b841b4836b0d261dd445c8623072e3fd2234c4bb12b50b86170882685af0b5c00f441b85c2061441342e18bc2) (q (ReplayFast.packedGroup 6 0x1d7c02786d31c1e31e2354c3490d52255c17c888327fa25c2441c4bf1bd21d7482591b321be281a354c4bf0bae0d244b5869f19161aa49e9821d110637a24b5c4bf06921aa482593d321be0be410e91b312d51aa625f86a892eb0f944d5497394824ff44a64971a9262802441c75f2866220a4b7c75d0ebe412c36990df120d25b61b78a6c92d70dbc5cb46819c1e37f452e42bf806e175c34082bf135a12f41fe94c5297a24e40278996857f175c25f896b0d52412c86f896d0e260afc4ec496d857e27224b5c4bf0bae0d2410e804f12ae1b344fc4957897e4f4c354c75d1bd11a062eb86630ee61aa44ab8a6f097a0ff4494868092af1aa42eb8663009e235c25e895727222a4a354c31b0d5125a67078dfd1711259e093833d0b9925663ae875f20961b4c86f8e0f1885220e3ae875f20961b4c86f8e0f171225645bc4629830228b2232c7cb090a121c95e860127f60c8c4418c8b0c520bc432688870ab611924b2cdfd01324cca4b1c9f1058227fa4afce0f16f9025626d9081076100de4af8095006e25862eb8d0892bf02543588c0c92bb2f6c70789e092ab2adca498c908e770624516409587fa02521f4c73b07d123d656e875714dd025604a88f5006e061453c4095806e062401b85d711ea02540c2895509ba256e25e8aca92ab1d7c82787c1129523d647a84bf09ba1d7c01b904f012a25524a8c951097e437c40589dc92ab307c405818913c523d601b85d7012a255447a4959868e44f417491b2929f2a2c70789a291eb23d40c4831d09be1d7c3e0894e91eb06243e0894d292623d24abcadd279e2a4a4aac0370c5a510c09187f9097e02542eb87c11a5a1b346354953831226b24a8d49317e9253e4a794931969253e4a686d30f22524c483494da926282249cc31b1271234e4698be4929726b44058adc928b01ac09f487990f2225a17dcfcf05f63bca4a1c563253d24fe52b880b132924f6307811526c124e618a899a926701f4072492b9522234c4d549298b26165c5364927a8a6296a491c9ad123b234c5494907941237f45cc48f591a6310a44bca6f1bfa26b243cc4bd0f82296c1b78998905b2a0c5bb89eb097e0dba04ac3fd10f200dc416818927f6225c9fe84bd09ba1d7482587c111ea025453c48f594f64b4c5f748978d3e2b2c51a949311a6328c4868c6a812b278c44b8094911f2fdca498a8290f3175c01b482d830a00da3cfc14d0035001e255800685130a244164793868e1e7a353c33910f1186e10e877881170d3c04544eb869e13aa2c8c31b111d15ae349856a8457195c115406785ea019a155c325055509a616582c5186d04ee19b833b06722a0a01bc13b006e1a9c2c8861b04d22adc4258d068d4f164430d8269181a2adc25f891d10d6342427d830b06120b3c5d88c570fbe2d0a30dc61b0b221a9c134478b858a30e2394c2c519251a9e6068d07066e430c38c86d30d4e05fc51246a78de6179c23882e51b1e03dc21c8d008c371644134817f10c630345128d090b330c3425e84fa8b230ff409d454b955e524c64242698276071e1fe8cbc827b37f45d3413b827604f40e388f512461a9c3c9890704d2359c60a4269a39a519c2a58659067212fc26e875d209605cc09282cb21be1d7c8278157087e307c18793f5259616442cc85d90c361e2c1348729032e1c32483c4bf09ba0b2c3ae904b21be1d7c8278c1717ee2f9c619826b0f6e4b2c5bb85e7059e3814580479394ee2a0c54084bd09ba1edc3af8a5b209e02ac9fa82cb0b1e29c416792c314891a9e35384bf067213743ae875f20961b4c827817305961e4c4f489e113b6241c3db92cb04d60b3c4e285e71c0a26c2353ca7715062a044cc84bd0f6e0b2c26e8a5b14e21a9c3af492391ea071c491892705962f72493c339097e13743ae904b21be1da435d8927267e2dba493cbed0fbe24961678af89247071c09d8a7891eb2fec0e3c7c1038d1a9e19286d3263a40e416280f70f222a848f78607159d071e35381c7027a04ec47a49139482270c4ec8a0913f24b2c0d6826b064a4c4247fc2cf14b123d619b88f5097e13743ae875f0ed2412c36986bb21be05cc48082cf0f26244c47f82cb1246430c63c4923864e02ac8618cb516ca09ac0d692b11159244e8618a4091eb0cdc56e851d15811a9e3e081c7027604f435384bf09ba1d7482587690d760b2c167890121be31ac47f8b550fbe328a471c9c313b21f7c50446a78f822b2a0e3c8e3027b04f448984bf067223d40e384dd0eba1d7c825904f02e6048c33e82cb0d4e2fac3c28bda8d4f0b2c2e482d597ea1e145f241c791ea04f448984bf09ba0ce43ae904b0cfa05cc09184cd12461a9c2da84dd0eba1c1427c82d5038e432a491c4dd0ed21aec8618ca0923b0b1464848f5827a244c19c84bf09ba1d743af904b0da605cc091867d059623d4435891d17ae2fbc9a2931d13b923d609e8913097e1374165875d209619f443588f518764d14500491b81d2000a489c13b156e04ec53c813d0276244c48d4921858a2a8248dc3370a3a2b22489c13d027621ac15dc2c5153104f609d813d05762fe453a84bf09ba1d7482590df17d212fc60094c50d9a0b4c5ec817302461e12473cc850eae2e2a43ad0df18f90aee09e813b102e13743ae904b05762a9c1a08173197a048c66786cd0f0a311a15dc13b102e) (ReplayFast.packedGroup 6 0x17b634689a3097a136c3af904f0d1a202c24684bd09b61d7c827868d10160ff43e093fd150117860c284bd0bc2269c1fe8de90f821d744f2904b21be1c4c50145e1830a12f446b8185097a17b46f4836f0ebe178453486d3009e276a2f6c4bd07fa37a43e0875d0ebe29f482586d30d9e4ddc70785ec944b31e4619804f17a924e649c90ea91af235c3318a25134e0ff43e0848d14f9289626d875d0f4e0d14a498ff92426280c05d85b507fa1f041b78bf122262e4a46bc4db0ebe413c46b94931449235e65688d7140528964d3880b15a9286e4d389db9c1e2a324d9cccf0eae2e724c7ca8727e62aa24aacf3d056d01ee03d80e490c31a346b8899c8d1b0d146aa43039562300c0888cdc850f12ec69341118682355203bc19f06060aaa01bc98f00ee044401b817f050e218434689550f160b145c6948f19312556346887512aa0ce44c9c2cb151125561658b7d291e317a430c03700ee263c0888993131200dc088895500ee263c143899302fe12f44d9830b14c6218426d49b3897a044403b898f02fe225486c499390ea25fa4c2c3ff09bd25fe1658c568f870b3c3e1489586760ce456048758c5a0d3c0ac832709d609ac95e918f112a440400f8135039a4cec9b180190522088c1444287806e01dc143868d22fa16ec2d54287806e087403b80ab131e2554088828701da21d2143c21d015613543518875043a02ac19582450b56160c2858975006a05641a7862d20ae4f641828973050e193432784711f1d21d616582cf058a30e482e8b1a8f170cd419c8a968d0f524c63e4077806e04444c7897f019e493c4c2803712fe033c927898f022201dc343868d13111a1e067924f0f161a1c19a8c908f170d54067932b027204cc927821d004e467482e87298f160af46484077931e25fc01b8355019e4cac09c8133249e044425e82cb10ea264c03b872909b5264e19d86868f3f12fc19c84db0f3e50ba4c8c65b069e087419682ab0e9a045a4c7c955022232f24c6ce0f18891ca63af86d3263a1ca24c5ca0d198e2e6c65f84bd012926261628c9a930b0b144ff4875843a009c8ce905d0f1521863ae876920961aec43a88f710c125fe4aa90e892c31a7c3e54955830a25524afc08b15c9255608889610312044455b8037022228944af895492cb1b7c93e831b209e4e8a4afd3fd1a0e1c4c9d387990e422ec248fd07f009123c607b860d1031218653190df17191ede61c8e0f13fd1be64d08e0f15110fe64af89cc827b165c4b2411187fa04f40888037019e493c0bf83f910c61be416287b7171d1be606786c7027205fc9278355043a23ac8ce905d058a32845008c3b272217221fcc11102fe06141fc813c8daf27bc4058c4e87f3218c47843e98366085a134c4bd19a104f61fe8037022204f4134817f019e493c37c80cf02fe493c25e833b09ba1d7c3b486d30d760fe41f482c5267e27221f4d31d207237f407b82c50f362e42134c355019e4cac09c8133249e087484c8027233a16d482e8269019e493c48f413d87fa00dc088886102fe06144bf8a19174e04f42cb836f01320fa436b497f806e0444430817f030a12f426e875f0da625fc6fe8a0e92ff06145ce486186aa033c9958139026605fc0c2924f043a4264013919d0b6a41741fe924f12fe21823dbcca10ee6280237cc2c50df2241a1fcc4bd28ce13742da875f06e61b4c17c82eb05960b141fc87b71bfa281a1fcc9c9172e369c5bc4269a8ce0fdc1fc80e5010609a24c0c08301c925fe25e88e909ba27ec6a18c3492fb0b144e449658616417c16e8964857f0cec99f417183a6489c159812302e20aa20e3c34f220d044608882bf038e0aea2d5c32b0156418c4bb85aa92f74cfc52e497995220b3c0d68a5692ef0cac10e80ab113925d610e83e2929f0b1452f87b715410afe15f83fd09bd0afe0e3894f006e1d7c3b18769209e1adc35d811107fa1724167862d159203b443582bf267e165c19d85d514b225b62da9224857f290c04582be92d7022c9c042bf85962972088c1c7057e2a9a085c1110216241606480cd0031071e25f8de9038e12fc4a780370eba1da482586bb21be241447b82cb059e2e3c25f875d2096437c10e80ab1876417458e4905838e0afc25f875d2096437c63f4231a0ba2c920e3c4bf1bd2071c19c84bf129e00dc3ae876920961aec81b81750596048c05d89570c5a489c8c7933f059e2b7a0e3c4bf1bd200dc4a781c701da0afc435862d0462334241dc1d301064eda118c75f0e021d74825824b26ee49b40918125244e463c5ce8905188e2cac2cb80978462025c00140ed90760cbc32d834f02b202ac82b80ed03e920ee1a78159043a14442948de50feb032406687f4838f12fc4a782bf006e37a44b6875f209e12fc0ac81c712d6067c41d496d897e4cdc4b64973865608740558de507c6418c44e91d70b56160c9ec496d999e1b34623496b999e01245ce4957869e0564195821d0156260c39c889d00c1253e15f90e8923b283c4058cce827b04f450c48839bfa2e9c98e8bc8857f062415f46a99c1e37f45c342bf8bae0afc01b83490d52220c56e89ad0d3e0ff4645891c91071aa41a48975091b12f41a4848d0d3e322c6f4875f0da6253a246c96d1bd2013c3af848d15211aa62eb86a912e612fc1a488830d3e4ff464589591bd1220e1b78de917aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc14d8d270976136c3ae875f0ed2412c369904f0d7651f444b842713b21d5c4808a4113d6196c2f1826b0652446c11182cf1386180416f8d768bc70b2c4fc44278066025c01b829b1a4e12ec26d875f0da60d744b48883207203dc1b780970976136c3af86d3006637f482785c917a90a6e14d876b055612ec47c842709b61d7c36982cf058a18043e88b26884f136c3af82cf058a1bac65a42ab858a32ba14dc4271a4e12ec135829b04520b3c2f188e309b61d7c36982aa8bc7136c167875f209e09dc114891309b61d7c3698325207203dc14781ad117917861678b5e884f109c69384bb09b61d743af904b0da651f42f086f7019e144469384bb09b61d7c2f18d2d0ae228d237bc9ad1c1e2a4a2f1c4270976136c3af86d30bc21d74825947d09aa248c067861b059e1fa22f0cbe71c1e27aa213c337060612ec26d87690d760b2c4fc830d06bd0c0e1658c728067025c1818d6b0ed21aec19d80330dee109c2f0933f0bde1854346817f14bd178604b8d6b0ed21aec19d933f0dee09ac04b80330606109c6b5875f209e17bc309868d0d62178c25a85e102fe296a2f1c2cf0926022c2e48aec892717245ba44279ad61da435d85ef0c2a0cec213933f171d123617c82eb0525109e6b587690d760cec99f826b1ad61d7c36985ef0c261a34358848d0cb60ca4300894126fa03dc81c8997138a178c213911a891b12f44eb94c517810c0e0198097006e0c0c25e849306764cfc3a243038dee025c01b8303091a1c7439e872a891b1bdc04b803704d60cec44587150bde123430984b50bc3022c3009380891b35ac3af904f0bde184c19d85e101164cfc24645e18bc22dc2181c4bd0926222c1814715a67e2dc2181c33b0bde35ac309875f0da60c0c0458715267e274a38acdfd091b0b3c57442aba07203dc4a040338dee025c01b80330556123434685ef1ad618543ae87a70e2a0b3c3f5832502fe02ac5398a49035a1e1a38ac48d0bde18546b5875f0da61d743d3833b23c616d434686b1059e1c5410e837310c2292418688a902d11c564ee8af30c021f42246c4bd0e2a05fc055872b0eba412c3d382cf0fd6123410e905d1642524c529449389261c7238ac4bd07fa37a4a3387c10eba16d439b904b005a210c38a89a690871e7c1628a9c8e6f0b145f842ab8066196c37b8097006e0aac346873702b2415c0bf82cf07fa1f7c45047379ad61d7c369875d0f4e09ac19282cf0fd618043ef894126fa03dc81c899113611cae25e8de88557196c44582cf0fbe0aac57d4033812e00dc019833b097a1cac34685ef23c618542da882d07fa1f04550802d17e91cae19d84bd105a32b4a4983fd0f82478c56a8c2b0b6a00b2019c6f704d6025c192803710861a342f78613006602ac39592b125de22b41928277006a25e488d86b38e6e178a019c6b31ad61d7c82786d30676478c2da868d04d60c9435882cf111e06b49ec828f006627a2447c93f005a2bfa43cc7a70fd5210e25e8d25105b0c3ca62472b9ad61d7c82785ef0c261caa375d04f061e4b2c33585e70b1e1baca3c89b48e570c9418792cb0cd6179c2c791ef0e56091442182f321fe01ac8ca46f7812e00dc37b82cb09ae35ac3b486bb0d1a0cec416897b02fe1d84185830d138d20b62f786150d1a20b40bf8a8507fa1f040768a70905b1d8418689f28ec312f419d90d88def025c1658c690d6735ac3af84d9a09e172226bc2cb18c90b6621482d924c50dbe30686b286072dc46fe89e4812f0dbc0bf803706de025c0c4923d19ba0ff426b876108b21d8c35b875f0e021d74825830315623554a498e1905ba0ccc1698c87017653144ab8ce3174e12d4197859709b203dc0b6809104651366094815300e6414c59981d302e2527410a409786de00dc416809702fe12f41fe84d90d1a135c54a86cfa6061d7226ccaab09b2320204bc82d06de00dc0bf80970d1a2a9a092c1df00f2083204bc3fd097a2aac48783450d9e37a43e094270dee184c3ae875f17fa02ec2da904b0e0242bc9bb8ba1024604942cb93b9165a463c04b8c4a905b06241b745e18eae30aa246cbf121be29f21b7c03709aa12342f0923d143233740c8848107fa0dbc3af8d4b174e1b4c8278c511016338c2f68601190e1f441638b328fa306b445587d1052917b632d832502b60d44135911b2566087c30092b126fa063414e91948bc300dc0c294830bc217b44d68d55129a0b4ca6293fd148117b60c2948309b61d7c36985ed105a21e4027896f112d21e63af86d31c1e2564549482d830a050ca4185e109b61d7c827888f0222252c551812b0d3e3d322f6d48309b61d7c3698e0f1bfa413c2f6824b10164ff451245eda906178426d875f0da60ff42f6882d022221e22f6d4830bc2136c3af904f10161b4c7078dfd063e17b45418be7144a3554169931b02ce309c07b860d23dd17b6a4184db0ebe413c08893fd12951786a418ad7147a37a43ae875f2096413c86f880b195e4ff469c448d806e135425e848d0322178426d875d0f4e35c463f8a0f097a136c3af904f0da6056c6fe8e0f0bda033c4058b9d0a22067c62745ed87fa1f045fd45e1897a284c1fe8de90f820dbc3af8bfd1742413c1aa80cf1016426466d85b50a2223a4640448d897a06142f0868d09b61d743af87a7209e35c42f6886107fa1f04405848d14e5) (ReplayFast.packedGroup 6 0xb3c118434b843a26aca2a82cf0122417449f42d9864a12ec26d87690d760d2c1ac82d913d20b3c48589c10c4e23448e242d98976136c3af87410da61d7418682d9207203dc1fe82cf09f22bfc16f8c248a9712ec26d875d209651f43af86d30dce152c1fe82cf0cca28cc7078b130c37033c30d46658cca27a442e89f68ccb0c3427c88d28c7712ec4164603864a446a2a5c54b059627da2a5c75f0da6383c1628c40869712ec26d875d209651f43af87410da626ac16782d92072383c52b8acf01ee2a4416fc6070e150676010835d21d1025e32e819d02b60d64123821d019e1b1c12c806b0dc2349404b906d0b91091e6928c1b066e14720cec7bf105a06720d4c6d727c1067656a879f1475044e0d6826b0e2a0a3c0898ace804306740198037048e0b7c1a58ccb02fe12ec26d875f0da61d743a486030652152c6fe92a113f604ac34981a90eea0084508454b8c060ca425d84db0ebe1d04369875d13960b6430c8b9e869700cc1a58247268a152a30fd1191715152e16f90e886970b7c123819d006600dc8748327069612ec26d875f209e152c13587850c4e1544062806b0eee4d74149808b0bce1b142c9866486972aac5d0834b19b50b7e1238d7b0065091e123817f00660674123818905be12ec26d875f0e82187c2d7c32f006e1a4c0d48df52412179c2fe85af0b06433c0a1898f1aaa04a41998f650c761a2a30fc2df033a091c0c486028a97152c473875729262982301c4bb09b61d7c82789b285bf00dc12381891995091e0ce8033006e0b7c0c28603199612ec26d875f0da6091c4f792a1058227ea16fc4d505be0642301c6030976136c3af86d3209e091c476460394262e843b98cda85bf067401986f5006e00cc16f84bb0dce355416984db0ebe1b4c82783030be3531451943038d52383c290926885bf0b7c34b82df06461efc89e85f085bf0b7c25f8de90ebe1b4c827830310161f222f0cbbd1a4a1dcc51743038d5228ea0cec19d0606180c2f0817f006e02ac0ac8033199612ec26d875f209e4d142a5861f043a0d5c4bb85ab20ba1a84285925e8c3f187ca4985930cca179c366c2c71156292a2f0c3030c0600cc01b90e906b215ac2f084bb09b61d7c827891c8ad70c9432e86930c021cb4898859f0ad5178650985e119b5180e019834d064a0d9434d80328607067401980370c060c0c0bf8c7f2926219a30fcbe902222a52294c2c118fd0c0e665861f097608741ab84db0ebe1b4c82786cd292623640ad80cf0d8e0964181806b0e2214a230fcccb0976187c26d875d0ebe1d24369904f0d9a04ac18186930ffa1dd4309877b05823122366cc351c1e27ea301c19d0c06062436680330dea061425d84db0ebe1b4c3ae904b0dce3554a498e1905a602ec457809102d2531450346cd806e06143df81890be337a43ae875f20961b4c2f890df1435180e0c4819d00661bd401b86030d9a0614373c4bb09b61d7c82783fd127224aa366c4bb09b61d7c827875d209604444a84603831206140f285e38f7e37a216fc9a7151a4e4449c8ad483cb1d7c3698096833b00cc32e84d505be09ac0ce804f20ae1ed40ac8190833b0b7c2f1842700660d4c32e832504d60564182821f033a1e142a8828f253e079417b419d884e02ac1a9865d064a09ac0ac8305043e4acc0dc819d232a431494f81e50ac60bdc94d86908bc7180c16f8033006e178c01981470976136c3af904f0eba09ac192865d0d9a446c36b821f0dce1bdc50b85932622199237bc7410da60b643758cd68dcf09ac373828e8dd7413c36991b08d9b1b1440586cc8daf06b436b46e7822a043414e86b50d8d1b5e32e83252236087c1a9826b02b64acc0dc81b7033a0a748e2877f0d8d1b364ef8111133d1b166008111155d178e50985e1028e336a2f0c3fd10161b143d14371864a150a16fc2df06e206242f084bb09b61d7482580ed81da255c4b980bb019e386442f45e1806e312c0768cdb12e611f4669437185be00dc3018ccb0976136c3af86d30eba412c1b880bb019e386446c4371a09e1b4c288830285bf00cc01b85e3031205fc16f8627065602ac1b88693096a18643f281f5241e433c08e8563282d0dc61b885e08bc700cc2f184bb09b61d7c369904f0c06187c95083028c3f12ec26d875f0da623642f081111c1e277a301c29b0065178e019803705bd1786543811117b10dc625d84db0ebe413c1b881110d9a30021b8d3cf155d0c0e36b8e0f279e285a16cc155081e4c6c1b8810105b10b7e665829b863e358a04bca2f1c1e3192019c29b0066025c01b82df055612ec26d875d209651f4181430986160c245c4430382fe0b1455142df853600cc04b80370bc20c0c2f182df0976136c3ae875f2096413ca3e826b02b20d3c193910102fe23d425a81cd28e64de49c042df979e0b7c0bf861f0c061c7230fc61f267d178e2f085e30976136c3ae876920961aeca3e86ea8bc72f3c37382df06160ff486d4303806e025c019829b0bc60c0a375c17f14de240454145e18bc212ec26d875d209651f437b86ea8e2b09ac0d6828f267a381237bc42702fe23fa375c5e10bc712ec26d875d209651f4165817f152517861658c730bc2109e05581ad20ba0a9c10f82f700f207648f842df82fe520a14dc033012e00dc14d82df055612043af86d3058a241a16fc037012e)) (q (ReplayFast.packedGroup 6 0x51f44d0815b0926012486189cd20ae27820d4c0370012006c0508d0309021da435d837107f206a466282cf1692189c0c0808b09f106a63af904f035211243af904f0ed21aec39090c3059e189c4af8b6c889301245cd43f986e200dc00480a11a0612043af86d31c1e1da435d904f188a317c9fa852121860b3c4ae861b16110dc605090e886df2afca3e8cc4867f51f40888bf8846b3114a3e86f88303189c8e285510ac609ac0ad83530cba52d2050c185006e002468184810ebe413c0508181145626840248111139a013c4f0418184d60c74240875f0da600246d38abf1aaa0b4c0b3931b01ee111468740a1806e002468184810ebe413c36986f91aaa0444169895d0142383c0b48c5f01220124335884f07f1028600d80091456012414d89cc8037002400d80a1198e262400d8009030228b401b8d150142331c0bf82348303002400d80371a2a02840c08cc709020c343af86d302ce383c07b887106de318211acac1112a35520c0ccc70976346c26d875d0ebe1da4825904f0d7651f446f82c521860b3c5608bb91936305c30d8b4a8143002400d80a1030a22fa050c0370012006c0508181158218a400d8009006e02840c08ac102b60c8c32d83471a2a12043af86d31c1e3184135911b06e234441d885ed1771060668a873b090235543af82d30da64c6c70781671a2223c463040a1806e002400d8d151a3612043af86d3209e237c5dc80a11582060451688b51af2383c2f380f710323182050c31f09021d7c827875d209604a46b28111287a0b4c60b80bb0cd6163c83582e3014228b200dc2350036002401b824705be002464842df867e185444c42478892330200dc2350036091c0bf8009197a0cec16f868d0bde478c30985b914ee0b3c0458a4e85bf00244bf4247801208d400d80371982091c0bf8aba848f0cec00480370596316c407942f0bde16e40918613231e304200dc4ff046a0b7c32d80090036056c1a88247065209ac88d85ed06e2262c44389490bdd091e00484810ebe1b4c4bf8302803716ac4a080f7048e1a34240801b154916ae346857193262a9227fc009006e340a1b8d3750c1a161c148823b215908d60c28009006e0dc411a80090d1a12043678a96846b12f455d8c95046a437a1b8d3fd05bf0dc40bf803700120dc427f84810eba1e9c6b887690d761d7c369857105be16ac20d8c7c85bf28ac662931d1c1e40e419d933f059e343c62f80f7176e0b7c5a445aba09e1b4c0ad87eb0092106c506830317f22e6c1359057064a00d43754571830a0dc227fcd13030a15c21b8c00906e213fc3468abf0312106c55244ff801200dc68984ff0ae3106c66044ff83120dc600484ff048e1a342408abf0eba1d7c3d386d3209e35c437c8721152e0dc453144ff801200dc5148d1315761e7c27f8cc08a9712f436886d30db61e9c3af87a524264e8c26e44ff8636203c23185b90e9e4e9c60844d798b60b2c26b44f9976e240460a44d98596316a26bc1891981124e16589f088930b1464a43fd84460062181c98d14190b660c28cc0848f28b434689a083cb433c2a889430f09067618f913c82db0bdc0b64113825604a454a4097897e259a019c61508910086192815b06a209ac8f7937d05224acc9588289031a1aca004c037012e00240bf819c8013025c0bf80370066008404b8113001212ec240875d0ebe1d8c8258741209e1adca3e81e5096a0cbc9a286930c3242246fa804d0bce13fc2c190cf048e0cd454293f31535091e165897a83cb17241fe894f048e24a4167862714ae25b42ea40098bc61d743af904b209e172418181e50d2637d42f985fd0342433c004933f05b10c0e5e688f715a90b66534867d1725091e5368901124d079616581e5268a2e0c4808be083cb2f344808c2a8227025c0bf80970656008401980370156044c0fa84b5268a1a4c3fe80f70ce6179c26b84bb09b61d743af904b0e8251f49168ac2833b1c7439e85e3097637a2089c19d0976136c3ae904b28fa1d7c8278741059e0b2c089882d1241044e2e48112833b02ac19587bf1bd21d743af904b209e091c16c85ab20c616ec2c793f503ca19741a9862712ae03340ce42d98b9230aa123c24b048d044e52b81131521079630b8ad4833b434c242821d065602ac4ba80c902da01143a6801882270cac08940978066079434982d9012e273c0ce90e50b6a0ff42cb885085b3079404b8021006600dc34982d925420c0c240875f0da637f4707931d058a2de43aa8b9086070b1464e42d98f3e2b14240875f0da637f498e86810eaa299a0f2c097004200dc0f285e10976275c2f841e5812e008401980370bc212043af86d313ae0b146fe904f03ca0b641818b8f092615440e984d906970b3c57642d9897613e20f2c6d31bfa15c45e04097806e00cc010835d012e13540f284bb09b61d7c36986930ffa0b640c883590fe615ac47942d98d261ff425d84db0eba412ca3e875f0e820cb416782cb07fa13e4162830d05b20d64950856b13d90b664d2899b133a1c544ca423186b212bc36341e583ca08c41ac87f30ad60b2c5f041e583ca0d64950856b100507961fe87bf1bd213e40f2830d028e0b145014231945e1e7c5624097804200cc32e8037012e12ec26d875d0ebe412c369904f28fa18ec2a5832505b208741a5911b12120874a2a8091058a) (ReplayFast.packedGroup 6 0x4c3c8f8458d8a424b3c0eec251014618043858e05115609b405580a702321d549ba860d10263814013826f00f21f840ee91f08a434ff405182510fbe33341678b5084a3148463393fd04a115c600581168a43148466645418b8a135a1b6d04b06da20d493681d90176073c356801887cb149c86f43518192490a058c2e9016106660e783f0814706640c280a2849f11dc0034199977e028c0cc834907c906660cc80a314fe093c34f89870f9626a425887511579093e1a8819915b629fc2dc80a3151e4fec56681030b8a062408d8f168333028c2b8819906921a7c64541998ae20d442a093f101464fec34f89870f9612c42cb84c503324b4c36f86e30dca1b4c38387af0b1a279c10d85b90d060a841274597986228fc3a88d188ae3028c191857106924f222b8c0a306a215c40c493fb0236319c2e293c7146203fc78b41998332325a2c6c3b11bfa34322b8c3511a5515069fe80a289ff18b40e9941301b608321a8c6f50147028c66642518582327a112c575003d028e5df80a30a81051e2028980814715c40a38d050962028c1a8815b0a420ca413594732202168c2884219819e074c3bc94130a92089483a40a38ae2051c0518d05096216341a8815b258e196c60e8337267e1c5c38c87050da61c0412880bb249e13fc290931d065209aca39858f1a3a183410c458da54215c20d2c1a514a915c60518d5684a3094469544ff947e13fc2608a388a231804135818d12d513fe51f84fb13cd13f60b9904b0e2e4cfa13ec4c31a4506be1ab8693259206bc13e82e909fa06842c6801e89fb1a4c2f990d6835f142c2de87fa81472efc27e84ff02fe2b1c0bf941f267e1c5c82580a30a4e437c64f40a382fe507c99f8717209602b4293817502e602ec0918511183a028c1658c6704d647fc0d745118a4e0c2c27d8d2a89ff051c68244fda68a1482206c5a308190c0e10d89010e364e220a3cbbf0a2205fc0a3830327864cfc38b904b09fa0b1465944fd958e4b4c64f43038a2205fc27e8147283e0cbc2cb933f0e321c04181826b0c0221d414881a32712086c60e4303958e051ca0f933f0e2e412c27e862d0a4e05cc0918303244e2d441668c6686070b2c18144fd828e507c19781590b2e0c2c32d933f0e2e1c64825870109fa09ac300821905220d3c0d19389043630c453f87b1185113f60a3941f267e1c5c3d3904b06162b1c6b284fd1a6e31bc93680bb09fd051e0a38541858a327a0ccc1991409051e0a385218596319a288c13d146113f627e8c2886072f8c5c28c7706160c0a27fcd37098a19fc9bb92130c26048c2da82cd27722d6a021c32f096a483402144fd860634da27cc2f9085309bc03043db82aa1d0435583db08511366336933489af16e47f5436d85f20db224ac35327c9124e1a990c5232a250c34841b9837213f499d4199972a1d445f94197832e066438644498b721c921fcc1431e990f9e1a781d3031a4f721b8c1ad20ba22ac2a082a686df0cec94c433fa1220972181c4c509f50b662b085df04b90b4e1e5855b07850a5e29b8296836322b417c81b0848f0564195850e846b1a6491440a18c4a14c201cc1230ce9002600d804d012e4d140508089009a025c194801b001213fc25d803902561a4c30c87750c2612043ae87490ef60b1465f403989fe02240268097065200e400d800918fa27fc18684810ebe1b4c98d86191925028604490e8812f00e400480370112025c0bf824701421e2c1628d55152d025e27f80890012025c11a82c5198908d6240875f209e1b4c0268009058a28346fc92690122163c22492c3058e2ca204bc0090072022427f84810ebe413c369804d193231f44ff92cb2072179c07b82cf052a2c6c0d68721171902260268d7b0035013601c8009006e01340bf8185046a02243948c4481131f641658a0c809b013401c800905a600e401b81430036002426a8693012e03b40c893fb02363c1c0448962809b01340bf804d0072002416c84810ebe1b4c0c28303058a1eda16cc037001200e40268c95058a0b62026c04d00720024169c1890e520282076c12b02522a5a050c6871549025e64a82c118b5013601c8009006e0134240875f0da61be4a4987b6809b344c64a8a291576025c62d4039807205fc026403981da013400d9345014203b4026815900361974004803700722aec5528abf09021d7c3b4904f0d7601248618a6320ae29da01cc0a101da006c00480370f0a048c01c8d55067232f201cc039198103b600480a10ae200dc004801b009a03b4050823509021d7c3a0875d209612d4a3e833f0fde16ba076c0370012013426b818909021d743af87692096413c35d836f009203b45448aa514c624d48618ab912e629da076c4810ebe413c3ae904b009a0024a3e833f01da112211ac4d9198102860c4804d80360284950804c835302244f88103144d022607f810118b1013605084d5009a064400d869712190136050801b001201344f882cb141a0c8c34b913c809b002401b804d011212043ae875f20961b4c7078234811333043cf8aba809b028400d83530cba002401b86970646340c240875d0ebe412c36986f91c1e35540888e1905a6257405d931b18b20224256849507ce480c2fc86090a221f1c026868e8143006c32e8009006e028468184810eba1d7c3b4904b209e1aec0d48a2b141a))) (q (q (ReplayFast.packedGroup 6 0x1d7a09dc01321d2002400982d502760db4a4984410ad608dc213892517f515ae6008bf5059e109c57f4441897e136c3b486bb0ebe413c2b5884b088115ae60088f716e90db653a8a8108362a0a09dc32710fe042425992a510621f2ca39813b097e20c4a4984db0eba1da435d856b04d613641b68c0311ee2dda1b6c34506d904ee53a8a8314b604ec1f6c4bd0fed0b5600492a5064e056400987dd10fe042453c84bf2926136c3ae875f2096413c16a82370f0a43742a8812300d640dc1f6844180922daa11bc4bf09b61da435d875f209e524c5f4823727ea0b3c965858f10e62bca16acc0108820b522b5c23717d1133e4cc949313b912763c889dc87eb0c5c22e4299815e16a496187bc846f23dc5b4404d847208dc1f84013802601340c28bfa84f312c44b041f38bce4dc2026c185009a004c623408d8a7a0fd47cf404d809a004c0464199942e272c509804920fe1202046c08d001202bc2b58181053206640c2817f082e07cc0c2849d04f21d7c82786d30c0e35e42cb9268893b134432e815b108a1894267419982fe06140468299030215ac0cc841704f21d7c3698ccf1b1e332220bc9fb058e26da14cc18103da18220ccc08d0ad600240bf8185141e333c66487271b1e0ffc36d8cb70f4a47540cc42798902332a046c17f001206142688417011a18c43c28551083212542fd8131199605e40ed81cf04f2170c303858b05321ab414e408d830a105c0468ccb02fe002413c8ccf0c0e05fc0c28a0f090216643af4279897612043af904f199e283c2ac8049173d023620b81ed0012211413c8199011a1274363875301b622ca24ec845027204cc0e791830c22189426892bb042a356c22d41f3990a0b1c598408d830a105c422800904f206640f68b2b093a04e4099808d039e0bac0f9449d8d8e1d4c06d8d5b1f3d02360998139039e21140bf808d05f207ce0f9849d0c23038c1f8449d9f3e356ca1041f386b2056c14494af03e6356c1004227836a50e2046c4d106b219740ad8305093a02342c590bd0d8e089c006937e8c1306b41078071228a14d22fdc6270925127624e92708b5f0ec45ea4599a09e1b4c18d8df91af219ac048859781ee17ea026c0130d620132172c4ab0b2243e2026c18519a10086a5c8bc88027004c0108bdc80270084026817f004227cc010859905ca004c2cb8c6285cb16bc01082e518d2430c38e873d09023192172c0210b320cdc2f882e50202318a2f8c4d10cba056c20890bd07a21894422846b0b86158422d45998b3216be010817f13e51666010859918d51066065938680430024010841902fe278a20cc0210b5e10642f886110c1117c6268860712221e142a88627092a119409b85630926073c2e182990b1617c414e46098902306a20cc609083218463af86d324ca40e2304c30d0c0e244420c875f0da6413c0b49039012203dc4a08c1f27ea17ee2c793708b5f00843188910883335ac6104097897a28d2010c021012e15ac04b841786521804349867121ca4d0c20b4097812e10642d785fb0c1205fc861871d0e7a18362408a2e8c1317ec0bf83372186228c38e858f0e7a06644c28a1c8bf702bc1b885fb21861c7439e8481059e2d3a2fdc15b0cba13444228625099e0cdc86182e511461c74080858f0e7a06644c28cea8bc7101423b939e8b5f060448b4419812e106419b817f146605fca4789ce88330cdc20c85e30b5e12eca478bbc8953101425445f18d6a1ab22f1c5af097634922d7c3370fa51066268865d066e056c3128845099e246420c8597866e0b8220cd48f17750666312840508e210642cb86c7027206622cbc40501960662012c0251a3d133e85e844708d621f48c1915a88cb04c4854402180421194418800888cb1194267817f1469133e19b8bc312020b9447e871d01ee1cf4240879b1a4d11962cc817f097a16ac27d40218b2e16bc010817f1482133c51e8481058a1d7c2328a08899f05fc47d4021801216bc2cb835d09aa008435185c5045a178c26790c30e3a17b639e84811a4d178e19b88fc8bc321dc00f44cf899e181c23588650822111c410864b027242dc22d45d58c0e1054086945f22d900862ea8d330c0e00841628cb48bab4c7436982c50ebe24542408d388b5f16640bf83871465165e0bf83370b2e273c2ea948f1481165e4eb80090b5e165c27d8bc28b5f16bc2eac90110f21c5a2d7c9010e3a1cf4240833705ca040407b8d27086234822d5c30b139d165e25e8bc28b1b523c5bf456b86b215aa290c30b09f5119637780208863181c9a443db89621f2a199c4ab0b210c469b5907684570c441a0822a84f7074c1a786270c5e504c91392250566068406480cd01e215ec414801884f3451c280907684a311dc87183d107e24d94003422b8436165432b825104f208ac8d042518cae1bfc13d911f045d01c6872863d2389019603290c100e10776a448eb0834b45948ae8610814729ac0d28a8e8067028c019858d0b5212c4a464033806606140ee80a304a200cc2f692ce847b029c8e44033814616340c4852104a216ac3aa8597100a10c42328d75191608f417883330f6603dc1ed82c714aa2d8c5ab803316b50f6e9468143140a325c54f8ca7196632ac26293770cb2103c76983db0dbd165e19681ad06ca52648e082f30bf641742cb87e08b571a7c2c6459781be) (ReplayFast.packedGroup 6 0xec6851829485ff512c94541fb8aae50548dc8f850b7e193c1dc90348377439c42641458c0a17dc31b84b48233056c13b802509aa033c0bf818503a20464135863109d64d9c0a284d10f0a154431384950262074c2dd87bb039e073486e86ad060e0a740dd80e510d24b7a0ddc7dd09aa0fdc202847b0ca215fc9b680f709be1d7c369816703320b3c4dd414584d607443518329096251cc10c84d88233051413b8025019e046436387dd03a205fc1aa80bf03f616b49ad84d307fa4a3c9a5414584ee009408c8ddb019e1b1c0bf84d503760bfc31e86430aea15ec1d8801f04de4af43578811028a03bc8ee829285ff033c36383fd033647140d085f7257a0bfc328814523ba15521fed2ab21aa00f487341bb84ee009406781190d8e07440bf835526960bac0dd82f90c864df49bf41bb84ee00941aa80cf02321b1c9a582eb02fe07442908ddb0d8e0d5495e917d027204cc2de81a107fa07140dd44238ae646e42ae8262840b038c3dc411984ee009426a81850d4612c430b842306aa51cc2d180cf09f21674300832903a205fc26c87b3110e0a449be8119040a0ec631e857505fe007a102c0cf0c36135423d835502fa12440c2817f0ca2184c4248549040a3a4c1d880e11ed63d847b185cf1eb50ec61f783f709aa11ec26f8e930eba1d7c7a287a70da60ec4095859928e2323a30dc4050afa020c1e2461784ee00941aa84d5030a1a8c19484b128e6168c06784f902fe221c995455586aa056c32e8231060a1b1c6af847b28be094c2aa93b68853070426c928f0851182625790bf052516be8ce83fd05f24df209bc137272d0ff61fe919c8b3304ac63d45979e5e3d7a09bc1d30ef204dc09882230b220062118c2f904d608c22c8c1b326f60a9a2bbc1d70aee0852290c81126fe12be17c84ae896b06848e2444f863a4e52211c0cf06aa42442a4825920e241bc2b0830083a3033c1aa815b043a0c9401680af245e224a05fc1fb26c9021e2028491089e0fbc06f81fb09a60f1202acefd1dd240cc7d887c5010e01542a980bf03a1052610e832502910ec667a8a1f07622eaa1cbc2230d5909962089372827714142808634816f108c7404025804a022408880b7002602240128265072e09ac0048279063a10fc240813b0eba1d7c6d387a7096a148496c89ac8a4309ac9588347063a056493c92b3031a171a25ac4810ebe413c358804914dd0e5e18e8d6284cb002405b80130112009413c8d7b053212043af904f063a0994358804914de43c43c889ac85332a8416f8adc84cb04ec3588ad12972254a10dc9ab159e0ec453641f38092299a0b4c32710fd02de01280890026086c13280b702d2044425d84810ed21aec19b90c30fa626aa0b4c7cd022212043af87690e821aec167832521860b145678a570e2a2a8205bc009016e04442408aaf133e1d7ca5c831b0da6413c554816702d219ac33480f7012205ee2c781f2816f0024192843f0f9a02dc93c80f70222120455483970ebe1d0491685e705321c543c285510bf601ac0bd42998d9a2a52132c21b002613540c882990011086e01280890026086c132430387fe32ea132c11109021d7c3b4904f0d7650945308049155d086e00984d5032200940448111096a086c30094730b1e0ca4012808900260994135829103460e5c18186b114dd0e5e3588ab084cb004c04484bb072e0b141324397952a0b7c558426594be1484551421b802613546bf4037a85e048c69c949311320e5c65640258112009401b821b04ca0c740c48d7b145e349c3f587ab0f223492132c2790011086e0098089004a00dc56280090b2209e45de831d1a4a0c5c10d834102ae195c39087990f421e8c38687030d72099433392fb02cd16460c48a2e8ad729044ec83211445112669985af148100de0128449006e0222029c4bf09b61d7c369949319522e5c1d88a06806f06242eb8053006d043e2a5816680a712fc26d875d0ebe014c18e834704d646cc6d38a34806f043c13c803680a7524c4728053140107e60fb81f925124dba267c5b91595112601280890026175c01b827902760624358836d806e26b41b68ad1095616444ad90f886db363c39386db07ee1e94024926914de0b862c7918682771ac456e4025801200940448013158a332c09d884b1a4904ee41887dd0d62448c1858bce804b0224009813b006e0b8422480251096043e3588d2c804b0db426784bf021e212c0128a32821f0c9493c810f1096245a267c49d10962f0224ec30b2245112641887dd0d62448c1858bc2870f265c02489aa85c311241708ac9070e2b2a170c449066e0db424e8ac305c2268a24ec337093a0fdc56488a30b1e52aa24ecac911ba430a224c8310fba256c56584fb0616299209dc0370026022409d8aa6888302f44e54095974a335c04a8a16827704ec22044478b720a7a220c8d519a10b56413865082771f7433c84bf06da0b541928ccf19921564507813b10fd0db62668625088e1044235887d08b642dc86342d5897e333c5ce80bd923e136a04dc59506321122029c341097e50bc7fc84db00a602f43af904f0e42026a11bc3ff156504eea49832719a2043c63f408997ba004c09d808904f235ec53c8189183e12fc26d82370ebe1d7418e834704d6150c8d989ea846f12fc26d875f29260c7424e84bf2926136c2678b690f2e)) (q (ReplayFast.packedGroup 6 0x240c087c31b021d047ea498b9680a7014c48184bf0ab22e44093847f12ca146208cd2bd02ca09dc0128115023e046425f81990c0e4d4c218856b01ee48e4a3a4199897e02f4029411fa57a09dc012811f023313ac31681bb003e198408c411f897e04540cc860726a610c407b811f06420c642a581671439047e0d986d1023d06ce825847f194106660d0805282cb0c7408a800b033205940d98a69132e29b424184808367520c05e8ad513562b7424081b30ebe05be22286d307e905960cc826b063a04540058277004a05bc31684bd011606ec0b2928b132e29b4303855914cd06ee316826b063a1814a25888908d6431a0ccc00b022a0664a4181bb017a29a452f82df14dd06ee14c8ad4836748e410d81a1863216542314199801604540b784bd0332265c536855905ca299a0ccc4bd02cb045400581650c0e4d4c21880f7046e1374a5e875f13561b4ca3a416f801604541b68adc82cb268c56485591585045600484b1022a09dc01283290c0219dc2ce851104f21f740b7816482fb0ce425f84db1aaa1da43a58b9282df05bc16284bf09b61da435d88f7171d05bea498c7e82cb002c55382c50d4e297c1f68aa2828b413447b40c9882a220203dc40500f5027e11180c907a6027c047413b819a13e209cc4bb0f7d047e25f94752926281c19089fc823309ac1a4831d0df61fe40f081df026a1a3c0e78000822b1404281840c821b09ac0e380350521002e0048277004a07440058008815312f4143400b84ee0094005811f02fe0614067860706aa135408a80a902760464363823123a204e408690e5250e068411392ab23ba42fa086c3550c0e033c08a84ab028a006420a810d087505168ee9275044e0684342852a827309dc012934b05d60704a3185af05264ba403580f71f3e26ec400935f026f48e40b3411986aa181c0678115027602a408f84ab030a1a8c09b811905f209b4257825902fa07542488019039e023a08cc3550c0e033c08a813b023e04640869151052a0a4c175825904be43440a24119819e04648ee813882330d540ad910105260a441448223003201e408c413b819e09ac2329367027305bc00c4137826e0dcc17c82eb027504de0fd814481530d5430380cf022a056c32d83290eaa4dd430c86d9027213e421483050446006403c9275015242aa08ac4ab022a24f40dd81370876104c030411f88d6099408f41459f0a193209dd28b05fe04ec941413984da175209bc115268e4dc208cd275015216fa068c605028a068487240bf8d36113a054c1d70aea0852005c0090232002c13b8025019e1b1c1aa928721ca068496d88b9102205fc87392ab03a208c49a582eb26fd002e13b8025001609ac0548d7702f204da054c11909aa09dc012815b001602fc0c284eb0c62067c1ed80d1027202a423d857f0c0a207a054c0cf02b6067c202816501520efc7ee40a9819e03947c980a9013e190414e918e82cb499c6f880e4827304641ed8277004a056c005819f0c6202fc0c280d109aa3f7c7ee820303fe11ec74d8f81080a04ce06f886881a320045a689bb09b64d7c6a840bf84d60d540ad832701a2025688081cc810f191c14a400b84ee00940e8817f0016021c04a84d50afa11ec08c8fdc812b15ec2ba8277004a033c08c83db089e0d5495e932b027204cc08f8301039e06cc499837307ee16d426f8fdd0ebe191c369829501ee02fc1348094817f519c81c88f8812b02546bc8440810f002c13b802509aa046422780cf07b60d540ad8087023e02fc32a864d08f6184c04181470aee0854048809f0c6a075400c81f902fa10bc25c80f709b61d7c3698165033217bc47c41f98122101413b8025019e0d540918609060e0bac1e2837306fe16d40fc84bb0e6a112a0fcc1f9097a0aac91e41f989b61d743af87a70da619ec92440bf810e0f6c30285f7017e07e40eb83010c6a007c329847b010607543308147042e027c14586e883f3528410a411f819e0d5499581390266047c0b7c1cf072d021e03e83e8801705fc005405584ba09642ab8300801709dc01281d102320f6c13b802506aa033c02a816f02fa4cac242808703f6002c0e0c2f905d60bfa043c277004a033c1aa811900aa05bc0be84b9090a4cac0c283db09aa1954326847b0276136c3af81f9210a021a0b7c16f0382204487383b08383033c1aa81390266073c1cb811f233a06ee17c82eb26f905be32a864d08aa04ec40881ba80ab09dc01280cf02320d5412581c10c72191c0b7805502fa1214248820525d9015602a806b0879015602a80df227e52ca0e0c277004a033c1aa81c102fa12e4242932b0c0a17dc08c818507b6135426d875f03f24214043847b0ace194a0fcc277004a096417c82eb03f20ee20e0c277004a1814067835504c601ac0f5856307fa204485f81c1054e097a1fec277004a098c03581eb0ac6033c1aa83fd05d6097a1fec11907b6098c03581eb0a164d9409981cf0c2242943298471210a09dc01280cf030a0d549a580e505f20fdc26f875f074a0ff44fe82c514150ff6369935f1b4e4c6c67c43b98da626ec5a6935f2635098e13b8025019e0d541dc82630a410ee613b91590049098e13b802506aa033c0998139039e181408c818507b609dc012934b017e0be430881f901ca26ec5a683f726be354426f400b84c6108c0f5800b2706) (q (ReplayFast.packedGroup 6 0xb1461d4231819e086e16785d2842f042c06881af0272085c16782c5148e09ec54242178f3e27ca0f9ca910f3e27da0d7c0d1035e05fc54541af81a2052c0858009014a04e419c81e282f71e7c4e3413981a204e462340a586ae197425980a502f9052e08581af0011042e068802500262a2c0858025029605ea0f1c58d18d105ee068884b18d1052e08580090d261e7c01280d113e60b1461d886b03c5042e0688139004a311a068c2cb001204e4068810b035e333c23e8cc9095603fc06985e70fb21794665410b81a21f6400481390216052c0f985f11995052e085814b01a2383c369875f0fb2002409c881719961374436811e8297042c23e81391991042e06887d9021604e466788631995034616580d10272283a085c17b01a30b2c06840a586ae12cc056832b029637944ba821d20c6042c8eb8259014a47e20bec32b029608743a6817c82771204207842a81a30024068813b0023189426681590cba104485e846b08b60f441e9887d002202e42b0943710fd04ee09c813b03e711f4664413b8272333c0688277027221ac47040d182fe0342088c40504a1034609d813903e6332c09c84810eba1d7c825904f0222012409c8a6101a209ec1668ae0822312043af904f009229840888b6a83e704ec09c8ccb027200240568315065612043af904f0cd6163c8318aa702222fea09dc13b0d2a04e4667413b827207cc09d84db0ebe413c66791fb199107ce00481390d2606bc0f98cca83f7052c085895682f743a409cc7710dea002c0c485d703f6085c0b3848102721d7c68b89c682cf002c6324139830a00242eb813903f6002c10b8559063612043af86d3209e37e40b380490cd619a404880f702f62e0210bc1fb001631a20fdc5d7031207ec18a847d043618342eb80090312085c0c2875d0ebe412c82780490cd20e1c4e885e708fe12ac4e490451ae649840ef8777091e10ea10dc7d91c1e1b6c3d28049177907ee0c4821703f61f6410d4223843a0c7c83d82ed1135085e37a8025042e004c04485d70446319408884810ebe413c024877114b9088e548811118e1085e0c482170446175c51742238446383c36d87a5042e1c842eb87711779088e10b821b8bae349210bc185090206243ec82170d361d7c8278049043626644e29493033a277210dc75f209e1f640888771070d085e3ec81891465081636987da8283017c0a041ff81b603020fdc1fb04f60b344dd41fb8582281a0fcc2e9290d07ce012843f11c2078e768832f10fe1a5408e8777241216746fa8539033617cc8678029056d04be097847707a20ab424441d7815e16a4196906283ab101442d41d18fb207443ec868d0596267a0e8c2cb1431073616589fa838f134424a41c18b723342029c53700a502360f7808c807700ec30841bb8a0a0f9a0d9c4bf04f906860448be2804b09dc012419981162342052c257014905f63c4811a82df07bc4634165890a227a083c313020d05262678a78820f041c09bc4bf026d04ee25d84bf155503a625f84db0d6203a208fc3ff196d03a63ae904b26ee1d7c369831728ea14fc04980e92096055c001c659068a065c0014115866a30ea084c36b0a85034630f8ba080074ddc001926c819b12fc4ad407b8bee0342029c20700a9008632e835725460c94057807b05da143a005c0210016197413b802506ae4a8c0048053048e01ee192821d015e027c0a48245113a04ec00c400b89aa09dc0128021009e0024005819121e200840048277004a0c9410e80af048a168444e905d013e135402788310d46014c25992790d1201ec17b881f08f6033495e84330bc219340f1880c80a709dc012802109aa013c02940bfa3c622647fc84f7285d01ee04f8169015a0bdc066807a817b0b3c4e0405380160642010c009017a014c26a800b004205a405f811f29260424952832702b2045413b802502ca0d3c1359101039a043414882230032077c8ff8551218a048c79e86a30c260634a4e81f7225206d457788071665059625f84db0eba1d7c825904f00922e4ca3e8b8a823f02fc010805302d2042405e92a5064e056408a811f001609dc01284d5069e09ac88081cd021a0a44111801903be47fc2a890c502463cf43518613031a52740fb9129036a2d9208fd49302fa321205fc277004a045401080bd00a621d405f9493171e01243d2874b18fd02fea498c85093a2e5a05ec00b0042014c0b480f7128e0c9c0ac8277004a02f405f813909b61d7c3a0904f009207cc5348a61058a48b41678a5f0bce290c1a7826b0116440414881b5031902fe0058277004a21d415d8aa6817b0084005805302d2042408a8aaf14da0c2c05e813921b20cec19a8add15421e147238550817b002c13b802510ea2482029c1890043002c26a8021032100de313808a804309dc01280bf063a04540b28053006e008405e8bcf17aa276424094930ebe150c5cc40bd868a02f434689d3021e03dc2229493172502f66aa8bcc804312fc05e868d17aa00844ec40bd979a274c2ac8bc4806f014c0b284bf022a00dc05e811f009217b43d1411f948234e424094930ebe05bc65a40bd817a34e4a5b8448806f014c0b2811503420d146aa803682331c4c061405382ca12fc08a811900a62f544ec855905ca2f22029c4bf04ee00941a4805304d646cc0614053822a014c21880f7023e) (ReplayFast.packedGroup 6 0x2c8a131c009165d097e0048b60849f00244ea424b80122852123c009147d08de0048a20846300244fa422b80122d8a113c00916ad086600489be842f00245a3421380122cf2102c0091a5107ee0048a3083eb002464f41f380122d420f3c0091825078e00489e683bb002460e41d180122ffa0e6c00918cd06be0048ad882fb002467e417b801233820b8c00915b5059e0048d1882c3002469d414b801230c209dc00917a504e60048cfe826f00246774125801224c2090c00919cd047e0048c54823b0024604411980122eb201cc345098a0e143d586df1b8e05cc3098038822b3c7c795839d1e49043e307826b036a089c14a830708b9042e299917e820f129c3e741038cbe198400f40fd830e062c083857901fa063c0858103059e2fea085c7090afa15e435e857301fa079c083840908f21ffc2518699031e042c08781150232333c1618ca082330d042c988a3141e332418d834102024c6c36886d320961c646b290c3199631fc312821302ca07248bf8f0e822b32441618cbc821f2a9c1618a988217041c0c781038afa2cac5a981031375041e23c87d4820b07247d041038afa041207ec69901fa040a082c6630d7a1c240b0847908121ffc25182c516362c7c4da8b25101641b498e401b894e006a081c357234d03f630e921c81f700245ca8615179503a60048ad315b64b6453f40d180122efa066c009158d030e0048a21279a33da05fc157045502e6252842481670024694916f18cd028e0ee80a320420ea480040a3875a518204bc0091746501c62640898012028a024c0091999010e310812080371a742834013801234aa005c5b917f50026005801b030a0124004841b0086311a004c01b030a010c6348049097a004c00481d70112010c26d87690d760afc623408980862dfa00dc04315160124044801b097a0c6c0aa80130496043c2a580fd01f237e400180c281130124044801b008603a45bf40898012010c00981d718d1012602181388037006c4f98043809212f408a80890086025c00d81851345025e160801b0399012602180d10092383c369875f09b60b2c04b81850199025e06882688113010c0448097097e055c009824b062604dc26d810501f61d743af80030409025e00d89708113010c0a58049803603441608a088087010c25e81150091000e82580028093010c0248089012e061425e80090036004c4d5831508c6136c2c7875f209e0e1c054c0af20f5025e0218013097a0462044c2cb0036283a024d3fd0092004c04b892d0111025e00d90e88113006c1658a1280934ff4009801b01a201241658219059a26da024c01b01a20742021c0430626004c0688e0f01fe1b4c09b875f09b601244968aca8093034405440438036004c06880431482012451e892d012e26b426d875d0c5a412c08382cd1385012618a80d10036002400984810ebe413c33580490b1e2764057907b1432074416782191385010e068801b05964ff450c401b803602e405f833b0206010c00581e2803702fc081808901a2006c0568013096605fc0fd80b30b1e047205fc10302fe002c02180b901a231e44258a928113062400580430206022489380b90ec2022405c8043001605fc05f40898016040c068801b015a12cc009817f011202cc1a7858f0216047605c8043001635ac3af904f27ea2a44a498c40821702e400580d10ed5040e068801b02fe004c0eb80b90086002c05f810301720c2c3b0410381a2006c00981d70086002c5bf40bf81a22a4c18491228173002c0c48c4700870b2c0c4810b00860c5425e80d10036004c26d84630ebe163c82786690bce02e4056824f023e02cca5e8b9c8173163c021847d01a2006c0098595015a2e7c059c32b20c5010e294817f0206034400d80130086333c056809f065e02cc36c81f50bfe414405c859d031a44dc00f8ccb08d620e41c691608087004c1a7810301a2006c259800b011202fc5578aab008613fc09d40bf82160d1400980bf03a60b34595410382160b04081817f0d1a2a52081c17f0206042c068801b0966002c009809f015a07ec08e8aaf008607d405c812502770b34525411d81a2006c0568823023a0444181411d815a17fc127811e820705fc664843f0216002c068801b0026040c34685e7155e205419785a30b3a21fc166818d023a292c3bb9226821703440c48cd0820f0d3c0b8408992ea00d40be402588ee0b52009c10b004a004c1658bfb004a06140838025002602240b382cb141d042e0c280248207040c09d4107804a0614085408982fe00960688107004a022454184bd02f604544cc417b820e00940448189059629d20b3ce0f10f21b42012c6b10049045691c8e0e804b03440668107004a034454984db0ebe1b4c70782cb135a06245584107820e022408a814b8626052a08ac10713c6062404482cb17f5041e3588107004a045418d8139029703fc09b411581a2045451a413981a231aa083c6b1027203440838d2d01a21e7c9fd8cd0820f00940688d21020e31aa09cc6b10272034451a413991aa04560c4810b804a034408580d119a1042e1658c6a81a3002c0a5813901a2085c085811503c5042e0858139029603440d7821703e605ec067924f02ce12043af904f00922dfa0f9c0d1058a0b3c620827b162505ee54581f30672523c0bd4217821604e410b80d10462))))) (q (q (q (ReplayFast.packedGroup 6 0xd540ad802d043a41bc838851b00520b8c183905705960732067c3a50b2a0c6403d80cf021e1c842a2948f0f4203dc16e833b0e0608bc0d1827f0576040414a8607072d043e0bf81fa819f05fc0c2824b074a165411481850ee61c8495a83090f46024435c80cf1b1e0ee2067c07b0066044402a407b819e1324087807b0436046422a421b821e132410d82cb07fd086e16284c880f7043c264817f074a01ec10d840d057a08c210dc721291e1e8c19a86b91c1e0ffa03dc4c9074a1654187821b0e421514a4787a101ee0b74381807b24320a5210dc4c9021e05fc162840c821f05fc08781fa82630b2c118410f819e1b1c0198185038e13440bf865d06aa056c10d810f06620aa40988304844f044416c41318f76483a087c0cf0d8e0e9426481c70436043c04f829d044e04c4128c2cf04ed089e0e985910ef104c606786c7026210640c283a5099200cc0e3821b021e073c2da85950a8a1d9c167810107ee09ec16c8251044d043e019843b24d215143d1810101fe1ae416781cd021e09ec09e8216821f0a2c13b81d3021e020210dc0cf043613260c2804889830b3416144bf85820b0a25ec30b059e097a251c31b094600c2083c4c708de041a234c5b9242a49f48e384690f5500c62628659006112ee2d3912089070c3c24144b98aa21a8a25ac1d1058a104a258c0fd273614c205cc407017112be1da8ed4895703143c641c1838220ac276893689471314834449d9ce239d41d38e78892b03b40938aba891f0ce4a534489a2ba45fa241cd610fcd070641581c107520e6c75641c19d460e8c7f8400b8016070460142498946132405086250ffe21f44618248890303dc2a2447f8cba1b5ca16860287fb0b2c0d042d9874a015416c81cd0596012216cc04903020b64068827b291e0cdc0ee43a58066081208cc6c706b219740ad821d0e3e4d2c82e88eb095d018616082ac80ab06141af80330d460d5406783fd20de41c402a821d04b2018408c42e58b260b2c17241198bbe00dc1d2949b081604647ea43a58a2e43441d2405580aa00cc35183fd20de41dc10282990b2a3f9a23ec5950a890ff62a4802d00661a8c1fe8fea85330bac165829880ab00cc02a85b5089200b40c2854907fb112410282d903a60124068884103e90b6602482cf03e501560c2805505b10d7e2e280330d46004c26b81dc85b300cc35182378b8a3faa02ac0330d463fac01980370d460d54067906f20e208dc83b835f04a60c0402a82d907fa038c1d243fd9fce503c7ef435f80661a8c01b835f237207cc2b78fde86bf033c3bc834b80920c1e16281f4846f087419280611126096412080e101be43443eb42138412015208cc3fb082900de0c3815b00ba08dc08e803702320614183835f20ae0b2c08f4037869608dc08e847d07fa11fc165811f059e00dc109447f806605f4376813888fb06141628306846f00cc11b435f858a0ff211bc17d06be05fc11b834b066e430ca4787190eda04621afc11f030a0b2c183434b830a0c1a0aac1b7115900c60aa85930061042613b8aed240e2b7a07dc0fb08fa481c5e6810913ae0d2c0c38a6c869711f490384c109f62dd419d812d172e09ac1a791b303071c5c1af410988fa481c5e68109030629b40968b970bd60d2a084c10908fb00cc1554109a40e2f345ba92d903061ebc53686e5283903ee084824f02fe042412780fb03160a9a07dc109049e1f9c18784c509f60cec38b904b0f4e05cc8fe81230c2611f48c7818b01f511f60c58424821311f423f8a65061e0cec1af826b0e2e042438c447f8e8a40ec30a8b8e88fb061c068424f88fa265c0c3824e88fb093c23e818f139511f623e89d908fe1314127920713ae13ec16289c5139217ac16789ae88ff0b2c4e3447d849e132434c920f12f903e61a4831d04d6025414840938a720a42001c721256a15143cc809301f2000a23dc501269d11de23b8f0502a23a1223bc14f029a39ea238c4ef016d11ae17e8035051d02a60198189015206bc1ab858f009e1d6c19044658ca244dc2bd822485af02bc1b841b5836a0b5a231ce93042a3e7c109445d8532115616282ac832f0c9418286e90eb2029c1c741758b261512018c31b1016151495a87990062412c0cb8173123605d2227c1af06ae202c197444b8b26079a061c17d0186047a1c7c2e925f902961c7876f0a3d008601080a48013002494b444980124f2a019c0090065111600486c288830024946443d80124fc221dc0090d9110c600492ce885f0024928442b801232aa214c00910f510960048b728847002453f441b801230ba200c009080110560048d04882700245f9440d801228121ffc009187d0ff60048c8c87eb002464143ed801232c21f4c00919650f9e0048cf687b7002465343b9801233521d8c00918450e5e0048d30871b00245e54387801233ea1c2c00915a50dce0048d3486db002469b436b80122ad21abc00913510cbe0048abc8653002454f432180122a3a18ac00915590c2e0048cde861300246614307801232e2181c00911910bae0048b8485cb002462e42df801231b216ac00918dd0b0e0048c4c857f002463a42bb801231da156c00917290aae0048bd0854f0024535429980122e8a145c009178d0a260048852850f00245ad427d80122c4213cc00915f909de0048aea84d3002452a42658012) (ReplayFast.packedGroup 6 0x23e4038ba8811b0c7489d408b813611a2044c50d032d00ee193815904d60d4c86e8633118243fc15a85630076162c03581e9038a06d41484081892a03b464a407f831e0002039c1030d1d00b601682ea8003022c0c2807300fe000430986270c5a020416a82bb25f21ec2040c189059a0864115852d050d01fe19082cd04d101ce0c28189010200cc04581d300fe01cc1ab832128360a9a039c08903a60d240c480010116488c12382bb01fe383c36886d50c4218ac316904b08b20db470c81290176054c12c807326460c02044c1d32089020601980010102097c0c281af2446189c0b040818066022c16682be80ff00041a4831f043a01d483980d90abe41ec44e822322fd011e10e8434804b129c01940018116063c0e6818f00660614000802500fe48940238e0f0da21b6c3d28721054e1c4c1e7813a80ff063c0199113063e0364831858f01fe15141024025831e000491281890049011e166825e804b0b3410c4001869e0624045803b004a00041b28185031e0ba419182b3056a074c0238123103a097c13b821904fa09a470780ff0da21b6c82587a526ee08ac87080c50eee16540de90ed0bce0c443a140478116063c01ec2cd039900b62ca82be800300ec0128363000100961a791de8003063c019803b0312022c012800f005a00040e6804703a60b3401e4047831e00cc045834f0312073401d825901ba036c0238215041a190c2ab8045276e192488881fb087203fc21b80c2808f16c401e8f9f235e10ec744403d84be09dc10c8773042d00ee12990fe8003009400781cf000200b4045834f008e09643bc81e1007606fc28180d280771de41a782590e72063c01981850b6a0624045808101c600f401d807f0b1e50542c080670efa030c34d84450ade3de414f80888103063c01980e5080a019c3c7869b2371019e12f82770432506c13e4047804a003c0e7802d031e00cc0c4808b01ba036c12b806707e208342c79415011a011c12f84810431019e8928215282a0fc2016c18f006606142da834f0312022c10e850d004e1ce4831823f113a224c2c781ab010245fc05d80a9238e07ec0168160804b0d3c0c4808b00ce0be41398271022e0064482809f04b20aa43bc81e1012a009401388b6804b063c01981cd021a037c04280f9011e0f54012410d8b6210ec23b40f9806603e2012c2ab049e4f34012828a81f30b3412f82190ee60b3410b4095831e00cc32190bb0b02090404a80df011e0f54069c69b0b7d02563c7847704be09dc2cd821680cf019c0c78033030a16d41a7818901160acc15a81d304ae094c09185b3060a1ce432e80350fda03e414185e70c86025406f878f043203fc06940f9864249f415d40958bce160424582ab049e4e4c175408b869e013c18e826b031224340c78033012a03dc08786fb0ff2022c0ef80f904a604342f3919f0c86034c3c780df007a000487391010e72183c1f540f9821e1bec0ef8185012a171c3fc826b063a0d3c1a888392716011400080f8821f063c019890d030a06240278111055e043c155824f054e114c34d813a821b074c0ef826b0522495c0864111812a063c0c2890d069e4c2c31687771e7a01b431f863d0221025618e890d04d620bc18e826b052644ec1a786fb03be05dc04a40d384be034c10c4111878e118a087c10f04d61fe40c7818503120c7408883570b2a151407b882e822309ac3fc818f03120c7434d882f01ee044468b8368822311f4123410f8ff2063c0198185035e043c34d8160821f184c1a28dc70f5e18b43728d6506e5042e16182c107e9041608281d1068605ea082c33b066e052a067d3cd0582103204cc595054a19aa02ac5a30c1500a626483a500520cdc02a948f01a100a6014809902fe078a04cc02900aa10941d2948f074a00a402a84250e421e8c35c87a10e061654187818500660b742178233012202640f3931d044e0ec2063c6a300e3112411b4055830a01240bf805500520e94063833700aa0e940c2803300e21a8c014851d0a82059a063c1e30896031a03dc325047a06dc0d8823e80e305fc1d280710052033c217807b01f7163c451407b874a00a402a807100f6033c0f68185086214d495440cf80e2015401483a502fe060403dc13105ca031a038c05500520e940c280330612164c03d80cf00e2071c8bf817f0a72092c2a280f701fe11fc161407186b200cc0ad83f503da03ec11d82390a7645fc8e280710c4a12fc0db826d20ba1ad413186c725d23e7a07dc1ed01f60414038820e820b00cc24440fb83da0fd418481d10066098c0e48edd01f6042c1008f9901c60f8445d40fb80e214f2067c185019d01ee0c2807b019f02ac12583a500aa0c242c9849880f7090c1d2818500aa0c242c9802902fe092c0e8854501fe0b0c96186d704c60fd40f6810480ab1324087807b00aa032c0c282d881970b2c16283fe80ab0e9401480af018e163ca4d807b030a4b0c21886d700a9031e187866b0a8a031c3d280f70d76430c16282cf08261d9413c407b805206141af8029074a101403d82e1018f0c3c33585450f4a03fc35d90c3034101ee0c08185015e01ec0a3843080f700a40f684d106b219740c2815b018e032c06d8197044221bc0cd86910b86155c1088430805b1d6c15d40298992033c0c2807b0052117409d892d01f60a62014c07b0992)) (q (ReplayFast.packedGroup 6 0x14496982d500221112067c03302b6033c0bcc2c107d9056e1ed82c105bd047e75c81812029043e173915881db09fc79640d7824e2b0a034c26f021d015e0768b1705822c12028c32122320ffa025c2150ede030a017cf771de23de40e3802f07763a1c7b883af1ee601440258547023d012e0e3802f0776035a017c1c700ae3dcc1da8e87005e01a40a8814f1e123cec0bc9152805f3bb40e38ef11ef23dc429280571ee60ed4743802f02b63dd402586c1210e069420f81c506f1056e0e380571ee60ed406bce871de2080c7bc40579de20dfc061815b1de20dfc061843f1ee23dd47bc80d71dda015c77780df1dad035e0e3843f1de23de42a380d71dae3e2439190f30331071e0e38ef11ef23a1c0cb8f70838f3bc47bc80e31eea061c7b841c587c23b5c0a8814f1e1244fc79d41a78e7e069a0b5c16b2705070622081bf9e823d241268eea837b1ccc93d908a81df4504077829283770e5406140ef81de1aba0dbc717287506d61678268836324bc214813b08d20a9a0d5c36d02e250740a541a7873210020d2c39906f5066e1cc838283330e641c040018ade00020cbc3ab000106561d48000830f0e9c0004185874600020c1c3a1000106061cf800082ff0e74000417d873600020bbc3ad000105b6192883682cb00cc25c415b81c607fa092c4ad0249056628981ba82a70bbc2354139a40e00ca050c1030f0500ee16782cb058a2c0a00bc0170ae100de06285b2802300440c5801108de1a642668037027213d201bc153002211bc124803b02360ac417a823501421a64266862509d2038c8b2915d034a192c2ab801f0b1200dc22b844282a7004415882e7014211bc34c84a7099642248f285fd0036101c8a541398022028423784cd0c4a121c419845b00da04e48c14037899a1974008846f0c4a456c41e8461014208d434c8037083a1af401d81a50c9603f497f901d000100de01b80108273004434c862501fa127a008c03b0bae032c008827b02a5004601980110bae00ec059c2bf00660b2c1854011827200ec1fe813900520024019803b2186147438c8415039a413c12a80b3002207ea0a9c5d7007603620a4c72101a104e62eb8048807704e42eb8029032204e42eb803b0695051e13381f48273133431286990d7a11bc20e8139028e059427a41478c4a1a6423781390ca603f4050855705620b9c178944b0afe193c1468607083a08d435e818b01c622149c188a7041904e6312869908de0ac417882e7014204e432980fd0aae15fc30282968273189434c846f05620bc41738653051e03f41058001016e466c80e40a5a1fe431415982e9107d021634e803280370294071801a803301f403c8018803700cc8f6801a804b241412e401b806602942718025006602941969171006602942798025006602941968407010a006c0c5865b2112163c2cf81870056051c09c92070235051e2ee83d7002a430209cc12d08e1006e01980a509de00cc05284090002009419684f32112167c2d2801b0866194c2ad901c810b00cc27780a4801f003c00b8084804f009c467413182622862092c5f92359043674b814f1e8903560a4812907b9034e00e801701a902de09680b68147028c1e58000814b00cc903869d0ffa062c08d8781004a0cb4844810723ce006c05280d30c72191c2ae818728424eac06f823f21fe050c45240d38316046c06990910aca194c23c80011daa049408640d38236034c00084790781029601992070d3a15d405286530aca046c1e080d30001029608392070d3a11e408d800101a63b54052413787f60002098c10119b1034e06981a907f61f8a096c14d029e39da092cf9f032904860148190823f00bc29283ab034d04761928353219e189c0cc81e4823309f44b38264807b35d401e4115857603fc19e81270a4e450a088c1870051043e2fb82fe82170f24a1880008197032c08540c3878a0704000409f86ee000204ac4c502ae16e490a842d0f5a1c1c16d408f864e05b202ec36106c60c1201bc46704910006000805d196d00060c7808f006e0dac0008c89067a00cc0be8115143a1a6c09c84a3098a4b4c09681210e1e1b7c1c3833307cd023e01b836b0002322419e8127006605f40928115143a025409c808b098a04742e68349011d025601b836b0002322419e8115143a0d3413083872922023e645811e8003045450e803302fa00dc1b58125000204741a0808b0272023c8708387292235942a6811e811f045450e8125006e0dac019817d00020474045869b02710176047805d19e5023e04a813680bb04dc08c811100ba023c0878bae80bb027c02e811101860c3419d90af03050176061830d0222131427d805d067604dc6028031021e302a088c0371565017608c80c3061a017401b8ba9156602bc26282c505da13ec6448c0703ae415c0888cf104aa314a08cc119018604f419d948f026e043c6744119806e0ceca47933f0e2e412c09b8407026e2acc6788d65020e33b2061c0c3026d04560c5813682231eac36f92131b8e49b49bb85b501760a8c84c834f1911043e165920718a5043624e810d1e3e0eb4791410d87560ea479540f98252049c59040ed859a0b1c61a40d381a6045206cc0d9059e130206cc263059609f2069c0d31e520e6c79140d387420e9c78e40c38316287204fc2c51911025616286bd1911) (q (ReplayFast.packedGroup 6 0x70c01a818903f6036c03a804705da00a434d86490c7a01740ad826d0eda4bfc3d586df0892118410d4047807a037c0168047063e44f41a3863d21fe43140e1823e808f011c016803d01be232c06d8021005206441958957018a06341224047807a00a40294021805200f402380530022050c01687710aea036c06f819100420cac42c81c0808f00f4105857b005a01441a5831f031207ec06f804702b60dc40f34051805206341f18191063e0fca016c03d1be200a4016807d00a2016c029805f031244f403f8347121a0ba405882b3024616cc11884490b8a18e4a588f9680bf00a401e802d00b6014c03e803300be0864063405f805200f4016805b00a601f402f81350c5a0d7c482941280bf014401e802900663cf402f82e7034a21fc090405f805200f4016805b00a615ec10e835f01b6084a029c62706a6004402982b680b70d2c028803d01b6043c11c807080a301440c4803d0c7a014402d8649005200cc35180110e62050c13383670855016e0148033056e062435183530022014e15982710281014631e802d0aea00f42bd805121fe04841a382b3043a09c400f801901b6037c4624051807a192431e81fb1be2190c017803304ce0fb4156859509022292017c02900be427c14a843900a100b60328053007a37c4019802f005a14cc2d8847b282a16b41ec857f0b0e0ef41db921b00ce3e9c7f58fd51f8e153c02d819a80cf00f41df81fb00661a6c7ce81f10466097a016c03d1be200bc02980290066019c10b81f11b9e3e9c321863d1f460a04016831d044e51bc94782950e9a4bfc0a34067807a37c4017806503f6014c01480331fce3e84321863d0d3607c47f18fe504be09dc134822b0a5e17642a982a106361c9404d85b7039501960c4805388620484a4e803d00a602946f8802f0066019410b806700221a8ca54406780a600f46f8802900ce0c9c4aa913a80cf00f40528df1005e019c04b40a5896602b4019853308f616b42bf8585077a0fba033c03d1be200cc032802d0592085a032cfe70c923f62029c03303be154406c403d805200cc01e80670322014c03280a5235e428c2a892a503bd029601e805300ca00cc25e802903fa09dc134880704c50196029803d0052064403380ab1196019406e8551014a0464324818d284217441f14119a28a433a052c0dd00ce0d4c31380530149037601e806506bd03160828033097a15b42c788a30052074418a844702f5019601e80290322019c1a7802103fe1e548394053807a00a40c880670af6014c19580ab031a09140328021045d0196029803d00520644055832b00ce15ec0c6824523e215d42be803300ca1a8c2e080c503a20c540bd82d10b72053c76540c580661a8c1fe84d70025019601480110c4e18bc15b881b00ca102c072405380ce083401e802900a60d7c00886270aa20adc062921e80a7019c10685750afa00f4019834f02b209ec02986a301ba444408f41158052050c08b80d38c920432033c03d0695008601981ff0042215c4bb917e807b00cc069806700fe06640a4803d0472058201ec0d300ce01fc0c481fb033205241118029007a0fa408a86490c860d8c16082bb009e04ec2ca854501ee123414980b7119a096208acc8b022900f603f802900221a6c01e8143191606cc11b8118844700a40b880110d3600f40a18c8b046e09a20a4c18903f605240d3c0290199052601992e526ee1b7c82781490409019e0c481fb04464114033863d056e048c0ce82350df608c487f80d305660d8c32480ff0a8a163c0d380a5235d069e17e94210082069a118c02906420aec16881a0833b00a40198231035d019e8228033121a06742ed8067034e11242e28f3502a23b2a111c2230473004434d8116846f1a6c3b881a72611088e0c481fb0052056c1118235034606c411b4235841a07f4119422382b607ec0cc81e702b61db436f8029019a4ddc00941e783f600a40cc81e7042a13141688223034108ce0148269051208cc13c40d3831207ec0148349069a0d1c1b085db02b6034c11a82378846052c209842525a61b74390423583f600a40d881a3032608341348233811608aa0adc029006606bc0ad823182c20b4420d40d38bb6034c13c841323e20b040d040d3805211242e286bf01a64cbc0cc8f66845f1e549ec42178066097c2c98595042e526c13b41fd805e07c40fe8e8a844f18f4321837c844717344b383410825087631093dc843700a422081ab26ee0ca49ac8384843335dc3fa9396814f236c05380e4822f00a422083f8816700cc0594045859600a419040418e9a045c0228041071d085615d82c107d1069e1068215008a487a0cdc1a70335077e35181a4823f077c08f4211868a128a101c33909f908060c481fa83ff04444c1819083db09e416681a0831b08840c690fe83cf0ca416083208383070425a4031868a00c20f2d2b10141015e1628328807700ec02b411f823e3ffa087c10f272906067fb8eb10302403a093caab024e32020f1d0af049d07867ae81951ea506dea3e830f209606da0efc1df02fa061475341df9d5e06547fa41d7882e0b3c16289b483930c342d541c7921a06420dcc3250371071620d941d06e506962d8843b1fcd066601480cd024e07d20adc1af024e0fb2067d2cd12890146019815b019e0afc1ff82311b1e1b44014904b0642) (ReplayFast.packedGroup 6 0x340018001274e085200ac1dd074a069c009818903f60034001800104520054009818903f6003470786d10f4e014a00ac30308d20aea009c049001a0d7c0018045001a004c1a5800300024f6c06c400d802a0004006829b000602ca00ac001001a0a6c0018029002a011418a40158002003414d804905960044000800d0536000c16181b705a9003600087710695000e013801d0862000c006878500d61542001c02700060d7a006c001005a02ac00a800d00660bdc010807b28421e743228f1b02a23a6a010c001005a02ac006808f090a009c001801d006612f400a88db0f3a038c2f380210bf6041435186f31dc23f547de83e106110086013834a803b000401081ad1f0e037c00e402d8242009e016800300020084013890d04d60d1c8ca872f0c7e18dc310862b1c0a079489c86a505da038408540279af6062401381fa805b35ec0018001024606240ce81fb0eda1eac36f802d004e00540068001064a00cc135883903724e2c0aa402d805203a49bb81aa803b005400083250066090c1c7809311590056006800300020c9401080af002a41740d682f3003a3e1c0c48365003207ec45592cd05ae18dc3fc93df02b5007600a8001005200cc00e834b0d46109c0e3401d800200a40578015001a008400e8f870022236c03c8143079a064200ec001084e048200ac0150052064400a801d005a00340b482f7005e1e140358164805f0054218402d8022000c000811d022d0076001835f002b00a400a8123031207ec00e81430022009e00180010052056c3b686df019a0f940fa401d8006000419280291ac606743b680cd06d2004a00ac001003a0be4179822119164ac434d86f10029007600080af05da0c9411f80350f264f7c00ac003006d00360018001064a00a40068015003a057c10f8027006a00b43c9813f005e00de2e2844903323d22017c02d00020c949ef402d8002087c192809d20ba057c001835f21ba10c2004c0db1f3d000e000804f005a0006001800100fe08e40d3802f033207ec00480330a4e10f40b986df209e49a4102402f831200060008048801300cc02082048007000402480d1005200cc004842308361654017814b04020c642ca8157000500be019841b069a1a6c0c48c8b03f61d6c0d04009805206240fd8009069a1a6c0088c8b022e35cc01b8f1b01fe0732004c0d1031207ec18b8029006600240d781710b2a24bc04c854503460ca407b80ff011a0c82004c0d1031207ec18b80090136004a004c03302b605840ce8347025202543168372800300a4017800900020044023948f005200cc0d781450389011e014802f001200cc15582a7084a0e346d48d64805f0004017804704f60942023c001005e00a4023827b0369011e000803300220ce40d982030252523c1b9402f805200cc22a802f0882011c403820309860dca023c02900ad00be008800180660d7435181a506ba00cc35183a500260d2c0638001005e01062ca80d0800300847ef80291fd6173c0668fd5080a096c00081f2805f00cc351906f20ee3f9a010c0510312008402381cc8043016c020819903f6014401980ff005e383c2a286d10db61e942c9904b00424ddc21d877102cd00be020803302f100860fd80ff0082008401782070a8a1c842c7949b00c1016e0fd8047004200bc1038029006606bc1908e0f01fe1b6c2a287a50b1e1654227949b054d014602080cb008f01041a58021005e081c0148041063a033c104804701a65262023c04103320084017820700520c7406786431e99010601780210082011c103826b063a0a44321890c808f011c020826b004200bc103864320820482023c04104d60084017820702420c9c14886471fb90106017802103a6010410480511d360764014814f02a23d3478d80470eed0146017802100820764104802900661924351801128421ddc086404780220d7a020c02f031207ec1a3802103a615742bd8103041200a401980470c9218f434d8051035e0afc0b0819d08360c4c04a8123025a0aac0fc82b505f20102028c02f031207ec0148051064203fc023863d0c8619240108207279a15141b18ac30b2a164c23282a7065e02d41164051805e0624023869b0042074c0ee81fb005e0084103805127c21eac029d2150025014601481fb0362064c045813b017e0aea023c047005e00840ec81d3041200a474d807102a200443bb8f1a808f00bc89e802103a635cc0fc85c508921904818402f80421574017804700fe527c0f4929f0312014400b93090aba4a7ca4f803c80a3243431e87f8808f00bc010855d089a46dc84281eb069201ac0c480471916192431e84610229011e010855d03d601ac2268017261200f632480b6805f0364010855d005e46dc94f878506bd00be0108033005a00bc32186a3002200f42268114807b09ac090832705fd00be01680210aba04847048327086201a4135834f289601ca016c07706950086010804708620624016803d01b601d418f804701be00840288243047e0bcc1b2869b0c92190c2e0816d005e07b40cc81be80a306240fd802d007a036c03a831f008e037c46582ed0042070c01f805105f20bcc1108c8b0d36190c31e815b01de08cc05088270332155c3c681bf058e104a028c03d005a036c03a831f01be09140288365069a170435f81dc80a300b401e80df0726)))) (q (q (ReplayFast.packedGroup 6 0x48ea021c023071620940e7403b805a00ea01fc047004612dc06f90788003011c01184b701be028c0338643000100d60988545143100ce26181290405009e0068fdc8027003403980830afa004a00fc21118a1004e02380a28017011c006807300fa004a004c023001600340048d7c8017011c0118009003e002a012c0750045007e011804701be007c04a401d8226049a005c00d07810026011800b004a002400e85690a790076011800b096e00940048055103601941e884b700a207bc00691cf0a7a4214316801c804b019400fc3d1104d002e011800b01be0094011800b01be0144051400b80460ecc2ad83930012014401b81ef0af2007c81a85870b06002c03786a500b224ea005c39303f900260f780230012014401b855b0a6e007c1e8903524f60252004c035004601440f7802d00660444021801b004200240b78063007e009c026918723ae125c24883d30112163c40d8891011e15940f786a5008a0adc2498123059e002c6678a0f0a8a04c4080927d15850116027835a808704cc05140098046014405783f100fe206c284856900120972019c023076a009602b90910049009e0288096804b00540fb4023801a01ca00cc3c30139004e3298623239d003e4ca8a57149e1dcc521400d8026016c029802728ca19240078111001a12ac08f400d804e1924007805b00a6519408f800d004e044402d814101be03cc078809507a2008a007c053004e00cc02d86490c82191c006802d00be00840888045012a0fc424b83d10a66036c021844d003204e4357801f0b5a15d42ab80a7001e022c012927728ca01a40a680d51e69006605d80190075010e15b80430d95011606f803380b6014c01394650c92047a013c05300b600cc02f80bf0156030c3b7814d029e02c40108111270649ac013403380b612bc02980ac801b004c040803300420032019c081010e014c02d80330ede01e40888026801b021c022803300a6016c02f82b90aca00349c1814f029a02c2013c04b1f3e009a040c05300b60202043c03300a642ca040d465006501e6019805b095d0116029805b006603142578013015500ce0298033002601143248069008a19247de811100b6021c0108079008a19243208647002600cc029805f010201c415b81f9012602dc04d809f145234541b7931c8137342c51b8d2f07be047c22885968103020404f80d71949021e029805f025204ac043811101662b0a043c12900f20114320801300660adc088864900a6017c561809f059e047c1048a4e80f3008408880450c9219043238033005a014c02f80870252044c561899f03f204040498079155d021e02286490c82191c019802d00b6049c5098cc1155601c40fc8cdd01260d142518cda80f304a4561899f154a103c6c7809f0bd101160298013015900ce0298013002a047c02d811102860114019801500a6036c05081411e7a057407980f100f2021c10580a8810f054c25092ab010e0a5410785f703b6007c28a8589016901e6010807900a6017c05280b880f3037c0228033002a004c02980790416026a03cc015002601e204dc05b018200b432386410412008c04d9413056643fc2c482e7047e0bec623809314e22d9c4038be4818b016c02994648163126c73881871cf1009e05582b7004e03e41518a4880d302c47ac406180ba01a2024c06100ae0122056c015015a01e205fd0b3017e02b600a80ad02fa061c80f40bfa166005403cc079017e40aa055c0ab03c2065c0bb8f4e815b01e47fa8183201902a602380a9015a05f40c38fc2817f05fc80a404b808e012a05dc02102350066023857b012a125c1e983d1003203d413a822481733c440be8f128153011c0548fca816f0c3c1868a3a813301b405b4073813201cc02380b901b60e4c05f40b980e6011c05c8ef71df6065473740b98132011c8c9809c8133011c05180730172039a039c0bb017201cc1c980988177011c7e440738176031402380a3013a0394063807302d642da063c0470146519404e40c5816e011c051919b013902660238098817f3bdc77c817d1df502e67eb81871f7101ce039864300d502d605a8fe6808f011c0098fdc816b3f7c2e58fea8167027c54b40b19eaa05f47af40ad9f6e3eec0c18fb4815739fc73e81871d0502a67df817f1f6d029609b81a881430444255409d83020274750817d1d5502760c08185032a3fba04dc28101d902667e08fc902fa3ee2000c7470001025e0de8000812b422c0004093a3ca0002047c847000102360838000811712c4000407f8976000203ec0fd000100e601c800080f702e400040798a46000203ac709000101ce1c8800080e31af4000406b86ea0002034cf6d0001019ea4b800080cb42340004061898e000202fc47500010176239800080b711bc000405788da0002029c479000101462018000809f1a64000404989ea0002023c4f3000101162738000808313940004037894a0002019c4e1000100be8ba833e805b063c000402988420002013c02700523adc0c38ec68053065c0ca9028804f402c75281771ff9007600e85ac8043062c000401d8a6614e4328401589e20002009c4ef0001003600084ef0c8211e40dd400390120006009818903f600540098003000200a4019800d064202a49c8844e801b004c00a807f000600cc0068179057d0036009801500fe) (ReplayFast.packedGroup 5 0xc19c948f059e001401d803915dd00360018001163600c4593400b80020b3c001802d0fe208443e1400780060004580821115ed00160018005004e02141678013000e51f4825871710a900265898aed164a01dc57f4007861a000c0008b5f168a2d7426284fb00610016027800a8007044401089a3000a044400180010042001c1678013001d001e0888ac90222000c0008ab70222008c40581750f4a03fc35d82cf058a430c0038009150a20ec52340098222004c03b8a48800f04440098a44800700b40888aa68003001c001802d000a333c000858f001215140808cc88013000c0168005199e001c011805d0951001e001802d0042283a001c0050002163c016802102220b3c0128013000627040eb89c3132a4fd419d8dcd291e1e640f189b08007004c01282cf000a000c000858f061a040498e854506de2d92002c085004d000e00680030cc6006c0028111158600cc16582cf00260422002c0010046011c02e812500aa0b4c01380df0cda001a001c00d002a005c21f800328fa00cc16586df0da60b3c002800900f6125c011805d006e07543d48b1280130b2c3038b86800b008c02e80370042011c21c800501ee024405781c902c6093a001c02300ba000401b80470012001406f80a30a66000a004c0230002044429c80030106295c2fa80088007008c02e80010b1e0444023800305a6028c14280e5012202bc53690770cde00bc54040178046017421f80010b1e008408884a9002e00642f390f70f4a1aec86182c5059e26644ce883b13290066011805d0002163c01b80210222011c002809101be02bc00182d30146093ca0a866f005e266200bc02300ba12a4000858f004251f401986df049e413c05790f70bce001a00ac00d0002163c0888ac328fa1b7c827801524d200fa00ac2cf00310036020800d002e00a400a8d2f257a002400cc01316b1005600a80c90c0e00dc023800501be073c00c806d021901060428029802e003409c8037008e008c0248d2f0c0e018200bc023008601740138041008a005c03584110c6e00a422f838901d604ba022c0270046017402385e30872037c32180a2802f008c02e8021008e005c91d802301061bf2021c2cb18c50036000858f001a010c19c88a28087008408880231586017425482cb1335003601b80210222008c0068ac300ba12a444689a6807f008416780131379003619c80fb00030034000403d804228ba01dc339291e0b3c0098ae70202123a000c037008e40d401184b701be00ec05188b1008e008c25b80df0146000400c8067247605ac036803c807700040238023096e037c00c8021023600fc01d80430132)) (q (ReplayFast.packedGroup 3 0x2340028a32800f00140018021000e0024019824f0036004c05e4009800a00f2003c003000a00040108007090628a2003c00500060004010947d0dbe0b3c82780130b9226e2002c007001200140018001005a32f46688345042252446678139188d00260048007800a001a004c005008e00240468005000600040168021199e002c663859302ea00d407b80ff11de007a005c003000200b41088cbc801300b46654007805a04440088071009e00741fc4005800a0044023808d000e004c00082c505960b3c186800316ca2d2426284fb027a0022003c013058a0b3c00280110016003c3b687192186001c03b800c801f) (q (ReplayFast.packedGroup 1 0x28b2005c021000a000400582cf002626e2005c003098a002418784fb0042001416283390b26523c165802b13e6278c500819f049d00260108047000e) (ReplayFast.packedGroup 0 0xa00840168a0f000a000c0008021000e0044004800b0906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31734 : (runProg 6 (evenMask 217) (s31734,get4 s31734 0) p31734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h44 h46 h56 h64 h72 h76 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4190,(R (R Z7748 u44 44) u98 98),(R u1 Z3 1)⟩,⟨Z1005,(R (R Z5130 u39 39) u103 103),Z1005,Z1005⟩,⟨(R (R Z2052 u8 8) u39 39),Z5540,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z2985 124),(R (R Z6482 u24 24) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z183,Z4362,Z183,Z183⟩,⟨(R u28 Z1322 28),Z5233,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2305 45),Z5657,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),(R Z6772 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4518,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1497 93),Z5339,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z7180,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z806 80),Z4676,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1786 u39 39),Z5436,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2682 49),Z6170,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3842,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4219,(R Z7797 u44 44),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z5152,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2144,(R (R Z5565 u39 39) u103 103),Z2144,Z2144⟩,⟨(R u124 Z3029 124),(R Z6556 u98 98),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨(R u28 Z1369 28),Z5256,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2328 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3309 124),(R (R Z6841 u44 44) u98 98),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4551,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1529 93),Z5357,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),(R (R Z5822 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R (R Z7250 u44 44) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5064,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z5458,Z1824,Z1824⟩,⟨Z2770,Z6238,Z2770,Z2770⟩,⟨Z3877,(R (R Z7573 u24 24) u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4254,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5192,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2206,Z5596,Z2206,Z2206⟩,⟨(R u124 Z3086 124),(R Z6600 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4442,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5284,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2394 45),Z5719,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R Z6866 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R Z560 u76 76),Z4596,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),Z5381,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,Z5968,Z2575,Z2575⟩,⟨Z3708,(R (R Z7320 u24 24) u88 88),Z3708,Z3708⟩⟩,⟨⟨Z932,Z5086,Z932,Z932⟩,⟨(R Z1865 u98 98),(R (R Z5486 u39 39) u103 103),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2835 u120 120),Z6288,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4132,(R (R (R Z7653 u24 24) u44 44) u88 88),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),Z5211,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2239,Z5624,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6668,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4476,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1476 29),Z5316,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2468 80),Z5746,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3463,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z671,(R (R Z4631 u39 39) u103 103),Z671,Z671⟩,⟨(R u80 Z1642 80),Z5410,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,(R Z7377 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z980,Z5106,Z980,Z980⟩,⟨Z1937,Z5515,Z1937,Z1937⟩,⟨(R u113 Z2933 113),Z6444,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4155,(R (R Z7678 u24 24) u88 88),Z4155,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R (R (R Z7753 u44 44) u64 64) u98 98),(R u1 Z18 1)⟩,⟨Z1025,Z5137,Z1025,Z1025⟩,⟨(R u72 Z2074 72),Z5546,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2989,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z207 1),Z4368,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1350,Z5238,Z1350,Z1350⟩,⟨(R u109 Z2315 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z6801,Z3258,Z3258⟩⟩,⟨⟨Z491,(R (R Z4524 u39 39) u103 103),Z491,Z491⟩,⟨(R u29 Z1501 29),Z5343,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3555,(R (R Z7203 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4702,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1799,Z5442,Z1799,Z1799⟩,⟨(R u113 Z2719 113),Z6180,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3850,(R (R Z7530 u64 64) u98 98),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4224 u39 39) u103 103),Z7806,Z35⟩,⟨Z1095,Z5159,Z1095,Z1095⟩,⟨(R (R Z2158 u44 44) u46 46),Z5572,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3033 124),(R (R Z6566 u64 64) u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4420,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1400,Z5261,Z1400,Z1400⟩,⟨(R u109 Z2359 109),Z5691,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,Z6848,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4559 u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1533 93),Z5364,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,Z7259,Z3639,Z3639⟩⟩,⟨⟨Z907,Z5068,Z907,Z907⟩,⟨Z1831,(R (R Z5465 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2780,(R (R Z6248 u24 24) u88 88),Z2780,Z2780⟩,⟨Z3881,(R Z7588 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,Z4274,Z88,Z88⟩,⟨(R Z1147 u88 88),Z5196,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2212 u44 44),Z5601,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3095 124),Z6608,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4449,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1424 28),(R (R Z5290 u39 39) u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2411 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3384,(R Z6873 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z564,Z4604,Z564,Z564⟩,⟨(R u93 Z1581 93),Z5388,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R Z5989 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3716,(R (R Z7339 u24 24) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z941,Z5090,Z941,Z941⟩,⟨Z1869,Z5493,Z1869,Z1869⟩,⟨(R Z2839 u103 103),(R (R Z6356 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4139,(R (R (R Z7660 u24 24) u44 44) u88 88),Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,Z5216,Z1278,Z1278⟩,⟨Z2270,(R (R Z5630 u39 39) u103 103),Z2270,Z2270⟩,⟨(R (R Z3181 u46 46) u64 64),Z6696,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4484 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5321,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),Z5759,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3488,(R (R Z7021 u44 44) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4644 u39 39) u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z6035,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3764,(R (R Z7489 u24 24) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z985,Z5113,Z985,Z985⟩,⟨(R Z1948 u46 46),Z5521,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2952,(R (R Z6458 u24 24) u88 88),Z2952,Z2952⟩,⟨Z4162,(R (R Z7682 u24 24) u88 88),Z4162,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,Z7770,(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),Z5141,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2110 109),Z5553,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,(R Z6536 u98 98),Z2997,Z2997⟩⟩,⟨⟨Z247,Z4382,Z247,Z247⟩,⟨(R Z1355 u92 92),Z5245,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R (R (R Z6819 u24 24) u88 88) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z503,Z4530,Z503,Z503⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z5801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,(R (R (R Z7228 u24 24) u88 88) u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4731,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1813 u103 103),Z5447,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2742,(R Z6193 u98 98),Z2742,Z2742⟩,⟨Z3857,(R Z7546 u44 44),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4234,(R (R Z7829 u44 44) u64 64),(R u1 Z40 1)⟩,⟨(R Z1118 u24 24),(R (R Z5167 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2178,Z5580,Z2178,Z2178⟩,⟨Z3043,Z6572,Z3043,Z3043⟩⟩,⟨⟨Z290,Z4430,Z290,Z290⟩,⟨(R Z1407 u92 92),Z5267,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2363 109),Z5700,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z6856 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z550,Z4569,Z550,Z550⟩,⟨Z1552,Z5371,Z1552,Z1552⟩,⟨(R u49 Z2532 49),Z5846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,(R (R Z7277 u44 44) u64 64),Z3645,Z3645⟩⟩,⟨⟨Z922,Z5074,Z922,Z922⟩,⟨Z1851,(R (R Z5473 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2784 u120 120),Z6262,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3886,(R (R Z7617 u44 44) u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4284 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),(R (R Z5200 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2223,Z5607,Z2223,Z2223⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6636 u44 44),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z340,Z4463,Z340,Z340⟩,⟨(R (R u28 Z1435 28) u60 60),Z5297,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2424 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4618,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1591 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z6000,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R (R Z7355 u44 44) u98 98),Z3733,Z3733⟩⟩,⟨⟨Z962,Z5095,Z962,Z962⟩,⟨(R u109 Z1905 109),Z5501,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2852 56),(R Z6412 u98 98),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z4144,(R (R Z7664 u24 24) u88 88),Z4144,Z4144⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4339 u39 39) u103 103),Z139,Z139⟩,⟨(R u93 Z1292 93),Z5222,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 Z2276 124),Z5641,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3206,(R Z6754 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z5327,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2480 80),(R (R Z5766 u39 39) u103 103),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3496,(R Z7094 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z746 u16 16),Z4654,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),(R Z6062 u98 98),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3793,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3793,Z3793⟩⟩,⟨⟨(R u28 Z991 28),Z5118,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1973 u98 98),Z5526,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2970 u60 60),(R (R (R Z6466 u24 24) u44 44) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4170,(R Z7735 u98 98),Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R Z7779 u44 44),(R u65 Z26 65)⟩,⟨Z1042,Z5147,Z1042,Z1042⟩,⟨(R u109 Z2122 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3021 u60 60),(R (R Z6542 u44 44) u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z267,(R (R Z4390 u39 39) u103 103),Z267,Z267⟩,⟨(R Z1359 u92 92),(R (R Z5250 u39 39) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),Z5678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),(R (R Z6823 u24 24) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4546,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1509 29),Z5353,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),Z5810,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z7235 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5059,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨Z2751,Z6222,Z2751,Z2751⟩,⟨Z3873,(R (R (R Z7568 u24 24) u88 88) u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5178,Z1128,Z1128⟩,⟨(R Z2186 u98 98),Z5589,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u124 Z3080 124),Z6580,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z298,Z4436,Z298,Z298⟩,⟨(R Z1411 u92 92),Z5278,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2382,Z5712,Z2382,Z2382⟩,⟨Z3337,(R Z6862 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z556,(R (R Z4591 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1556 29),Z5375,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z5862,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3672,Z7307,Z3672,Z3672⟩⟩,⟨⟨Z927,Z5079,Z927,Z927⟩,⟨Z1861,Z5480,Z1861,Z1861⟩,⟨(R u56 Z2796 56),Z6270,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z4124,(R (R (R (R Z7645 u24 24) u44 44) u88 88) u98 98),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4306,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),Z5207,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2235,Z5618,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6650 u44 44) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4468,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1472 29),Z5305,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5737,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3456,(R Z6952 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4624 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z5401,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2603 113),(R Z6004 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3741,(R Z7369 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z970,Z5101,Z970,Z970⟩,⟨Z1924,Z5510,Z1924,Z1924⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4150,(R (R (R Z7668 u24 24) u44 44) u88 88),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4347,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u28 Z1309 28),(R (R Z5227 u39 39) u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u124 Z2285 124),Z5652,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3211,Z6758,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z460 12),Z4510,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1493 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2493 49),Z5772,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3503,(R Z7138 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z755 80),Z4670,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,Z5431,Z1735,Z1735⟩,⟨(R u124 Z2668 124),(R (R Z6122 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3823,(R (R Z7506 u24 24) u88 88),Z3823,Z3823⟩⟩,⟨⟨(R u28 Z998 28),Z5126,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2041,Z5533,Z2041,Z2041⟩,⟨Z2978,(R (R Z6474 u24 24) u88 88),Z2978,Z2978⟩,⟨Z4184,(R Z7742 u98 98),Z4184,Z4184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4194,(R (R Z7749 u44 44) u98 98),(R u1 Z7 1)⟩,⟨(R u28 Z1009 28),Z5132,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2067,Z5541,Z2067,Z2067⟩,⟨(R u124 Z2986 124),(R (R Z6484 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z186 72),Z4364,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 Z1323 28),Z5234,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5658,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3237,Z6773,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z475 12),Z4520,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1498 93),Z5340,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z7181 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z807 80),Z4688,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1788 u39 39),Z5437,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2708 113),Z6171,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3843,(R (R Z7524 u44 44) u98 98),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4220,(R Z7798 u44 44),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z5156,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2146,Z5567,Z2146,Z2146⟩,⟨(R u124 Z3030 124),(R Z6560 u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z282,Z4416,Z282,Z282⟩,⟨(R u28 Z1370 28),Z5257,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2356 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u120 120),(R Z6842 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u93 Z1530 93),Z5358,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R Z7251 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z883,(R (R Z5065 u39 39) u103 103),Z883,Z883⟩,⟨Z1825,Z5459,Z1825,Z1825⟩,⟨Z2777,Z6242,Z2777,Z2777⟩,⟨Z3878,(R (R Z7575 u24 24) u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5193,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z5597,Z2209,Z2209⟩,⟨(R u124 Z3089 124),(R Z6602 u44 44),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4444,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1418 28),(R (R Z5285 u39 39) u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2395 45),Z5720,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R Z6867 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R Z561 u76 76),Z4599,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),Z5980,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3710,(R Z7325 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z933,Z5087,Z933,Z933⟩,⟨(R Z1866 u98 98),(R (R Z5487 u39 39) u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6350,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z4134,(R (R Z7654 u24 24) u88 88),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4320,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨Z2240,(R (R Z5625 u39 39) u103 103),Z2240,Z2240⟩,⟨Z3158,(R Z6672 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4478,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1477 29),Z5317,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),Z5752,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3464,Z7001,Z3464,Z3464⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4632 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u80 Z1648 80),Z5411,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2614 113),Z6024,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3761,(R Z7379 u44 44),Z3761,Z3761⟩⟩,⟨⟨Z981,(R (R Z5107 u39 39) u103 103),Z981,Z981⟩,⟨Z1940,Z5516,Z1940,Z1940⟩,⟨(R u113 Z2934 113),(R Z6448 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4156,(R (R Z7679 u24 24) u88 88),Z4156,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4202,(R Z7757 u98 98),(R u65 Z19 65)⟩,⟨Z1031,Z5138,Z1031,Z1031⟩,⟨(R (R Z2077 u103 103) u120 120),Z5549,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2990,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R (R Z5239 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2316 109),Z5666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,(R (R Z6806 u24 24) u88 88),Z3259,Z3259⟩⟩,⟨⟨Z492,Z4526,Z492,Z492⟩,⟨(R u29 Z1502 29),(R (R Z5344 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z5796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,(R Z7208 u44 44),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4706,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1800,Z5443,Z1800,Z1800⟩,⟨(R u113 Z2720 113),Z6182,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3852,(R Z7532 u44 44),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4226,(R Z7807 u64 64),(R u1 Z36 1)⟩,⟨Z1101,Z5163,Z1101,Z1101⟩,⟨(R (R Z2159 u44 44) u46 46),Z5575,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3034 124),(R (R Z6567 u64 64) u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4422,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1401,Z5262,Z1401,Z1401⟩,⟨(R u109 Z2360 109),Z5693,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3321,(R Z6849 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4560 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1534 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,Z7266,Z3641,Z3641⟩⟩,⟨⟨Z908,Z5071,Z908,Z908⟩,⟨Z1834,Z5467,Z1834,Z1834⟩,⟨(R Z2781 u120 120),(R Z6253 u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3882,(R (R Z7590 u44 44) u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4278,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z5197,Z1148,Z1148⟩,⟨(R Z2214 u44 44),Z5602,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3099 124),(R Z6626 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4450,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5291 u39 39) u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2412 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,(R Z6880 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z567 12),Z4614,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1582 93),Z5389,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),(R Z5992 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3718,(R (R Z7341 u24 24) u88 88),Z3718,Z3718⟩⟩,⟨⟨Z958,Z5091,Z958,Z958⟩,⟨(R Z1870 u98 98),Z5494,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u56 Z2841 56),Z6392,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z4140,(R (R Z7661 u24 24) u88 88),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z5217,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 Z2271 124),(R (R Z5631 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6712 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4486,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),Z5322,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2477 80),(R (R Z5761 u39 39) u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3489,(R (R Z7056 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4647 u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z6038,Z2626,Z2626⟩,⟨Z3767,(R Z7491 u98 98),Z3767,Z3767⟩⟩,⟨⟨Z986,Z5114,Z986,Z986⟩,⟨Z1966,Z5523,Z1966,Z1966⟩,⟨Z2963,(R (R Z6460 u24 24) u88 88),Z2963,Z2963⟩,⟨Z4164,(R (R (R Z7684 u24 24) u64 64) u88 88),Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4207,Z7771,(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),Z5142,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2115 109),Z5554,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R Z6538 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z264,Z4384,Z264,Z264⟩,⟨(R Z1356 u92 92),Z5246,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2320 109),Z5673,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3291 124),(R (R Z6820 u24 24) u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z504,Z4531,Z504,Z504⟩,⟨(R u29 Z1506 29),Z5350,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z5805,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R Z7229 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4732,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),Z5448,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2748 56),(R Z6196 u98 98),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3861,(R (R Z7551 u44 44) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R (R Z7832 u44 44) u64 64),(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),(R (R Z5170 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2183 u98 98),Z5586,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3044,(R Z6574 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z291,Z4432,Z291,Z291⟩,⟨(R Z1408 u92 92),(R (R Z5269 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2364 109),Z5701,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3331,Z6857,Z3331,Z3331⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨Z1553,Z5372,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z5852,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,Z7284,Z3649,Z3649⟩⟩,⟨⟨Z923,Z5075,Z923,Z923⟩,⟨Z1852,Z5475,Z1852,Z1852⟩,⟨(R Z2786 u120 120),Z6264,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨(R (R Z3942 u39 39) u103 103),(R Z7622 u64 64),(R (R Z3942 u39 39) u103 103),(R (R Z3942 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4293,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,Z5202,Z1187,Z1187⟩,⟨Z2224,(R (R Z5609 u39 39) u103 103),Z2224,Z2224⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6640 u44 44),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z343,Z4464,Z343,Z343⟩,⟨(R u29 Z1468 29),Z5298,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2433 u103 103),Z5732,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3452,(R (R Z6920 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4619,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1592 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R Z6001 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R Z7356 u98 98),Z3735,Z3735⟩⟩,⟨⟨Z967,Z5096,Z967,Z967⟩,⟨(R u109 Z1906 109),Z5502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6416,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨Z4146,(R (R Z7665 u24 24) u88 88),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4340 u39 39) u103 103),Z141,Z141⟩,⟨(R u93 Z1293 93),Z5223,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2279,Z5642,Z2279,Z2279⟩,⟨Z3207,Z6755,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z447 65),Z4506,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z5328,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2481 80),(R (R Z5767 u39 39) u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3498,(R (R Z7110 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z747 u16 16),Z4656,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2662 124),(R Z6064 u98 98),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3794,(R (R Z7503 u24 24) u88 88),Z3794,Z3794⟩⟩,⟨⟨Z992,(R (R Z5119 u39 39) u103 103),Z992,Z992⟩,⟨(R Z1975 u98 98),Z5527,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u124 Z2973 124),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4171,(R Z7739 u98 98),Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4215,(R Z7780 u44 44),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z5148,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2128 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),(R (R Z6544 u44 44) u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4392 u39 39) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,Z5251,Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z5679,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3297 124),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4547,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1510 29),Z5354,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),Z5816,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5060,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z5455,Z1819,Z1819⟩,⟨Z2754,Z6224,Z2754,Z2754⟩,⟨Z3874,(R (R Z7570 u24 24) u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4250,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z5181,Z1139,Z1139⟩,⟨(R Z2187 u98 98),(R (R Z5590 u39 39) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u124 Z3081 124),Z6584,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z300,(R (R Z4438 u39 39) u103 103),Z300,Z300⟩,⟨Z1412,Z5279,Z1412,Z1412⟩,⟨(R u45 Z2383 45),Z5715,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z6863 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z557,(R (R Z4592 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1557 29),Z5376,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z5868,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,(R (R Z7308 u24 24) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z929,(R (R Z5080 u39 39) u103 103),Z929,Z929⟩,⟨Z1862,(R (R Z5481 u39 39) u103 103),Z1862,Z1862⟩,⟨Z2828,Z6272,Z2828,Z2828⟩,⟨Z4126,(R (R (R Z7646 u24 24) u88 88) u98 98),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4310,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),Z5208,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2236,Z5619,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6652 u44 44) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4470,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1473 29),Z5306,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5741,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3458,Z6957,Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4627 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1604,Z5403,Z1604,Z1604⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3756,(R Z7370 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z971,Z5102,Z971,Z971⟩,⟨Z1931,Z5512,Z1931,Z1931⟩,⟨(R u113 Z2921 113),Z6434,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4151,(R (R (R Z7671 u24 24) u44 44) u88 88),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4349,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u28 Z1311 28),Z5228,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R Z2290 u76 76),Z5653,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3232 u64 64),Z6759,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z465,Z4511,Z465,Z465⟩,⟨(R u93 Z1494 93),Z5334,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2497 49),Z5774,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3505,(R Z7145 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z757 80),Z4671,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,Z5432,Z1736,Z1736⟩,⟨(R u124 Z2669 124),(R (R Z6124 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3827,(R (R Z7507 u24 24) u88 88),Z3827,Z3827⟩⟩,⟨⟨Z999,Z5127,Z999,Z999⟩,⟨(R u56 Z2042 56),(R (R Z5534 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2979,(R (R Z6476 u24 24) u88 88),Z2979,Z2979⟩,⟨Z4186,(R Z7743 u98 98),Z4186,Z4186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4196,(R (R Z7751 u44 44) u98 98),(R u1 Z11 1)⟩,⟨Z1018,Z5133,Z1018,Z1018⟩,⟨(R u72 Z2069 72),Z5542,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2987 124),(R (R Z6486 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4366,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z5661,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,Z6774,Z3242,Z3242⟩⟩,⟨⟨Z476,(R (R Z4521 u39 39) u103 103),Z476,Z476⟩,⟨(R u93 Z1499 93),Z5341,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7183,Z3536,Z3536⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4691,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1789,Z5438,Z1789,Z1789⟩,⟨(R u113 Z2713 113),Z6172,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3847,(R Z7525 u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4222 u39 39) u103 103),(R (R Z7802 u44 44) u64 64),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,Z5570,Z2156,Z2156⟩,⟨(R u124 Z3031 124),(R Z6564 u98 98),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z283,Z4418,Z283,Z283⟩,⟨Z1375,Z5259,Z1375,Z1375⟩,⟨(R u109 Z2357 109),Z5687,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z6846 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z513 12),Z4556,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1531 93),Z5361,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R (R Z5826 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,Z7257,Z3633,Z3633⟩⟩,⟨⟨Z894,Z5066,Z894,Z894⟩,⟨Z1828,Z5462,Z1828,Z1828⟩,⟨Z2778,Z6244,Z2778,Z2778⟩,⟨Z3879,(R (R Z7576 u24 24) u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z5194,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2210 u44 44),Z5599,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3090 124),(R Z6604 u44 44),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4446,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5286 u39 39) u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2398 45),Z5723,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R (R Z6868 u44 44) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z562 u76 76),Z4600,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),Z5384,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),(R (R Z5982 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3712,(R (R (R Z7336 u24 24) u44 44) u88 88),Z3712,Z3712⟩⟩,⟨⟨Z934,Z5088,Z934,Z934⟩,⟨(R Z1867 u98 98),Z5488,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6352,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z4136,(R (R Z7655 u24 24) u88 88),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z5214 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2241,(R (R Z5626 u39 39) u103 103),Z2241,Z2241⟩,⟨(R (R Z3179 u46 46) u64 64),Z6676,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4481 u39 39) u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1483 29),Z5318,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2471 80),(R (R Z5753 u39 39) u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3465,Z7010,Z3465,Z3465⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4642 u39 39) u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5417,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2615 113),(R Z6026 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3762,(R (R Z7382 u44 44) u64 64),Z3762,Z3762⟩⟩,⟨⟨Z982,Z5109,Z982,Z982⟩,⟨Z1943,Z5519,Z1943,Z1943⟩,⟨Z2942,(R (R (R Z6454 u24 24) u88 88) u98 98),Z2942,Z2942⟩,⟨(R (R Z4159 u39 39) u103 103),(R (R Z7680 u24 24) u88 88),(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4203,(R (R Z7758 u64 64) u98 98),(R u65 Z20 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5139,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2083,(R (R Z5551 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2991,(R Z6533 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z232 65),Z4374,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z5667,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,Z6813,Z3260,Z3260⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨(R u29 Z1503 29),Z5345,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),Z5797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z819 80),Z4707,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1811,Z5445,Z1811,Z1811⟩,⟨Z2731,Z6184,Z2731,Z2731⟩,⟨Z3854,Z7533,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4227,Z7809,(R u1 Z38 1)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z2166,Z5576,Z2166,Z2166⟩,⟨(R u124 Z3035 124),(R (R Z6568 u64 64) u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4426,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨(R u109 Z2361 109),Z5696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩,⟨⟨Z531,Z4564,Z531,Z531⟩,⟨(R u93 Z1535 93),Z5367,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,Z7269,Z3642,Z3642⟩⟩,⟨⟨Z920,Z5072,Z920,Z920⟩,⟨Z1837,Z5468,Z1837,Z1837⟩,⟨(R Z2782 u120 120),(R Z6256 u98 98),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3884,(R Z7598 u44 44),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4280,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5198,Z1167,Z1167⟩,⟨Z2219,Z5603,Z2219,Z2219⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6628 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4452,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5293,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2420 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4615,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1583 93),(R (R Z5390 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),Z5996,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3719,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z959,Z5093,Z959,Z959⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨(R u56 Z2843 56),(R (R Z6402 u24 24) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z4142,(R (R Z7662 u24 24) u88 88),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4336,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z5220,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2273,Z5633,Z2273,Z2273⟩,⟨Z3195,Z6723,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),Z4487,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),Z5325,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2478,(R (R Z5762 u39 39) u103 103),Z2478,Z2478⟩,⟨Z3493,(R (R Z7083 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z722,(R (R Z4648 u39 39) u103 103),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R Z6054 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3773,Z7496,Z3773,Z3773⟩⟩,⟨⟨Z988,Z5115,Z988,Z988⟩,⟨(R Z1971 u98 98),(R (R Z5524 u39 39) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2965,(R (R Z6462 u24 24) u88 88),Z2965,Z2965⟩,⟨Z4166,(R Z7733 u98 98),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4210,(R Z7775 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5143,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2116 109),Z5557,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3018,(R Z6540 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z265,Z4386,Z265,Z265⟩,⟨(R Z1357 u92 92),Z5247,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2321 109),Z5674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3293,(R (R Z6821 u24 24) u88 88),Z3293,Z3293⟩⟩,⟨⟨Z505,Z4532,Z505,Z505⟩,⟨(R u29 Z1507 29),Z5351,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z5806,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R (R Z7231 u24 24) u44 44) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5057,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5449,Z1815,Z1815⟩,⟨(R u56 Z2749 56),(R Z6206 u44 44),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3866,(R Z7556 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),(R (R Z5171 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2184 u98 98),Z5587,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3051,(R Z6576 u44 44),Z3051,Z3051⟩⟩,⟨⟨Z292,Z4434,Z292,Z292⟩,⟨(R Z1409 u92 92),Z5272,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2365 109),Z5707,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z6858,Z3333,Z3333⟩⟩,⟨⟨Z554,Z4584,Z554,Z554⟩,⟨(R u29 Z1554 29),Z5373,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z5855,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3668,(R Z7289 u64 64),Z3668,Z3668⟩⟩,⟨⟨Z924,Z5076,Z924,Z924⟩,⟨Z1853,Z5476,Z1853,Z1853⟩,⟨Z2787,(R Z6266 u44 44),Z2787,Z2787⟩,⟨Z4122,(R (R (R Z7643 u24 24) u88 88) u98 98),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4294,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1190,Z5203,Z1190,Z1190⟩,⟨Z2225,Z5612,Z2225,Z2225⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6644 u44 44),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4466,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1470 29),Z5301,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,Z5733,Z2435,Z2435⟩,⟨Z3454,Z6946,Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4620,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5396 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z6002 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,(R (R Z7361 u64 64) u98 98),Z3737,Z3737⟩⟩,⟨⟨Z968,Z5097,Z968,Z968⟩,⟨(R u109 Z1917 109),Z5508,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6420,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨Z4147,(R (R (R Z7666 u24 24) u64 64) u88 88),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4342,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2280 124),Z5645,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3208,Z6756,Z3208,Z3208⟩⟩,⟨⟨Z455,Z4507,Z455,Z455⟩,⟨(R u93 Z1491 93),Z5330,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2482,Z5768,Z2482,Z2482⟩,⟨Z3500,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z748 u16 16),Z4667,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5429,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2663 124),Z6072,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3799,(R (R Z7504 u24 24) u88 88),Z3799,Z3799⟩⟩,⟨⟨Z993,Z5122,Z993,Z993⟩,⟨(R Z1976 u98 98),Z5530,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u124 Z2975 124),(R (R Z6470 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4182,(R (R Z7740 u64 64) u98 98),Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R (R Z7781 u44 44) u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2133,(R (R Z5561 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R Z6546 u98 98),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4394,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1365 28),Z5252,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2325 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3302 124),(R Z6839 u98 98),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4548,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R Z7248 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5061,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R (R Z5456 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2768,(R Z6230 u64 64),Z2768,Z2768⟩,⟨Z3875,(R (R (R Z7571 u24 24) u44 44) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4251,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5182,Z1140,Z1140⟩,⟨(R Z2188 u98 98),Z5592,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u124 Z3083 124),Z6596,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z314,(R (R Z4439 u39 39) u103 103),Z314,Z314⟩,⟨(R u28 Z1414 28),Z5280,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2385 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,(R Z6864 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z558,Z4594,Z558,Z558⟩,⟨(R u29 Z1565 29),Z5377,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z5960,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,(R Z7310 u98 98),Z3677,Z3677⟩⟩,⟨⟨Z930,Z5081,Z930,Z930⟩,⟨Z1863,(R (R Z5482 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2831,Z6280,Z2831,Z2831⟩,⟨Z4130,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u98 98),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),Z5209,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2237,Z5620,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6660,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4472,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1474 29),Z5312,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5742,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3460,(R (R Z6959 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4628 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5406,Z1606,Z1606⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3758,Z7371,Z3758,Z3758⟩⟩,⟨⟨Z972,Z5103,Z972,Z972⟩,⟨Z1934,(R (R Z5513 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u113 Z2927 113),Z6436,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4152,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4350,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1316,Z5229,Z1316,Z1316⟩,⟨(R u45 Z2302 45),Z5654,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3233 u64 64),(R Z6769 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z470 12),Z4512,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1495 93),Z5335,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),Z5781,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3506,(R (R Z7157 u44 44) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z776,Z4672,Z776,Z776⟩,⟨Z1737,Z5434,Z1737,Z1737⟩,⟨(R u124 Z2674 124),(R Z6132 u98 98),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3829,(R (R Z7508 u24 24) u88 88),Z3829,Z3829⟩⟩,⟨⟨(R u28 Z1003 28),Z5128,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u56 Z2044 56),Z5536,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2983 124),(R (R Z6478 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4187,(R Z7746 u98 98),Z4187,Z4187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4198,(R (R Z7752 u44 44) u98 98),(R u1 Z16 1)⟩,⟨Z1019,Z5136,Z1019,Z1019⟩,⟨(R u72 Z2071 72),(R (R Z5543 u39 39) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2988 124),(R (R Z6488 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4367,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z5662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,(R (R Z6794 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z478,(R (R Z4523 u39 39) u103 103),Z478,Z478⟩,⟨Z1500,Z5342,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R Z7187 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4692,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1791 u39 39),Z5441,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2714 113),Z6178,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3848,(R Z7529 u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4223 u39 39) u103 103),Z7803,(R u65 Z34 65)⟩,⟨Z1091,Z5158,Z1091,Z1091⟩,⟨(R (R Z2157 u44 44) u46 46),Z5571,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3032 124),(R (R Z6565 u64 64) u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4419,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1380,(R (R Z5260 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2358 109),Z5688,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R Z6847 u64 64) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4558 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1532 93),Z5362,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3637,(R Z7258 u44 44),Z3637,Z3637⟩⟩,⟨⟨Z906,Z5067,Z906,Z906⟩,⟨Z1830,Z5463,Z1830,Z1830⟩,⟨Z2779,(R (R Z6246 u24 24) u88 88),Z2779,Z2779⟩,⟨Z3880,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4266,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1146,Z5195,Z1146,Z1146⟩,⟨(R Z2211 u44 44),(R (R Z5600 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3092 124),Z6606,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4447,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5287 u39 39) u103 103),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2409 109),Z5724,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,Z6872,Z3372,Z3372⟩⟩,⟨⟨(R Z563 u76 76),Z4602,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),Z5385,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3715,(R (R Z7338 u24 24) u88 88),Z3715,Z3715⟩⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨(R Z1868 u98 98),Z5489,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6354 u24 24) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z4138,(R (R (R Z7659 u24 24) u64 64) u88 88),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5215,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2269,(R (R Z5627 u39 39) u103 103),Z2269,Z2269⟩,⟨(R Z3180 u64 64),Z6692,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z406,(R (R Z4483 u39 39) u103 103),Z406,Z406⟩,⟨(R u93 Z1484 93),Z5320,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2474 80),Z5756,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3467,(R Z7015 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4643 u39 39) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1659,Z5418,Z1659,Z1659⟩,⟨(R u113 Z2616 113),(R Z6028 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,(R Z7394 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z984,Z5110,Z984,Z984⟩,⟨(R Z1945 u46 46),Z5520,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2946,(R (R (R Z6456 u24 24) u88 88) u98 98),Z2946,Z2946⟩,⟨(R (R Z4160 u39 39) u103 103),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4204,(R Z7769 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5140 u39 39) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z2084 45),Z5552,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R Z6534 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z244,Z4380,Z244,Z244⟩,⟨(R Z1354 u92 92),Z5242,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2318 109),Z5671,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,(R Z6817 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z502,Z4529,Z502,Z502⟩,⟨(R u29 Z1504 29),Z5346,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),Z5800,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7222,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4730,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1812 u103 103),(R (R Z5446 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,(R (R Z6186 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3855,(R Z7538 u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4231,(R Z7811 u64 64),(R u1 Z39 1)⟩,⟨(R Z1117 u24 24),(R (R Z5166 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2175,Z5579,Z2175,Z2175⟩,⟨Z3038,Z6570,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z289 72),Z4428,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨(R u109 Z2362 109),Z5697,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3326,(R Z6855 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z538,Z4568,Z538,Z538⟩,⟨(R u93 Z1536 93),Z5368,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),Z5841,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R Z7271 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z921,Z5073,Z921,Z921⟩,⟨Z1849,Z5471,Z1849,Z1849⟩,⟨(R Z2783 u120 120),Z6258,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3885,Z7606,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4282 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),Z5199,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2222,Z5606,Z2222,Z2222⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6632 u44 44),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4462,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5296,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2421 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R (R Z6905 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4616,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1590 93),(R (R Z5391 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z5998,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3724,(R Z7354 u98 98),Z3724,Z3724⟩⟩,⟨⟨Z960,(R (R Z5094 u39 39) u103 103),Z960,Z960⟩,⟨(R Z1894 u39 39),Z5498,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2846 56),(R (R Z6404 u24 24) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z4143,(R (R Z7663 u24 24) u88 88),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4338 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z5221,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2274 124),Z5638,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3205,(R Z6741 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z441 65),Z4490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),Z5326,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2479 80),(R (R Z5763 u39 39) u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3495,(R Z7088 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z724,Z4651,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5423 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2647 56),(R (R Z6056 u24 24) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3774,(R Z7500 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨(R Z1972 u98 98),Z5525,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2968 u60 60),(R (R Z6464 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z4167,(R (R Z7734 u44 44) u98 98),Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4211,(R Z7776 u44 44),(R u65 Z25 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5146,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z5558,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u60 60),(R (R Z6541 u44 44) u98 98),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z266,(R (R Z4389 u39 39) u103 103),Z266,Z266⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z5675,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3294,(R (R (R Z6822 u24 24) u44 44) u88 88),Z3294,Z3294⟩⟩,⟨⟨(R Z506 u76 76),Z4534,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1508 29),Z5352,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z5809,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R Z7234 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5058,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),Z5452,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2750 56),Z6220,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3868,(R Z7563 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5172,Z1127,Z1127⟩,⟨Z2185,Z5588,Z2185,Z2185⟩,⟨(R u124 Z3079 124),Z6578,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z293,Z4435,Z293,Z293⟩,⟨(R Z1410 u92 92),(R (R Z5277 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2381,(R (R Z5709 u39 39) u103 103),Z2381,Z2381⟩,⟨Z3335,Z6861,Z3335,Z3335⟩⟩,⟨⟨Z555,Z4588,Z555,Z555⟩,⟨(R u29 Z1555 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z5856,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3671,(R Z7291 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z926,Z5077,Z926,Z926⟩,⟨Z1854,Z5479,Z1854,Z1854⟩,⟨(R u56 Z2789 56),(R Z6268 u44 44),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z4123,(R (R (R Z7644 u24 24) u88 88) u98 98),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4296,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5206,Z1193,Z1193⟩,⟨Z2230,(R (R Z5617 u39 39) u103 103),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6648 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z380 72),Z4467,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1471 29),Z5302,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5736,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3455,(R (R Z6947 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4623 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5398,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),(R Z6003 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3739,(R Z7363 u44 44),Z3739,Z3739⟩⟩,⟨⟨Z969,Z5100,Z969,Z969⟩,⟨(R Z1920 u103 103),Z5509,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6424 u44 44),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨Z4148,(R (R (R Z7667 u24 24) u44 44) u88 88),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4344,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1307,Z5226,Z1307,Z1307⟩,⟨(R u124 Z2282 124),Z5646,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3209,(R Z6757 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨(R u93 Z1492 93),Z5331,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z5769,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R (R Z7130 u44 44) u98 98),Z3501,Z3501⟩⟩,⟨⟨Z750,Z4668,Z750,Z750⟩,⟨Z1723,Z5430,Z1723,Z1723⟩,⟨Z2664,Z6118,Z2664,Z2664⟩,⟨Z3800,(R (R (R Z7505 u24 24) u44 44) u88 88),Z3800,Z3800⟩⟩,⟨⟨(R u28 Z997 28),Z5125,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2030,Z5531,Z2030,Z2030⟩,⟨(R u124 Z2976 124),(R (R Z6472 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4183,(R (R Z7741 u44 44) u98 98),Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4218,(R Z7786 u64 64),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5151,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R (R Z5564 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u124 Z3028 124),(R Z6548 u98 98),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4402,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1368 28),Z5253,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2326 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3303 124),(R Z6840 u98 98),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z510,Z4550,Z510,Z510⟩,⟨(R u93 Z1528 93),Z5356,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R (R Z5821 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3619,(R Z7249 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5062,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z5457,Z1822,Z1822⟩,⟨Z2769,(R Z6232 u64 64),Z2769,Z2769⟩,⟨Z3876,(R (R Z7572 u24 24) u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4252,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),Z5186,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z5593,Z2189,Z2189⟩,⟨(R u124 Z3084 124),(R Z6598 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4440 u39 39) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 Z1415 28),Z5283,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2386 45),Z5718,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R Z6865 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z559 u76 76),Z4595,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),Z5380,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2574 u98 98),Z5966,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3689,Z7311,Z3689,Z3689⟩⟩,⟨⟨Z931,Z5083,Z931,Z931⟩,⟨Z1864,(R (R Z5483 u39 39) u103 103),Z1864,Z1864⟩,⟨(R (R Z2834 u103 103) u120 120),Z6286,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z4131,(R (R Z7652 u24 24) u88 88),Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),Z5210,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2238,Z5623,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6664,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4474,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1475 29),Z5314,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5745,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3462,(R (R Z6973 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4630 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5407,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z6016,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,(R Z7376 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z979,Z5104,Z979,Z979⟩,⟨Z1936,Z5514,Z1936,Z1936⟩,⟨(R u113 Z2928 113),Z6440,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4154,(R (R (R Z7677 u24 24) u64 64) u88 88),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4352,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u28 Z1321 28),Z5230,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2303 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),Z6771,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4514,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1496 93),Z5338,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z5782,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,(R (R Z7176 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4675,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1765,(R (R Z5435 u39 39) u103 103),Z1765,Z1765⟩,⟨(R Z2677 u120 120),Z6140,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3830,(R (R Z7509 u24 24) u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u28 Z1004 28),Z5129,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u56 Z2047 56),Z5537,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2984 124),(R (R Z6480 u24 24) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4188,(R (R Z7747 u64 64) u98 98),Z4188,Z4188⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31734 ok31734)
