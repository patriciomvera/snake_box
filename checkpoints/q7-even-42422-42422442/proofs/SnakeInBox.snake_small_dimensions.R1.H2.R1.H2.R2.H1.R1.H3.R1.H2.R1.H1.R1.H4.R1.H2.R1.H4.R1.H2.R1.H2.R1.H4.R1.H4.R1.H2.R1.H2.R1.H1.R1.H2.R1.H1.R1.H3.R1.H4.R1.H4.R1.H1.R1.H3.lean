import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s23004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819747496393097256) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 140754333892628) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 9076897092324469669996) (lf 64327135043605) (lf 64327135043605)) (lf 1711436585126035516)) (node (node (lf 5167751181) (lf 8855337969871575646252) (lf 5167751181) (lf 5167751181)) (node (lf 3825655861) (lf 1130531063107223622) (lf 3825655861) (lf 3825655861)) (lf 1827031) (lf 3408207)) (node (node (lf 1237141) (lf 7822284277342989189172) (lf 1237141) (lf 1237141)) (node (lf 1153027620231151800) (lf 738667307118886924) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6912794663) (lf 900827139132686376)) (node (node (lf 2751782921) (lf 112158508171340) (lf 2751782921) (lf 2751782921)) (node (lf 5302231115) (lf 1099008059235991584) (lf 5302231115) (lf 5302231115)) (lf 62129856946281) (lf 105564055650368))) (node (node (node (lf 7158066364012550996100) (lf 918826688195428392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 138001863180320) (lf 12282405043) (lf 12282405043)) (lf 14430036119) (lf 3547567)) (node (node (lf 5436088335) (lf 7084360467899201519662) (lf 5436088335) (lf 5436088335)) (node (lf 12953526441) (lf 1130538761970434152) (lf 12953526441) (lf 12953526441)) (lf 827427) (lf 3375457)) (node (node (lf 14899396750) (lf 1008905280899776564) (lf 14899396750) (lf 14899396750)) (node (lf 117111747322053) (lf 1153052356020912142) (lf 117111747322053) (lf 117111747322053)) (lf 128108608430249) (lf 878307491996762156)) (node (node (lf 92919941079177) (lf 1130485978969063432) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 7674728330355460833316) (lf 114912724033677) (lf 114912724033677)) (lf 141303419347177) (lf 1080973874818842696))) (node (node (node (lf 11074183301) (lf 1008898683830009896) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025317) (lf 1130534359360454692) (lf 134702591025317) (lf 134702591025317)) (lf 761931) (lf 3260711)) (node (node (lf 10182981059645083369476) (lf 7527136368864564609070) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056363) (lf 6124994647185017716744) (lf 2056363) (lf 2056363)) (lf 1990819) (lf 3309933)) (node (node (lf 88255274414891845003001860) (lf 100063880265782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1098968476816801824) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 878301994572759086)) (node (node (lf 11745468587) (lf 1130504670935449612) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1153052357631524902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329169461) (lf 116561319788628))) (node (node (node (lf 10134610055) (lf 7084369473998944649260) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 1130517868027969592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820749) (lf 3522881)) (node (node (lf 10256777044238822162438) (lf 1080959575597367342) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9002758780282980319240) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3473789)) (node (node (lf 100617059377319) (lf 7896161332227578953792) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 1098986069003108384) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 107214463942708)) (node (node (lf 130304812884109) (lf 1130531059349127182) (lf 130304812884109) (lf 130304812884109)) (node (lf 7584096337) (lf 1153035867104346182) (lf 7584096337) (lf 7584096337)) (lf 135805928259798) (lf 6715398561528040243240)))) (node (node (node (node (lf 1138821) (lf 7527136365566029725736) (lf 1138821) (lf 1138821)) (node (lf 385069) (lf 1130504671606538262) (lf 385069) (lf 385069)) (node (lf 14295802005) (lf 1153056760912593012) (lf 14295802005) (lf 14295802005)) (lf 1720439936224313406)) (node (node (lf 11610988677) (lf 8855355984270085161004) (lf 11610988677) (lf 11610988677)) (node (lf 3825639465) (lf 1130538759688732742) (lf 3825639465) (lf 3825639465)) (lf 12986944728738600452128) (lf 3244369)) (node (node (lf 12416360585) (lf 8855337974269622157364) (lf 12416360585) (lf 12416360585)) (node (lf 565315) (lf 1098955282677235724) (lf 565315) (lf 565315)) (lf 15638257831) (lf 954855490918711336)) (node (node (lf 57727112241161) (lf 1008922871206674510) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 140753461166112) (lf 59928551710789) (lf 59928551710789)) (lf 7584211049) (lf 963875884313002048))) (node (node (node (lf 4630585349) (lf 8855355982071061905448) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 138004547862560) (lf 16308953267) (lf 16308953267)) (lf 15101255893) (lf 3326217)) (node (node (lf 270349) (lf 7896017207143898185774) (lf 270349) (lf 270349)) (node (lf 516147) (lf 1130538762238869612) (lf 516147) (lf 516147)) (lf 1925349) (lf 3490145)) (node (node (lf 6510092321) (lf 7822284278442500816950) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 9076861015148939018260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080992019110461608) (lf 918841537910636588)) (node (node (lf 128104447402121) (lf 1130511267736879112) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 8707800041680603316260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085498367919587536) (lf 1008918477656555596))) (node (node (node (lf 1543577607) (lf 7822203208151649861676) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424759972) (lf 1130504672680280102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810635) (lf 3244337)) (node (node (lf 12147925139) (lf 8265006131814288850990) (lf 12147925139) (lf 12147925139)) (node (lf 8389140541) (lf 936823494652723208) (lf 8389140541) (lf 8389140541)) (lf 7852597349) (lf 3309935)) (node (node (lf 99517413499013) (lf 1008906380411404342) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 936839987327189024) (lf 57729796874311) (lf 57729796874311)) (lf 110016382146554406048989228) (lf 918829992434565166)) (node (node (lf 15772016811) (lf 1130531059214909452) (lf 15772016811) (lf 15772016811)) (node (lf 5436465229) (lf 9076897063737167347768) (lf 5436465229) (lf 5436465229)) (lf 1103514964915290292) (lf 123158389555296))) (node (node (node (lf 13355901063) (lf 8264961094718503436332) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 1130537659237564472) (lf 135802102669479) (lf 135802102669479)) (lf 1843421) (lf 3227973)) (node (node (lf 1237127) (lf 954858786836348974) (lf 1237127) (lf 1237127)) (node (lf 12953575607) (lf 7674728314962298044424) (lf 12953575607) (lf 12953575607)) (lf 16443547813) (lf 3383707)) (node (node (lf 100617059360903) (lf 963875881695756352) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1098987168514752544) (lf 128106595147913) (lf 128106595147913)) (lf 62129856700463) (lf 1080962877555081268)) (node (node (lf 1062952877763674252) (lf 140754333843470) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132506252353741) (lf 1153055658313941062) (lf 132506252353741) (lf 132506252353741)) (lf 135805122822326) (lf 7822203205952626606120)))) (node (node (node (node (lf 1204359) (lf 864783495753891880) (lf 1204359) (lf 1204359)) (node (lf 368681) (lf 1130531059885998102) (lf 368681) (lf 368681)) (lf 1761367) (lf 17248813248)) (node (node (lf 1171471) (lf 7896161321232462676012) (lf 1171471) (lf 1171471)) (node (lf 101717107974313) (lf 1130534362313244752) (lf 101717107974313) (lf 101717107974313)) (lf 17248821471) (lf 3359063)) (node (node (lf 101165137297544) (lf 918833288352202804) (lf 101165137297544) (lf 101165137297544)) (node (lf 1663171) (lf 1153055654421626892) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 92369916493864)) (node (node (lf 31338833158153) (lf 1008922873085821012) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 6789149506826970382372) (lf 59928820162573) (lf 59928820162573)) (lf 7584194641) (lf 1080969474624847936))) (node (node (node (lf 4630683653) (lf 1080956277062484008) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 138005219033120) (lf 31339638464533) (lf 31339638464533)) (lf 1843415) (lf 3178789)) (node (node (lf 663561) (lf 7527091332868290822190) (lf 663561) (lf 663561)) (node (lf 1548467) (lf 140754334629998) (lf 1548467) (lf 1548467)) (lf 1925351) (lf 3195235)) (node (node (lf 1368227) (lf 7896107283534492270646) (lf 1368227) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 140747554947094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1080992018976014504) (lf 1008913530458210348)) (node (node (lf 128105521160329) (lf 1130533257969762312) (lf 128105521160329) (lf 128105521160329)) (node (lf 52232238784583) (lf 8707908128071660404772) (lf 52232238784583) (lf 52232238784583)) (lf 16577896691) (lf 112161125793868))) (node (node (node (lf 4764852231) (lf 783720901484331052) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 1130531060959739942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3178809)) (node (node (lf 12147925125) (lf 8265042160611307880494) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 6789140484234552836104) (lf 12953559221) (lf 12953559221)) (lf 7315693605) (lf 3424633)) (node (node (lf 8412526037914533249156) (lf 7822338327135587500096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 891813885987192864) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823917) (lf 1008901984982138926)) (node (node (lf 3020201997) (lf 1130538755796418572) (lf 3020201997) (lf 3020201997)) (node (lf 6510223439) (lf 8707800059272789360708) (lf 6510223439) (lf 6510223439)) (lf 974963) (lf 6641602578033813061672))) (node (node (node (lf 11342520455) (lf 864785691690139692) (lf 11342520455) (lf 11342520455)) (node (lf 7010591510958326464662) (lf 1130517868833275972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826911) (lf 3211591)) (node (node (lf 14429642887) (lf 8855446057362144362542) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 8707800026287440527368) (lf 1564855) (lf 1564855)) (lf 7449944167) (lf 3506559)) (node (node (lf 8486322021408760414342) (lf 7822338331533634011208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012101) (lf 1071971067906097184) (lf 15638012101) (lf 15638012101)) (lf 132507192058031) (lf 900827140072210486)) (node (node (lf 3154436111) (lf 1130504671472320532) (lf 3154436111) (lf 3154436111)) (node (lf 131955422757064) (lf 9076861048134287851600) (lf 131955422757064) (lf 131955422757064)) (lf 7986815033) (lf 783718702461075496)))) (node (node (node (node (lf 1335435) (lf 7896107275837910876200) (lf 1335435) (lf 1335435)) (node (lf 925737) (lf 140754333909014) (lf 925737) (lf 925737)) (lf 65426780905495) (lf 3219847)) (node (node (lf 95667109314694) (lf 8855401020266358947884) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639145) (lf 140754334384208) (lf 12416639145) (lf 12416639145)) (lf 141302345474257) (lf 3440987)) (node (node (lf 14765490324) (lf 98964368638004) (lf 14765490324) (lf 14765490324)) (node (lf 97926090784102505085681668) (lf 140747018076174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1908841) (lf 878300894926897196)) (node (node (lf 7046897705) (lf 138005084799003) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 1153012775078117412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507192107217) (lf 918844288233209928))) (node (node (node (lf 13221568645) (lf 954855488301465640) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 1130511269615927332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1745097) (lf 3309861)) (node (node (lf 12013707411) (lf 8264961095818015064110) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 140754334679156) (lf 1564843) (lf 1564843)) (lf 1990891) (lf 3309929)) (node (node (lf 29140078370853) (lf 918834387863830582) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 9076897045045469675542) (lf 963880284776317062) (lf 963880284776317062)) (lf 68727060930667) (lf 107213927448620)) (node (node (lf 8560118005452542083208) (lf 140754333794312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61029271330887) (lf 8560118003799113007142) (lf 61029271330887) (lf 61029271330887)) (lf 68727329415253) (lf 131954482479182))) (node (node (node (lf 9597689991) (lf 7822230229749414133804) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508503) (lf 1130538757541249062) (lf 65424767508503) (lf 65424767508503)) (lf 1810525) (lf 3350935)) (node (node (lf 1237015) (lf 8265060175009817395246) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 1153011673687425032) (lf 1548469) (lf 1548469)) (lf 15906709733) (lf 3375485)) (node (node (lf 88859811120685952419553314) (lf 954868679756595264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512069) (lf 1098979471933243424) (lf 13490512069) (lf 13490512069)) (lf 8855504637150434525356) (lf 878301994975412276)) (node (node (lf 130303739125925) (lf 1130504671069667342) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 9076897070334237114436) (lf 6510223437) (lf 6510223437)) (lf 974903) (lf 7895981175048344272936))) (node (node (node (lf 80396297311661228071944203) (lf 8855301941074556616748) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076653869361651826838) (lf 1130537660042870852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376054863) (lf 3342663)) (node (node (lf 14429642887) (lf 7822239241346715402292) (lf 14429642887) (lf 14429642887)) (node (lf 4362543137) (lf 9076861008551869251592) (lf 4362543137) (lf 4362543137)) (lf 7449927751) (lf 819747502097350696)) (node (node (lf 31338833174565) (lf 1080973870054113352) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399305) (lf 1071984262045827104) (lf 14027399305) (lf 14027399305)) (lf 131957436268718) (lf 107214598537270)) (node (node (lf 96218744414351) (lf 1130533258775068692) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718215763) (lf 1153056758496673872) (lf 7718215763) (lf 7718215763)) (lf 2056427) (lf 8264952085320225423400))))) (node (node (node (node (node (lf 286725) (lf 7896026211044618059816) (lf 286725) (lf 286725)) (node (lf 855780147877691534) (lf 137998775877654) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879364) (lf 1153055660864077932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 210014640652382)) (node (node (lf 11610988683) (lf 900814491796176940) (lf 11610988683) (lf 11610988683)) (node (lf 4362543159) (lf 1130533262130511942) (lf 4362543159) (lf 4362543159)) (lf 1843297) (lf 3457359)) (node (node (lf 12416376969) (lf 7896071253637961613364) (lf 12416376969) (lf 12416376969)) (node (lf 140750441922748) (lf 747674506507845644) (lf 140750441922748) (lf 140750441922748)) (lf 16040927463) (lf 918826688060915747)) (node (node (lf 7046766631) (lf 7896161338824648720460) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 1108015258624950304) (lf 5302214667) (lf 5302214667)) (lf 62129856946257) (lf 107215269249088))) (node (node (node (lf 1089541) (lf 7822338313941447966760) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 138001997414432) (lf 12148170899) (lf 12148170899)) (lf 16577650839) (lf 3178761)) (node (node (lf 663567) (lf 7527082325669036064814) (lf 663567) (lf 663567)) (node (lf 864792845495992488) (lf 140754334580840) (lf 864792845495992488) (lf 864792845495992488)) (lf 876647) (lf 3408225)) (node (node (lf 14899724438) (lf 7379562420672666271798) (lf 14899724438) (lf 14899724438)) (node (lf 7822338331541218279556) (lf 1098959680723746836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132506789388457) (lf 900814494413422636)) (node (node (lf 128104447402149) (lf 1130493675550572552) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 7674737337554715590692) (lf 130306155323533) (lf 130306155323533)) (lf 132507057856721) (lf 109964250021960))) (node (node (node (lf 13221666949) (lf 6641611587432091074604) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025301) (lf 1130537657895387172) (lf 134702591025301) (lf 134702591025301)) (lf 12765570287955020955674) (lf 3309863)) (node (node (lf 1220755) (lf 864786791201767470) (lf 1220755) (lf 1220755)) (node (lf 1126004373065187498) (lf 7305586267904576503816) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 8929278100447367282850) (lf 3162479)) (node (node (lf 99517413531813) (lf 954863184882860086) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 1107975676205760544) (lf 44535120453701) (lf 44535120453701)) (lf 62129722466349) (lf 864786796906020910)) (node (node (lf 11611234443) (lf 1130511268005314572) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 9076897053841562697766) (lf 1712209) (lf 1712209)) (lf 134706416615636) (lf 1008923977362178134))) (node (node (node (lf 11208351879) (lf 7379517379178834346028) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 1130531062167699512) (lf 101717107957927) (lf 101717107957927)) (lf 8389369941) (lf 3547567)) (node (node (lf 1237139) (lf 95665833754670) (lf 1237139) (lf 1237139)) (node (lf 532543) (lf 1153012773199069192) (lf 532543) (lf 532543)) (lf 15906676933) (lf 3506557)) (node (node (lf 127005338443943) (lf 8265096213702441074752) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614601) (lf 1107993268392067104) (lf 114912455614601) (lf 114912455614601)) (lf 7584211051) (lf 954862087988478004)) (node (node (lf 846771849111306380) (lf 1130534357884059662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553901350691461298487368) (lf 9076861042636729712710) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 135805928259766) (lf 7084333443002902364200)))) (node (node (node (node (lf 1335429) (lf 7822284270745919422504) (lf 1335429) (lf 1335429)) (node (lf 385065) (lf 1130511268676403222) (lf 385065) (lf 385065)) (lf 16443416725) (lf 141303419248833)) (node (node (lf 13758472325) (lf 954857684640317484) (lf 13758472325) (lf 13758472325)) (node (lf 4362543145) (lf 140754334302278) (lf 4362543145) (lf 4362543145)) (lf 1585320401457250336) (lf 3375445)) (node (node (lf 1220745) (lf 918833285265195060) (lf 1220745) (lf 1220745)) (node (lf 581699) (lf 1107962482066194444) (lf 581699) (lf 581699)) (lf 16577847527) (lf 954870334661230632)) (node (node (lf 3825541157) (lf 116556554731598) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 1108019656671526944) (lf 42336231399437) (lf 42336231399437)) (lf 7584211025) (lf 963877535526600768))) (node (node (node (lf 2483134469) (lf 918826691282436136) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 138004682096672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14430150857) (lf 3457291)) (node (node (lf 663565) (lf 8264952088618760306734) (lf 663565) (lf 663565)) (node (lf 516123) (lf 140754334613612) (lf 516123) (lf 516123)) (lf 1990885) (lf 3514795)) (node (node (lf 303139) (lf 7896071254737473241142) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9076897043945958047764) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 94568939372588)) (node (node (lf 101716168319113) (lf 1130512367248523272) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 8781587017975575740452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153054011731804368) (lf 1008918479804039244))) (node (node (node (lf 2617319431) (lf 7895990184446622285868) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759956) (lf 1130511269750145062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056413) (lf 3375413)) (node (node (lf 1220741) (lf 8855301942174068244526) (lf 1220741) (lf 1220741)) (node (lf 4094074925) (lf 1107960283042938888) (lf 4094074925) (lf 4094074925)) (lf 7047258181) (lf 3342703)) (node (node (lf 6641602578041397330052) (lf 8265042170506912530496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 1098969576328445984) (lf 44535120453641) (lf 44535120453641)) (lf 132507057873101) (lf 95668451000366)) (node (node (lf 1417261) (lf 1130533258238197772) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1153055657374416952) (lf 53331750412361) (lf 53331750412361)) (lf 1103514964915290292) (lf 131952335093872))) (node (node (node (lf 13356032135) (lf 819749698503360556) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669463) (lf 1130538758749208632) (lf 135802102669463) (lf 135802102669463)) (lf 14832804045) (lf 3293509)) (node (node (lf 1499287) (lf 8265105211006091182126) (lf 1499287) (lf 1499287)) (node (lf 12953575599) (lf 1153029265873731592) (lf 12953575599) (lf 12953575599)) (lf 15369543845) (lf 3408255)) (node (node (lf 127005875364007) (lf 8855446067257749012544) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 1107994367903711264) (lf 14027399365) (lf 14027399365)) (lf 7449731119) (lf 98966986260532)) (node (node (lf 8707709974640019669132) (lf 137998641659924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 8707908152260916215888) (lf 132506252353737) (lf 132506252353737)) (lf 1112522164304265398) (lf 7895990182247599030312)))) (node (node (node (node (lf 1335431) (lf 7527172394363048755240) (lf 1335431) (lf 1335431)) (node (lf 532525) (lf 1130533258909286422) (lf 532525) (lf 532525)) (lf 65426781003847) (lf 141303352131776)) (node (node (lf 5301985295) (lf 8265096202707324796972) (lf 5301985295) (lf 5301985295)) (node (lf 12416639157) (lf 1130537660848177232) (lf 12416639157) (lf 12416639157)) (lf 141302345490641) (lf 3424599)) (node (node (lf 12684796045) (lf 954862082686828596) (lf 12684796045) (lf 12684796045)) (node (lf 1728707) (lf 891790796242812942) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 107213659013160)) (node (node (lf 57728185999397) (lf 8855446079352376918102) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625468997) (lf 7674593222366639472676) (lf 59929625468997) (lf 59929625468997)) (lf 7584161873) (lf 105564056027200))) (node (node (node (lf 4630814725) (lf 92367298871336) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 17181925408) (lf 64325255864357) (lf 64325255864357)) (lf 1761481) (lf 3195173)) (node (node (lf 663585) (lf 819750794927980590) (lf 663585) (lf 663585)) (node (lf 1548459) (lf 1108019656671526939) (lf 1548459) (lf 1548459)) (lf 1990887) (lf 3342691)) (node (node (lf 1400995) (lf 8855337975369133785142) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 7674584207470803320854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449976939) (lf 1080958479508570156)) (node (node (lf 828755251310133384) (lf 1130534357481406472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028331806791) (lf 9076861023945032040484) (lf 61028331806791) (lf 61028331806791)) (lf 16443662515) (lf 112163273277516))) (node (node (node (lf 2617434119) (lf 7084360466799689891884) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 1130533259983028262) (lf 1499191) (lf 1499191)) (lf 2056403) (lf 3391803)) (node (node (lf 14295670933) (lf 8855337970971087274030) (lf 14295670933) (lf 14295670933)) (node (lf 12953559213) (lf 7674584199774221926408) (lf 12953559213) (lf 12953559213)) (lf 7852564549) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 7896125303430559924288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 936849882931986464) (lf 57729259970569) (lf 57729259970569)) (lf 132507057627309) (lf 1080959579020197934)) (node (node (lf 7315234853) (lf 140754333827084) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 1153035866970128452) (lf 7583965263) (lf 7583965263)) (lf 7986896983) (lf 6715389554328785485864))) (node (node (node (lf 11342520453) (lf 7822284272944942678060) (lf 11342520453) (lf 11342520453)) (node (lf 9076653869361651925158) (lf 1130531062973005892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338135) (lf 3227975)) (node (node (lf 12282159251) (lf 1008901982364893230) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 9002947931467330224136) (lf 1564847) (lf 1564847)) (lf 7986815079) (lf 3539327)) (node (node (lf 8486322024707295297670) (lf 8855355999663247949896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1098992666072973344) (lf 13490495625) (lf 13490495625)) (lf 131957436268774) (lf 918841538581725238)) (node (node (lf 7449468967) (lf 1130511268542185492) (lf 7449468967) (lf 7449468967)) (node (lf 131956429430988) (lf 1153051260938453072) (lf 131956429430988) (lf 131956429430988)) (lf 7852597305) (lf 7379508369780556333096)))) (node (node (node (node (lf 1597579) (lf 8265042157312772997160) (lf 1597579) (lf 1597579)) (node (lf 925761) (lf 137999715434528) (lf 925761) (lf 925761)) (lf 12618104422856248672326) (lf 3350935)) (node (node (lf 122893) (lf 963864886579478572) (lf 122893) (lf 122893)) (node (lf 106115288703145) (lf 1130533264412213352) (lf 106115288703145) (lf 106115288703145)) (lf 17248821457) (lf 3473755)) (node (node (lf 14765490316) (lf 7896161325630509187124) (lf 14765490316) (lf 14765490316)) (node (lf 97926681079912863791333380) (lf 7674584203072756809742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 108807456308923179341512744) (lf 819749701120606252)) (node (node (lf 7046766601) (lf 1130480481410842632) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947084) (lf 7674674287159932289060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419363561) (lf 109962102161480))) (node (node (node (lf 10000375941) (lf 8265105207707556298792) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 1130512369127571492) (lf 101716973740197) (lf 101716973740197)) (lf 1843401) (lf 3326245)) (node (node (lf 12013723795) (lf 8855256906177794457646) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 140754334695542) (lf 2056383) (lf 2056383)) (lf 1925315) (lf 3342697)) (node (node (lf 88253503491431971867082756) (lf 954863182198456374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 828752495148040224) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129722712141) (lf 810743601377476654)) (node (node (lf 1044936279962468488) (lf 1130484879725854732) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197523471) (lf 1153022670817132582) (lf 61028197523471) (lf 61028197523471)) (lf 8389566549) (lf 13087244366))) (node (node (node (lf 10134560903) (lf 7896017206044386557996) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 140754334040102) (lf 30239992635415) (lf 30239992635415)) (lf 6510321749) (lf 3375425)) (node (node (lf 47832446984211) (lf 8855355985369596788782) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548461) (lf 6789149491433807593480) (lf 1548461) (lf 1548461)) (lf 16443580645) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 963875879145553984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 1107986671322202144) (lf 128106595147973) (lf 128106595147973)) (lf 1080994218401956012) (lf 864790095440904244)) (node (node (lf 103915460010125) (lf 1130511268139532302) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965261) (lf 1153055658179723332) (lf 7583965261) (lf 7583965261)) (lf 7986667575) (lf 8264916056523206393896))) (node (node (node (lf 9597722763) (lf 864785694777147436) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1130538759554515012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778327) (lf 3457357)) (node (node (lf 14429905047) (lf 7379562419573154644020) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 9076897037348888281096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7449927719) (lf 878301994170105896)) (node (node (lf 22542605918217) (lf 954875276826361932) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 1099005860212703264) (lf 128107132035209) (lf 128107132035209)) (lf 131957436235950) (lf 900827140743299136)) (node (node (lf 131403384971431) (lf 1130534358286712852) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 9076861061328427384936) (lf 14295916691) (lf 14295916691)) (lf 1711436585663037532) (lf 810740300225347624))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264961092519480180776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 1130493676490096662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 1153056760375722092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 210014640521278)) (node (node (lf 13758472331) (lf 7822338316140471222316) (lf 13758472331) (lf 13758472331)) (node (lf 35737953542185) (lf 1130534361642156102) (lf 35737953542185) (lf 35737953542185)) (lf 1585320401457348688) (lf 3490127)) (node (node (lf 1237129) (lf 8265006135112823734324) (lf 1237129) (lf 1237129)) (node (lf 140750441922744) (lf 828739301008474124) (lf 140750441922744) (lf 140750441922744)) (lf 16577798375) (lf 918841537642201128)) (node (node (lf 31338833174537) (lf 954875279510765644) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 140753326932000) (lf 13758980235) (lf 13758980235)) (lf 7584211053) (lf 954868685058244672))) (node (node (node (lf 1409359877) (lf 7896125290236420390952) (lf 1409359877) (lf 1409359877)) (node (lf 16308936883) (lf 138002668584992) (lf 16308936883) (lf 16308936883)) (lf 135804116066455) (lf 3211529)) (node (node (lf 106505) (lf 810743595673223214) (lf 106505) (lf 106505)) (node (lf 516157) (lf 1130534364192292972) (lf 516157) (lf 516157)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 14899724430) (lf 7527136373262611120182) (lf 14899724430) (lf 14899724430)) (node (lf 8412634141899923931268) (lf 1107966880112705556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789159081) (lf 900827139401121836)) (node (node (lf 101716168335497) (lf 1130494775062216712) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886822541) (lf 1153030367264423972) (lf 130305886822541) (lf 130305886822541)) (lf 141303419347153) (lf 112163272900684))) (node (node (node (lf 13221798021) (lf 7084333445201925619756) (lf 13221798021) (lf 13221798021)) (node (lf 134702322458773) (lf 1130538757407031332) (lf 134702322458773) (lf 134702322458773)) (lf 1827037) (lf 3326247)) (node (node (lf 12147925139) (lf 7822284274044454305838) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 9002686722688942260232) (lf 4362575925) (lf 4362575925)) (lf 1876069) (lf 3244399)) (node (node (lf 99517145063557) (lf 8265105215404137693238) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 140748494503968) (lf 57729259987013) (lf 57729259987013)) (lf 68726792233005) (lf 900815593925050414)) (node (node (lf 15772000427) (lf 1130512367516958732) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 1153055656166457382) (lf 53331750412365) (lf 53331750412365)) (lf 134706416615604) (lf 1080987066810892384))) (node (node (node (lf 13355835527) (lf 7527091331768779194412) (lf 13355835527) (lf 13355835527)) (node (lf 105015777091751) (lf 1130533261190987832) (lf 105015777091751) (lf 105015777091751)) (lf 8389369933) (lf 3178821)) (node (node (lf 12282159251) (lf 7896161322331974303790) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 8560117987306438590472) (lf 516151) (lf 516151)) (lf 15906676901) (lf 3539325)) (node (node (lf 100616656707719) (lf 954868682440998976) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638012103) (lf 140750642249760) (lf 15638012103) (lf 15638012103)) (lf 7584211023) (lf 954870335466537012)) (node (node (lf 1062952877763674276) (lf 1130537656418992142) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556937) (lf 1153051260267364422) (lf 123709085556937) (lf 123709085556937)) (lf 135805928128694) (lf 7379481348182792060968)))) (node (node (node (node (lf 1597573) (lf 7896071247040891846696) (lf 1597573) (lf 1597573)) (node (lf 532527) (lf 1130512368188047382) (lf 532527) (lf 532527)) (lf 134704470204565) (lf 17248944352)) (node (node (lf 13758734477) (lf 963864884029276204) (lf 13758734477) (lf 13758734477)) (node (lf 11511056563710617616424) (lf 1130531063778312272) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1585320401323032608) (lf 3391829)) (node (node (lf 1515669) (lf 7822338320538517733428) (lf 1515669) (lf 1515669)) (node (lf 1614019) (lf 7674584201973245181964) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 1008898686447255592)) (node (node (lf 2751766537) (lf 1008923970718318670) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162629) (lf 140753863868448) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695761) (lf 1008911880586788928))) (node (node (node (lf 4630618117) (lf 963862685006020648) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 138005084799008) (lf 1482805) (lf 1482805)) (lf 1761493) (lf 3277077)) (node (node (lf 270345) (lf 810743598760230958) (lf 270345) (lf 270345)) (node (lf 11584834534455200006170) (lf 1130537662861443182) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1876163) (lf 3539297)) (node (node (lf 319523) (lf 8265006136212335362102) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 1153055654958497812) (lf 47834058006599) (lf 47834058006599)) (lf 1049465172316979368) (lf 963864889196724268)) (node (node (lf 128105521160357) (lf 1130517864806744072) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854107422429315212) (lf 9002947946860493013028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1990771) (lf 1080976071694614604))) (node (node (node (lf 4764803079) (lf 8264925065921484406828) (lf 4764803079) (lf 4764803079)) (node (lf 9002839869819446395028) (lf 1130512369261789222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3424565)) (node (node (lf 1482901) (lf 864786794288775214) (lf 1482901) (lf 1482901)) (node (lf 8389107765) (lf 140746615422984) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 3482023)) (node (node (lf 8412526040113757855906) (lf 8855337980866691924032) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 1107976775717404704) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873069) (lf 107214061289518)) (node (node (lf 3020251173) (lf 1130534357749841932) (lf 3020251173) (lf 3020251173)) (node (lf 5436465225) (lf 7674737355146901635140) (lf 5436465225) (lf 5436465225)) (lf 134705476960436) (lf 131954482577520))) (node (node (node (lf 1122313) (lf 7379562415175108132908) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 140754334187576) (lf 135802505322663) (lf 135802505322663)) (lf 1810645) (lf 3342661)) (node (node (lf 1761431) (lf 8855401021365870575662) (lf 1761431) (lf 1761431)) (node (lf 1581247) (lf 7674737322161552801800) (lf 1581247) (lf 1581247)) (lf 9003074085041038983332) (lf 3441023)) (node (node (lf 6715398561535624495238) (lf 1008911877969543232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 140750776483872) (lf 128107132035269) (lf 128107132035269)) (lf 110620845065368920025317422) (lf 107214464319540)) (node (node (lf 1062952877763625100) (lf 1130493676355878932) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898653896) (lf 1153049061915164752) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7986913385) (lf 8264925063722461151272)))) (node (node (node (node (lf 1597575) (lf 900812289685913640) (lf 1597575) (lf 1597575)) (node (lf 925741) (lf 1130534358420930582) (lf 925741) (lf 925741)) (lf 47834326425623) (lf 3187075)) (node (node (lf 11745222795) (lf 954857687324721196) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719529) (lf 1130538760359821392) (lf 106115288719529) (lf 106115288719529)) (lf 15101305041) (lf 3359067)) (node (node (lf 12617678988) (lf 963869282075787316) (lf 12617678988) (lf 12617678988)) (node (lf 46734412161093) (lf 1071934784021987342) (lf 46734412161093) (lf 46734412161093)) (lf 15503777959) (lf 783720904101576748)) (node (node (lf 57727112224777) (lf 1080987064193646688) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 8560036937906308562980) (lf 51132458639373) (lf 51132458639373)) (lf 132507192107241) (lf 107215269625920))) (node (node (node (lf 9463472261) (lf 8265096200508301541416) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 1130494776941264932) (lf 64325255864341) (lf 64325255864341)) (lf 15101239497) (lf 3227941)) (node (node (lf 1543675923) (lf 7822239238048180518958) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 1130538762775740532) (lf 2056381) (lf 2056381)) (lf 1892547) (lf 3178857)) (node (node (lf 1466531) (lf 7822338321638029361206) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 7305658333195195957270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960235) (lf 1080971124496269356)) (node (node (lf 1044936279962468516) (lf 1130537656016338952) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523106831) (lf 9076897052742051069988) (lf 44535523106831) (lf 44535523106831)) (lf 16577880275) (lf 116561319460942))) (node (node (node (lf 4764917767) (lf 7379508371979579588652) (lf 4764917767) (lf 4764917767)) (node (lf 31339772698647) (lf 1130534359494672422) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 3473723)) (node (node (lf 12147925125) (lf 918829986730311726) (lf 12147925125) (lf 12147925125)) (node (lf 1581245) (lf 8560027915313891016712) (lf 1581245) (lf 1581245)) (lf 7852564517) (lf 3187075)) (node (node (lf 1368103) (lf 8265060184905422045248) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1044936275599491104) (lf 57729796874249) (lf 57729796874249)) (lf 1080994218402152652) (lf 1080971124630487086)) (node (node (lf 7315234829) (lf 1130493675953225742) (lf 7315234829) (lf 7315234829)) (node (lf 53331750395977) (lf 1153049061109858372) (lf 53331750395977) (lf 53331750395977)) (lf 974951) (lf 7084324435803647606824))) (node (node (node (lf 13490266249) (lf 7896071249239915102252) (lf 13490266249) (lf 13490266249)) (node (lf 9076653869361651925142) (lf 1130533261996294212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510338127) (lf 3260743)) (node (node (lf 14429642899) (lf 7084369478396991160372) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 1153035862943596552) (lf 1581121) (lf 1581121)) (lf 7047274567) (lf 774711505823563816)) (node (node (lf 1384489) (lf 1080973869248528456) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1107999865461932064) (lf 128106595131529) (lf 128106595131529)) (lf 1080995317913796782) (lf 963877534855512118)) (node (node (lf 7449468943) (lf 1130517865612050452) (lf 7449468943) (lf 7449468943)) (node (lf 131956429430984) (lf 9076897076931306881104) (lf 131956429430984) (lf 131956429430984)) (lf 206716105818168) (lf 7527082322370501181480)))) (node (node (node (node (lf 1335443) (lf 8855337967672552390696) (lf 1335443) (lf 1335443)) (node (lf 11216124835161132335144) (lf 137999849668640) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 12618104422856248672278) (lf 3449251)) (node (node (lf 122889) (lf 8855446056262632734764) (lf 122889) (lf 122889)) (node (lf 12953526453) (lf 1130534363923857512) (lf 12953526453) (lf 12953526453)) (lf 843877) (lf 3490139)) (node (node (lf 120958896734348) (lf 8265096207105371308084) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681115941660810297348) (lf 1153012773601722382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404873) (lf 878301994438541356)) (node (node (lf 57728185999369) (lf 1130481580922486792) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 8560118002699601379364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192074449) (lf 109964249645128))) (node (node (node (lf 11074117765) (lf 8855401018067335692328) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447589) (lf 1130531060825522212) (lf 103916265447589) (lf 103916265447589)) (lf 123159665344712) (lf 3162407)) (node (node (lf 945853788350218387) (lf 819750798014988334) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1466539) (lf 630578716770140168) (lf 1466539) (lf 1466539)) (lf 1925283) (lf 3195245)) (node (node (lf 88255274414894044227608610) (lf 963870381587415094) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 936838887815544864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792478797) (lf 819750800632234030)) (node (node (lf 1044936279962452104) (lf 1130493675819008012) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 1153035864956862502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566517) (lf 1008922877850550356))) (node (node (node (lf 11208302727) (lf 8264952087519248678956) (lf 11208302727) (lf 11208302727)) (node (lf 34638307581975) (lf 1130511270958104632) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3408193)) (node (node (lf 1252030384766599174) (lf 918829989817319470) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1564735) (lf 7305658325498614562824) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 1008911876090347584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 140749836845088) (lf 110514274869385) (lf 110514274869385)) (lf 1067481769849749676) (lf 878307492533633076)) (node (node (lf 130304812884133) (lf 1130512367651176462) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 8560226107782356140102) (lf 62128917192777) (lf 62128917192777)) (lf 7986896951) (lf 8855211866882985787432))) (node (node (node (lf 909820592747806859) (lf 7527172396562072010796) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1515577) (lf 140754334285892) (lf 1515577) (lf 1515577)) (lf 778319) (lf 3490125)) (node (node (lf 118209782145159) (lf 7527136372163099492404) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115624304824) (lf 1153055654153191432) (lf 106115624304824) (lf 106115624304824)) (lf 7986798663) (lf 864783498371137576)) (node (node (lf 57727112241189) (lf 963882476215320652) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012041) (lf 1108013059601661984) (lf 15638012041) (lf 15638012041)) (lf 131407344877742) (lf 918839888039215168)) (node (node (lf 105015105872015) (lf 1130537656821645332) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1153055660595642472) (lf 14430134419) (lf 14430134419)) (lf 1711436585663037500) (lf 7379517376979811090472))))) (node (node (node (node (node (lf 1106053) (lf 7379562412976084877352) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 1130494776001740822) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 9076897093423981297774) (lf 16443416773) (lf 16443416773)) (lf 210014103650366)) (node (node (lf 112711552835723) (lf 8265060173910305767468) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362543157) (lf 1130537660177088582) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348640) (lf 3211601)) (node (node (lf 1515671) (lf 864790092823658548) (lf 1515671) (lf 1515671)) (node (lf 140750441906360) (lf 936825693675978764) (lf 140750441906360) (lf 140750441906360)) (lf 15638257863) (lf 92364211552291)) (node (node (lf 57728185999399) (lf 8265105227498765598796) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 1108016358136594464) (lf 1679437) (lf 1679437)) (lf 62129856913489) (lf 954870336271843392))) (node (node (node (lf 2483101701) (lf 8265060171711282511912) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 138004279394336) (lf 12282388627) (lf 12282388627)) (lf 9076798001593970114710) (lf 3293449)) (node (node (lf 5435924489) (lf 7822230230848925761582) (lf 5435924489) (lf 5435924489)) (node (lf 499739) (lf 1130537662727225452) (lf 499739) (lf 499739)) (lf 1892581) (lf 3473761)) (node (node (lf 122058542596238) (lf 864791189248278582) (lf 122058542596238) (lf 122058542596238)) (node (lf 8412670170696942895236) (lf 7674584206371291693076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080992019110461640) (lf 918828892922937388)) (node (node (lf 128105521160359) (lf 1130504670667014152) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 8560226089090658467876) (lf 130306960629901) (lf 130306960629901)) (lf 141303419314385) (lf 954875284275494988))) (node (node (node (lf 1105927) (lf 7379481350381815316524) (lf 1105927) (lf 1105927)) (node (lf 6936804533563976614036) (lf 140754334023716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810643) (lf 3178801)) (node (node (lf 14295408787) (lf 7896071250339426730030) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 828737101985218568) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 3285391)) (node (node (lf 125906229469349) (lf 8855401025763917086774) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 828753594659684384) (lf 40136939708425) (lf 40136939708425)) (lf 110016824881924623630630988) (lf 900827139535339566)) (node (node (lf 11745452171) (lf 1130517865075179532) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 9076861034940148318264) (lf 62127843434573) (lf 62127843434573)) (lf 134706416484532) (lf 1080987068958376032))) (node (node (node (lf 11208417415) (lf 7896026213243641315372) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 1130534360702631992) (lf 101717107859607) (lf 101717107859607)) (lf 15101305037) (lf 3195205)) (node (node (lf 14429642899) (lf 8265096203806836424750) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 1153022668803866632) (lf 516143) (lf 516143)) (lf 16443547845) (lf 3359103)) (node (node (lf 127004935774343) (lf 8265105220901695832128) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512009) (lf 936857579513495584) (lf 13490512009) (lf 13490512009)) (lf 7584210991) (lf 1008913530995081268)) (node (node (lf 1062944631225090188) (lf 1130538755930636302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 9076897071433748742214) (lf 132505178579145) (lf 132505178579145)) (lf 1112522164304265398) (lf 783718699374067752)))) (node (node (node (node (lf 1138823) (lf 8265006128515753967656) (lf 1138823) (lf 1138823)) (node (lf 925743) (lf 1130517865746268182) (lf 925743) (lf 925743)) (lf 9003002017000365523092) (lf 17248944320)) (node (node (lf 918828891447050372) (lf 1008900880974069804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719541) (lf 1130533262801600592) (lf 106115288719541) (lf 106115288719541)) (lf 15101321425) (lf 3424597)) (node (node (lf 1515657) (lf 8265060178308352278580) (lf 1515657) (lf 1515657)) (node (lf 1630403) (lf 9076861010750892507148) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 1008913530189774888)) (node (node (lf 7046766629) (lf 8855446078252865290324) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 140753998102560) (lf 44535388872717) (lf 44535388872717)) (lf 7584194665) (lf 1008913531800387648))) (node (node (node (lf 2483200005) (lf 1008898681950814248) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 135247849324571) (lf 31339638579221) (lf 31339638579221)) (lf 15101255881) (lf 3277079)) (node (node (lf 5436088329) (lf 7084369475098456277038) (lf 5436088329) (lf 5436088329)) (node (lf 1564861) (lf 1130538762373087342) (lf 1564861) (lf 1564861)) (lf 1876131) (lf 3162467)) (node (node (lf 1351843) (lf 864791192335286326) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 1107967979624333334) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1080992019110232232) (lf 1008900885470511148)) (node (node (lf 128104447385737) (lf 1130531058946473992) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139655) (lf 9076734923155465437220) (lf 44535523139655) (lf 44535523139655)) (lf 7986913395) (lf 1080976073842098252))) (node (node (node (lf 2617368583) (lf 8855220876281263800364) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 1130517866820010022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3424567)) (node (node (lf 1745045) (lf 900815588220796974) (lf 1745045) (lf 1745045)) (node (lf 8389107757) (lf 6125057697579801018376) (lf 8389107757) (lf 8389107757)) (lf 7315693637) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 918839882334961728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 140748628738080) (lf 57729796874309) (lf 57729796874309)) (lf 132507057823949) (lf 954858789453594670)) (node (node (lf 4094009381) (lf 1130537656284774412) (lf 4094009381) (lf 4094009381)) (node (lf 62128917192783) (lf 8560226106682844512324) (lf 62128917192783) (lf 62128917192783)) (lf 2023543) (lf 6420241649148895789096))) (node (node (node (lf 9740205152082650513412) (lf 7527136367765052981292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 1130512371275055172) (lf 135801968320663) (lf 135801968320663)) (lf 1810637) (lf 3162439)) (node (node (lf 12282159239) (lf 963865986091106350) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 8560226073697495678984) (lf 12819292335) (lf 12819292335)) (lf 1892455) (lf 3473791)) (node (node (lf 8486285992611741450374) (lf 918844280381472840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 1062963868517138464) (lf 114912455598217) (lf 114912455598217)) (lf 132507192090799) (lf 878307492667850806)) (node (node (lf 1433647) (lf 1130494775867523092) (lf 1433647) (lf 1433647)) (node (lf 123159329734856) (lf 8781713142954398154832) (lf 123159329734856) (lf 123159329734856)) (lf 7986913337) (lf 8855220874082240544808)))) (node (node (node (node (lf 1204363) (lf 7822320299542938452008) (lf 1204363) (lf 1204363)) (node (lf 532521) (lf 1130538756467507222) (lf 532521) (lf 532521)) (lf 52232641372183) (lf 3195139)) (node (node (lf 11745222791) (lf 8265105209906579554348) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 140751447654427) (lf 12953526455) (lf 12953526455)) (lf 17248821469) (lf 3391835)) (node (node (lf 14765162636) (lf 1008905279020580916) (lf 14765162636) (lf 14765162636)) (node (lf 97926681115943860034904130) (lf 1107963581577822222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9076870068535266164902) (lf 810742501865848876)) (node (node (lf 3825541129) (lf 137999849668635) (lf 3825541129) (lf 3825541129)) (node (lf 59928551661581) (lf 9002758795676143108132) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363565) (lf 918844286085726280))) (node (node (node (lf 11074084997) (lf 8855392010868080934952) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 1130504672546062372) (lf 64324987297813) (lf 64324987297813)) (lf 1843413) (lf 3260709)) (node (node (lf 10134659219) (lf 7896026214343152943150) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 140753863868443) (lf 1564851) (lf 1564851)) (lf 1892515) (lf 3211625)) (node (node (lf 1351717) (lf 7896125297933001785398) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 9076861016248450646038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941613) (lf 94568939749420)) (node (node (lf 1044928033423917192) (lf 1130538755527983112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 1153055656032239652) (lf 61028197556295) (lf 61028197556295)) (lf 2007157) (lf 117660831105102))) (node (node (node (lf 4765048839) (lf 7527082324569524437036) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 1130537658029604902) (lf 65424767508519) (lf 65424767508519)) (lf 1126021967398977738) (lf 3522875)) (node (node (lf 14295670933) (lf 7822338317239982850094) (lf 14295670933) (lf 14295670933)) (node (lf 12685058221) (lf 9002749773083725561864) (lf 12685058221) (lf 12685058221)) (lf 6778560549) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 918839885421969472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 1062950674377408544) (lf 114912455614661) (lf 114912455614661)) (lf 1080994218402152620) (lf 95668451377198)) (node (node (lf 59926403915789) (lf 1130494775464869902) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 9076861041537218084932) (lf 5436448841) (lf 5436448841)) (lf 974935) (lf 7379472340983537303592))) (node (node (node (lf 900812293645844612) (lf 8265006130714777223212) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076626847213796245654) (lf 1130534361507938372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 794719) (lf 3293511)) (node (node (lf 12282159239) (lf 7379517383576880857140) (lf 12282159239) (lf 12282159239)) (node (lf 4362575905) (lf 1153049057083326472) (lf 4362575905) (lf 4362575905)) (lf 7047274535) (lf 783718705078321192)) (node (node (lf 2751782949) (lf 954873080487510088) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 140751447654432) (lf 15638077641) (lf 15638077641)) (lf 1080995317913796782) (lf 1008913531129298998)) (node (node (lf 61026049777679) (lf 1130531059751780372) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1153055658985029712) (lf 5839167571) (lf 5839167571)) (lf 2056435) (lf 7822230227550390878248)))) (node (node (node (node (lf 1597587) (lf 900812292772921384) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 138001057775648) (lf 3691421747) (lf 3691421747)) (lf 16577650887) (lf 3482023)) (node (node (lf 270351) (lf 1008900882853265452) (lf 270351) (lf 270351)) (node (lf 12416622761) (lf 1130537662458789992) (lf 12416622761) (lf 12416622761)) (lf 876645) (lf 3318163)) (node (node (lf 12751913102) (lf 954862085371232308) (lf 12751913102) (lf 12751913102)) (node (lf 97926681115943859833552900) (lf 9076861011850404134926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132506789404841) (lf 864785697394393132)) (node (node (lf 101716168335525) (lf 1130484879457419272) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323589) (lf 1153022670682914852) (lf 130306155323589) (lf 130306155323589)) (lf 141303419363537) (lf 963880284506996808))) (node (node (node (lf 13221601413) (lf 963862687556223016) (lf 13221601413) (lf 13221601413)) (node (lf 101716973625493) (lf 1130533259848810532) (lf 101716973625493) (lf 101716973625493)) (lf 778333) (lf 3211559)) (node (node (lf 1220629) (lf 7379562416274619760686) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 7674476113383164837896) (lf 2056371) (lf 2056371)) (lf 1990851) (lf 3244397)) (node (node (lf 88255274378863047984037892) (lf 1008906378532208694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 1062939679260966944) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727060930637) (lf 819750794189783086)) (node (node (lf 3154485291) (lf 1130494775330652172) (lf 3154485291) (lf 3154485291)) (node (lf 100948774286038799349235726) (lf 9076861025044543668262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852433461) (lf 116559172304980))) (node (node (node (lf 13355786375) (lf 810742499248603180) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 1130512370469748792) (lf 65424633159703) (lf 65424633159703)) (lf 8389402717) (lf 3506497)) (node (node (lf 1252047976952643590) (lf 954858784151945262) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362592311) (lf 8560036922513145774088) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3441021)) (node (node (lf 88859811120685952352403462) (lf 105561438404672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 936856480001851424) (lf 14027399367) (lf 14027399367)) (lf 1080994217999302828) (lf 918841538447507508)) (node (node (lf 130303739076749) (lf 1130517865209397262) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 8707800060372300988486) (lf 6510223433) (lf 6510223433)) (lf 7986667575) (lf 6641611585233067819048))) (node (node (node (lf 1155085) (lf 900814488709169196) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 1130517868967493702) (lf 35737953558581) (lf 35737953558581)) (lf 1843423) (lf 3359055)) (node (node (lf 10134659209) (lf 864790089736650804) (lf 10134659209) (lf 10134659209)) (node (lf 1153027620231151800) (lf 1153056753664835592) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631) (lf 900812289282998307)) (node (node (lf 3825541159) (lf 1080976068271784012) (lf 3825541159) (lf 3825541159)) (node (lf 8560226109437932765320) (lf 140753058463776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1974385) (lf 918841539252813888)) (node (node (lf 131404458746023) (lf 1130538756333289492) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 9076870070726705397868) (lf 1744981) (lf 1744981)) (lf 1711436585662906428) (lf 7527091329569755938856))))))
set_option maxRecDepth 524288 in
private def p23004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c3178077006a1b1e58680a9167918be02a817503522e4c096850104aa057432086c70c5e042c59380dd816a0372694c30f0a0e0da419d45c78262171a193c30d064d349e23681168c8f0b5408a463d8c8e18f2692c2e904e20ac417e4d178a1206a41ba8d168943128424e8d2384aa057268dc30d007e346a661c12d19853486299854899cb141c187836519c9347e0f780989a3b0c2c12f8cef1a0612e625c86769a370e941924c81861e14141b28c808d631b5c35884a49a3304c40b8435b8a0e0d6c68bc4dd0a59345633b856d0d3e1b22689c12d0096330e27f8cc29a2314d42ac4d0f83e615b2686c26902e1342e1848029063934262ca85030aed34061868d009a0f33d42aa4d058b621782680c0431a01340e096850102b932162848c849a030dc41934cff83e2056a5d5c6770972056a2d6c007002a139c20383268a77317433844b98d3e190a18dc12d068a0c2428d857f0b022eac25c863f0c8a1b5c32c86b10cce19e418d833519de14ec2088baf094a142c2d685e0897304b40ae867502b6094c5d781ef0a16312425c857499fb19bc35a4cfb815a2cf267cc1f302b533de2ab8cf58972170a679c06b183533c62738407194130761868c1c8ceb097c62d40df86160cd406f85cd0ce933be27e8419066933b635c8ceb80de189e34f862684f3144402f833c84ef09dc15b827899d300d42f44ce789b614b2648c12b192108962e182250955316e0968c5a99cb108419e4ce3825a06140ad8cb1996201ba62dc4f700a60572070c12d016a09540ae80e10c821736363862e84a3019419d424d84a20ac412645c780d6316a2afc2c7120e0b3c42942c785920b14163885e8ab704bc01e814a8957173425585c68953157c254855a99c316f42df896499bf13ac0a94cdd817a008266dc5350ae933662d885c499af11fc09241d785de09c209fc12b0056075c09f4cd581ae092a669c07b013117a603d808e8bcb179425985e882e704c4289817283d702640e1807b03d533464648ccf841e25aa379c2d30cc70bb418146578de60ab4331865684c30984376864f8da6193a666c5d917e9332e2538574999325e42aa4cc78266070c0104cc58a0615ca661c25702b9330617582fc997f07bc2bb4cbd8026130a65dc50106670c2c1994cb98a1a15ca65bc30b00ae0cd265ac221058532ce098850f098532c62bd8622995f0694287805d02dd327e2878c9e8c6718cc36b86248c931b3c32446e78a36056c36ac57b0d69191e36a86468d171b9c374868a995b2a4c655c5ed152932a61aa83491355329e534823113f932962dd89fc994716ec3fb468f8da61a3a650c30d06e600e41934c9f8b2e15ca2dac4c30bee16d422b4c9d8a0614a2368c6df0bea187630e86d099370c2418d432f86160cba337c6d50cdd326612b87fc992f04ac09f4c95840615da649c30909960d3c18d4c918462133401781408ca318f436a865098430bc46104c8f88d60c841d54c8d8bae180a645c2cf0a8a18021cec6a90d56197a1ccc39908820e7230cc44502490c1e097803709d209040d58150860b0c1c15783048c2f010c1914005800a186430b4c898912181c643cc190d4132160988267034e05c2641c4cd027d31c61878c709903107c19e4c7984de31e263bc30f18ed31fe1ad8c728d871b543614c7d89d60114192466b8d3e19aa63dc6d70c6531e62d885e698ef10841af833898eb0d84639c50718d531c6210835f067918ee20f85e68c37186c31d4c6f861e0ce2635c30f0675306e1878c6a8d07306c3414c6d8a6a15ca635c515067531a6098817298cf11a46054c6585b6122a631c1c1040d122e236848a867f0c3c19f4c6185aa0c0a33fc6e90cfd18b6363862c8d7f1b3c35f4c5f8b62170a62ec6d70ccd316e28a81708d231ba4348461f8c3e1a0a62cc6db0d45315e34886e90db131562378c5385aa046a606c66b0d3e18e24bcc46f18191abe33386d70d6d19862de82cd0bfd192e33083e907ca119c32586ae92130b5417e48838a6a155a325c2d505fa09f44848979182a0a5410a8c0d0232220c42a887f10c602fc2de82cd08fa0b942ec821f0c95242616a82fd04fa30344408211103a305414a890892f3086410a8c0d0fad24264ba8979121224cc23e81190b7a0b3417285d9043e02fc325c60504721b9c374864a98a307041024c4f8bb22e2a298c4a70bc514be29784a70a61313625984b90ae5312e25384a90ae5220e10a88829893142c2f14c4798321b62622c2d305f9310e15082fc98730a7460946af87d20f9423386af181a30e2620c08b023530fe0998135058530f60e081e89877303c3034c398436084c4404c2385be308a614cc2905f530de0a182d703c530d604b812498670c44189845698630fdc2024c2f87ee1072616c2211857070416b82c298531b6c32e4c2785b2309606681189847087c1304c2181d6048a60fc4db0a4d30762738326929b18c42bdc6d50c7915e62bc84b10af51abe4a68c0d042a21b2330c3e507d20bb4357894d05e6083446946218c421982357c3e505da086c179820f117d185630a86af0949306e36686ee816f02dc01046db8dba1b6a60cc6e90dcd305e22083c0982b0a6c609c2d105f9304625286b50daa1aba607c6e70dd2196a606c08d18170b6c08d448d88ea1222245c0cf023110fe246843f0915) (ReplayFast.packedGroup 6 0xf561be84ef093a09f4554805d1a2e06a46b38bd70216339c5d98033165209346008d73046210043f986390fee0d0c3358be3063e2eac1ea84290ff1354e1be85011aa535d601581d1192d35ce0188231028135c6029825502b935be26584c917ae33c46004d6d8b2613d402e83b3076a2ffc58f8d4b184606845d944438d1e110a6b5c4e902a135a611082ef04e931ae2538c6a81cf039c05e4d67835e00dc02e8d5c9acb137c0a74d6398f61adc28d4d618a2a1a4a30dc66d0c3605026afc0570a0233e20edc1db0295028658f80a11705338e2818ce29abb142426f8d5b9a3205bc0a881fb029d356627581509aaf13ac0a74d55806e052a6a9c33b17c518de20880e1166d18b631686369aa300e41ba80769a9f126c6024d4d819a0b6423781189a9700cc266851b0d6e317463d8c9b192e0e1c0e58ce88dab13dc36a4d4989ee06240ad4d478a02015c0f983b31859351628080570af6347c0ad4d43840234fe2878c68984708046114c8d991a31c263cc51318f134ee14b82fc9a6f088412341c98392130a69ac50309b216542944d3188de33da697c3ff006234f2695c38d19251aee02986ba988b013c62246d59906164c36a4d23870e0c5a638c02d18e134762d886669a37134c69e4d038d5e0c5a67fc1f102b533ee282852c99ef0b5408c4c7784aa31da677c4450231338e2cd852699bf06a402e8076997714146824caf844e02f24b8c40112e114ee29d8334983b11fc090440d881a3072648c05f18dd2e9e02f8ba6870b0e1403e4c8d8d5e31f236ac6d518f9322663e84cb00621adc62e8d3c990b13d41994c83809e07c427b815a98fb132c28d4c77973612e625c8ba298e30e3c6494c2d985a2e6a5d8c5930b222ec262fc2eb121131165d6850103e230b2620c60b060930d62348116985b19e4322815a9847143c0b74bab8a2a0cf25d3c50706791ba60258ce2883b13dc20e46c7898e1b1a36ec4f917550ace18682b28da7161467f46cf809633ea250c05309411b3602b8d1c8d670c2c67746ab80ae2e9a354c12b19051a7e23d8c8c8d3b11bc620413d825604f209dc12b027505060958140862f0c2418b431986120c6218fc309063d1a6e13f8c2282bf04b40af4157825a055a19ac30b0669056e096815a82b304b40ac469985e630d2198c30b06610cde18583368cab1aac32a46858d561aa233ec6ab0d091966355867c8c53196431446778d3e19da03cc6cd00f119ee366867a8c9b1b4c32646538dba194a315c6dd0c551a5637486948d131b3c34444a58d661292221c69908851a5e34d84428d2b1a5422146558d3a110a329c69708850ab632a82ac8c57194c15640798c5601e25d7c4e119ed2eb62808057076a0cca5d4c0511a5d2e8e02b8d0284a30c3c1284ba1825e337a09fc4d1027d2e6e02b8cba9727064c6484617861a185a59ec2eb18892cce0348c7695a701a4638416f826205ba0a9c12f02a505460978150829b04bc0a6414f825e053a0b6c13102d90c8e186832286530c34194433d861e0cf2115c1350455052e097814a864b0c3419244258a221092317c0671909179e1868c7c85670e84192409f85662e8c04f8057172618bc56981030bce2e6a19cc0e300410ace569862f03db016c187836708420ce20f3c1e7056607b2317cba115a618bc02e8b3300aa2cf45d14ba195a618bc02e809f167b14541b38c6a8d270d74635462f8d262ccc5c98b9b0c5e014c04f8ad304f234da20ec18308392c9e1b38b0d80be1b5e2868c6a84f30d9c187841f04f1179e2f3862e83ff138c68d41fb85de30b20b8c1a500ba04c4657850f03f607fc0b8409f8dae027a373c05d034a3432322c6590c891b5e0858ad28d8f066469845e78be22ebc28984230bcd1aee0c38d2282e305c4131c26305851a4e0878ad28ccf142c2f0441d825a07cc2c486e6863b1b5428d409f95a6043c04f426d88ee322204fcb9b0c5e2e8c569809f068a2e846788d3a813f2b4c04f8b0c81bf110c349841c813f2e6c5938ba315a6037c5c9805d013e09b206fc62f030e037a136cb27173618bc0cc80df17262b4c2f88baf0a2609b41b9843308722e846828d2a84db18bc5cd8199167a0be440381310a2605c469a826d085a17cc61c84ab17590c6e67e851a81bf18bc27a830b15a6347469185f3175e18fc3228bad0dae196467886670d762e84265803106360c745d483ff18bd027e59380b5173618bc5d184f50a3206d4363809f1a7e104406f4d3f95a601d469f85e5175e350612c8419126134fe0b08cd29a1b04c4686468d8dba1a3269ec30906390576096815c9a4704b427b8d22975704b469781f71755179e137862f0be6179c2d88bac98bf138462f4cf9825a33e269dc5f317591a4e34986d30d3134e626584f10b12146a686c5131a1934de2f88bae9a6b18bc2f985f1175a2ebc2d88d338a261782698c58f0a35340620584aa99cb01a46724425861e01a4212833c81c3014c070433b8a0e0c3c02f833a8d7b1b5c35e46c58d9e1b1267fc1d5099e0e5c69046cb8ada191432c86ca963713742048d008c5f18bc5698059013f2c6c04f8b3c99f704b40c08cfe95a733ec5694d2f89f20eec1994d2d85da047a695cb2717362eb4126823508021fda5d3c2551a0518be5d38cfb15a634a467d8ad3174e043c5d1837d0c5e2c360828b328c5f)) (q (ReplayFast.packedGroup 6 0x389601984d71a79388e20f85e49a0f13846834e218936183270fc22d09550c7618e815a873f0e7c2aa4c0d89ae303230dc4d70066186a70ec077021e06d2616c057185930360198c0c8dbb015c36e461b9a3608dc30d4e1b8066135c64b4cbd802a32f2606cc9b181a325a6f6c36d1bd933ae6b98ceb0c7130b62808c2c9ae7135c6b94e19870e385e2658c9a8d9f14043674e1386ae384a70ac5350a1a16642bb4e13873e179a708c03d1c2137fe26c8dfe9c2313940ef814e8183135411b80c086cb06b41b24e0f868e0cca706c03500ed382e26381890a3508f6035823c9c1307c43e74e078b3a15e2701c5890f41073e01984d71c06073a192c4e300720dbc1924e0586f614ba701cc0d1935358e60d84cd1ac538060e8809e9bff16842944dfd8a6a34226fdc2330fa137e60f184a89bef14240d38528929b25345df4bd589c62f526fac267037937ce02b841c9837063c60d4c6d8a1a31b25eac39f17a937c602683349bdf14d46594ded89c60c926f5c2690bc537a6271836b064b0e7c1924de789b2168c1bb852687db126c1f64de58d8219ac64d4de38a1205ba6f0c41f04e935160c78d630d51153e28a806b1a890536120814c8a97152c2a784c281f304cc098820281eb03d407c80209bbf0c3418883a881f70bc424080fb0245377625984a70b91376e17880eb023d344624080ed02412f3e24080ed02452bbe5e78aef068e2f725eac5991a212bde1a8834f15ed2bae5e98aeb06aa2f526ecc16504ed3736066824c9a4f033c6934d9f85b2373247bc287050623da6c1c6051b060a1c6cf4dd788d2309a4bbc5bd0b7e25da6eac45f0cc1374e1758c429ba30a844844c5f8542317a6e7c2d51a7536f66de86de9b9b033408a4dcb89ca053a6e4c2eb1871371e23286009b8b17d46c186049b870ba44844dc188b61212202c0bf0809322e2328c8a87370e041cd4dbf8b7617d26dec68f080936ee0b481d69b7315442a684c29b6f0b8c6d3c47b1b4d36d62eb8db385c6181269dc2e91a7536c623b8ba68d170fdc2eb84050d1618126d7c2211b5b050c1234dab89c60c9a32ac6550dc52b7623185f515ba17fa6d4c46918ce046401d8083018600826d2c2cd1b490fee1fd80bc9b4f175c3024da58472193436f85fe9b4703341254da1828609226cfc5bf0be936761c083c09b37018c0104d998dc61a142424d979b0a2e9a6cac4630cc1364e23f8c208caf177c10f86569b2311f41c086829b1f15ac3034d8d8dd61b6c3304d8b906215ac3f746838c0e1a0c1e04d8988c616ec2ff4d8781ae04626c2c5f51b07187437646578cae18226c0c2eb060535fe2348cf69afb177c3024d7b88fa2e9e17285d90c092cd6150830495bb187436f46598cb21b8a561c2e9051e304a0a5c04102952b062348c52870711a408d42ad80d231ba12ec2e9052e0c0212dc25b04ba015c02a8ac084bb096c56e80531585096e024804b009a2cd20e7c4d71ae9073601b814e81b7062c6ba407986d22e9a002c12b061618943118c7b0af619bc64b8ba306660cd40e781cd04ba096c06d82ad000a0e0c03c40b780c202da6bcc50102b5350e0318d429adf080404c46d780ca1b5a6b6c59d0a55346e2008d1a8d2f187c34b4d5d89d60dac1594c2380c6308a6a7c03d029d2e0e2758b82976701045d94d4589d601146ad4cf9808213a4122815099bf00fc1914c1b899a35d2602c02900dd300626684f10b12358c6ba4b83808a0c9a060c0c102812be61ab82b2863713c42c383b3063502860508af9015a2e0a5ffc4d71936325c1c381cb0bd12fee26e836d05652fc60228bc6881b010c20642b3807e0aca5f1c39b0cf61a5a5ebc4d51ae92f1e0d18d5c977f13ec67c4bb3835a137c59bc23f02a12c9e1198b269653135c64d43618a0e0d82593c4d5028118b61108274818318b40604b0f80de35143114aa989ba0dc4296465184aa1ff231bc4df0a5912761bb852e86c30d8412843658a0e0d94296423d8a2a05ba0edc23d03b50f562c983490a350286050810f178d0a361748c14814312745f880a10c6e0df41ea8059155200d403b8cdf02162e0c0ba81af177e041459482f917662cdc11882551ae219441464aa9893a2fc40558b0e893b18dc24e8d4f0c6e0df41fa463797f617cc6008cf117ae18dc5f18345164d18de31b8bbf00ba2fec5548bf106f2306a18dc31b06652c9e5fd8c0515522fc424d85f3180233c45eb819907aa0de46b7810b07de0fd459483870afe00c458fcc9b0d5e146a31bcbfb180a2aa45f8849b06f217cc6008cf117ae35bc0858b290c6e2f8c1a28057083a2ffc2cf83f48c6f2aa45f8837903320f54599863719212aa62f98c0119e22f5c0cc83d50b260d3c63e8c8d0d6a2c3c554836717c62c9c5df86d5163e354e02c807b1a892c9e1a78593191a2c3c63e86b50cde35b41998055164d2aa60cc85f3180233c45eb83d5069e164c6468b0f006a2aa45d98d53177e01746bbc1a100ed354e0cc85f3180233c45eb83d5069e164c63e86b50af635c4593c105166d2aa61ea81990be630046788bd7069e164c63e86b718f635bc5c9803302822ca41168d0087ab0f545fd84f109ea2ffc5938be287ab13bc1be8aa917e20f540ba818b0a5a137c5d94aa986fa354c5df81a90a5e12762d38c0487ab0df41ea8bbf0a0213ec5f18b0d17fd) (q (ReplayFast.packedGroup 6 0x3542b847a98f521eac0104adf95b6353c1234add8bb22b7256dc24709d2092a567c5cf084d252e72d894b1191263e0da81bd00ba31a24a5c20d128b082443b456f81a215ba496c2ed1825203e28885e28fdb144c2f147db85da30e23e3cadb159e064c56f470d8e1a082410587da8e1b1fb4108884c8d0711f4341454d81de36ea227ce4d1ca90c060ef811c84770b5c11d8b12857b12d425d857281930bb4180407980f20bcc06442b9889e020c03e40c980f21c3415e87c7019209944968e55034a18442ec8acd171e02747188b1881931c3415e88c9199e0b5c03c82b7101e050c12382b9186e00ec0f287c70e1a0af4464878d0f1e153406480830042018c02e81bd12ba3424049856b1629203e38682bd1ca91f1e38682bd11921f1c4a2820b101e0a44308892d0bb22e3c5a78d8703e6258c5c485bb189216c45c649458e1a0af403c82f1125a18444c742bd85da01e615e870d0f1a1e3c1eb807891b315945c448d18bae25123e2c34515d90af614e8b3d00f31c344a588c904161c344a5880f11a20af43868079052224b446c84810bb217945c742bd8e1a252c40788d112961c3403c8291125a1e343c782d70bb228cc5c785e50f8a0af424082c30246070c07a48d19296184215ec2bd04462342589c1d90585252e14e807891b3048c03081248f8b0b5c06a808902290f3636c8c191af90716669811e82e7269c0cc89ae82cb170c12441498a3e130a03cc70d038a05cc03c816502860b5c11082470e1a0bf43c78221018a3084228814882e707140a1807902e606f42848c6900c623620b9c07905ae0bf43e28173125a23245e7896712ba177c0f5c56b170d071616b82fd1ca901e616b82fd11921e343c78c29028606d403c892d044209cc6d085050b62136c0e284c280f30b5c17e88c91852050c0da81b300ea252c4648bcf12ce01e44ae85db01260f341968b1316ce2dac0f585051bcd30a616b82fd1ca5035e23680d6984b144c031816e973314142f14b3185ce369a571cbbb15c606445cc498f8bb224b45ae8b4f171e09542f280ed16611f1e386896d053a1f1a0a4c2d7058605240688cc68f8f1f1c386896d167a210410588f293130bb417e493f80ba346246cc067023d234661b80831ce51f1e386896d05da30520b9c05d02e51f1602e8d3e8e1b0bd40fd46999c6a263a32ec0d902450a2e16485fe83f707ec14586198426227a145c1fb05160a7c10b8840851707ec30882d9019a2d741458283108236bc4a44571828a091a2b7c145049907ee0fd827d0c220a4c2b88c29053e085c387856e8ae307ec13e829318520b2417182fb0cb6197436d8c1905c615c445c893f0b6711f46c74571983238d45d3847d18ca26222b7c2d705e60f5c5198c3e862b041c09141fb83f6227418a856f05e6361c5e7843c8adf07ec18a8e610a4a01d40de814505b20bcc6a68d9f184a17a430c41fb862a07ec10d87c50f8e0f5a0fdc2d7062a085c066857104420bbc0fd8da3048e17dc2fc84e9025e050c38784c30ade05ac6284571819a070416b82c90ae2050c61b8e491b9a079412380890db213842a68135056e30642d987771afa2f3c3e145718e1a1c3c1ebc2d705e6367c61280830112111422586991856008218ac31511e10e6622c8c26838b17e40e282c2862b0c5472d433981d20ce218ac2d7059203346a68c651b3e01fc10688d911ce39340a185711c92091c46886e11c6e0f5c18a867b0a6e0e6273ac05900ed392616b81431c91398e0468e629ccf0404091414985ae0b0c1238149198d0fee07183fa9c93091c1268e370b6e14dc2fe4c2b844630aa04bc0971ccd2b762dd8adc8cb3322c32c8e48985330a46134e7381120082614c46d185139c6092807b1ca139be2e1824a9cdb032406a80208ae314942b84e6b85160a0c4024e6985b23352724c4650a8a3922478c20d043623c2733c0950041399623285450102322c370867b07362572731c46f0239398610b82130fb5397e1028e57040d3976066824e839330fc0e482c29cb7083472cc213109930a610982c910d2224c16f8c291c69395e0318d189cab2324729c20b101d392e16b8e4a9ca3048c0928e4f80c202620f5c05903d5393610b820d0fd905b602e816c86430c841d4489d8436084c44e4e4b83ca08ec1614e4981020e6e1e4839a9c8f188417d4d8785b2361a06bc2d701ae023408e4dc78a7e371a358c5b90d6138b616c81188ae301d4716456f8ade15c42614e0b89ee382a18dc34906350f5627a83d4991b0d3c64646d5869e1b52707c04d1c1d368e16c8da29b430b5c6d04c01831e300267fc04f19fd35f61728d7c9c53017c7144b2980662ca26bcc0571af10536274814c9a3700c468d4d8788da361a63cc42318f1076e01e81da9907060c64146b380aa1aca722c2ed19ad16161dd858509f207d4299856c9c870b542454e2b89ca38aa6abc0451aad2eae0358baa974301145d04e4185da2f3a71fc16103ad35f623d8d7c9c7b11dc2434da985b636a22d9c0cd053e093412385b30446130c2b88d9a9c77121c64386049c7303ac17882709c6f0af4158814303c9366e102820700f6366a71ac2c91b1138ce2a981e89c63018c0b94e2f88de046a209c4130ca538b60a181bc9c5700f40ef81529a93012c6a44e2986c638320eec4e503ba053a713c3750675) (ReplayFast.packedGroup 6 0x29fc1a28a709d8313a42e14ebb9d763afe22882bb02453af62ef8cb69d770ad422580ff02313ae652f805714913ade285857c9d6b17e42fb812f061a13ac2614eb183de15f2755c5f91d56292452e84f71a7231f4533857f19713aae18785f908aa17dc228844b025e3aac2da84c30a1a3ac4759c5f114f53ac669c8eaf8be22aba756caa51a7229d2755c4e509d23aac27b85f314ad3aae3638ea98be62a9a753c4f509ee2932752c5ed14d13a8e2f2810504e130b60f98c2c93c73a8c4ee89d71be6278a751c66f0af6320c52a8ba914993a865408a73068e26ba74fc4cb099229e274ec05d1d37069403b4e998306015c18e4e9783a6325a74ac04f030607c418e4d7780ba00dc6bb4e9380aa106419b4e9186860e3426783330002326a747c5070a590c7627b831c85170b8c22f828a9c7b116c71e42df85060b7a746c47f05da048a745c029099e34f2744c3791c1918ce0e9818d0c65223e120888e99db00a40ce84f519da31f2691c43d07de0ffc6914ae384a62e8a56ccae3030a05e456c463d80ae07cc5df863d043932de2808cb69bcb0e5c0168de50da51f8e3f18db285170b2471e8abd0d461ab436d8621051617bc17d4cd584420a4c66a44038da20a2a153c5bb08ca0fdc2398dc10d421a8c34686db080617fc2fd82a707121a52743c2d31a75353e1628d4e9b7b36542e08dbc85af0b9c55e423b8476112c16b4d25852e349269fc5a51c411b560c186d48adf0a6469f43fb853e15ba063c0c707f516ce17385b29bef136c6fb400580ae00125ffc03317fd366e58c8d9a8d1711ec345465785ca195a6c1c2e31b053a1617288ae867b108419e4e55861e04c472a4e83859e17fa073c0c501cd3a06203824a867b01a419e43018a2a130a16bc2d7047e0c023f1c7e30de139fe23b8db29cef04bc73b4e7d85c609b273dc355180105ce0b981970336298a736ce6d023139e618984bf096a178c2134e7782660792739c45d08b62542737c45d08b6235a3d5c4e50ab90ff63d585e881cf0ff40734e558a2a152a67ac4e119ea157271dc4db09be0922191c0d50645371e14d86108f4f117422d87a699d71bd466ec2130df92af623b8e3a81ab0b6406a803f0229258e55e80b312c52ee623783a8972304bc5c84b9d8e86082438f4b958426083438a48bf895e12f42ae41cd89ca0732073c22301cd20464088217041622fa408c7e5041a201a405c81110152e4609881b2960f09f417d4ae58212040c66e4ad580be00dc03b4ad1806e39d23e3c473090d061e56a818715a205f40ca87c6830f2b540ce81870f8d2b46568818917212b5656a8ae502f206443e34ae5977205ec5724ad5973a2e540c28ad4957b2af458380a515912af605580b11579334626f8cfa952f082446347d5952e1f5261bc45f08ba255a58ac42108791f8e34284888fab1f8c10582090fa91f8e42282110fc512ce25984a70b8505960978135098212bc0b24aff88be117422d89848b63092c2d88abf95b639ba54bc213041a085c3e7481190220b3c3ea480b9016362440845c9897e12b42e44995843e18aa2adc55b029604524c8c4e90b89247648e8991124124762de891c932700a4675463380de18cc64b422b852a0a6c115496b8112032c08a4963815a02a455f400980122c52482c103024523c611582c2913b0a045e5469988fa024c72a4655815a2bfa1e9c66307a624144ca43d38cc61a6410d889d0cc61a644ae847d07a6195461b489d8cc61a6410d866319a11a664b582e311e20bcc5e789930dd61b6c44e8c650d31241610d896c8d3b376c34e8e4c8cab0bcc5e7896712ba1e343c7897918ca0f5c4aa83f312c624142328381152e0fdc32a8dc6822f11bc06581169a7f039469f469d826a0ac4113869d012d398e4bc890e923b16ec48e4239858a08e2730c04103c5045e04581168b6b14442da4e5b89562e32315c1bf059618aa72ac56b0781371e16d82cd1b8e36544aa8963019e398a729c8830a6a332a331c2d50cc539360b082991c71052629181489c9313942aa40178bb617d2008c017002202624c8c5bf132138de17984b7097a15cc58c4e31858a36ea039c073037906d6097813103690f061c083c90781310e1768c429b9b089c13a4dbf85a60c0a6ddc2e31a9d36be32d8da19832369a6c7c507098535ae15882749327369c4c94d598c9e1a6a6a7c28705f534fe1138e3e9a4b03ac692426185ca177c1308d7c99a700f4615c4df02a130a66238da685bf0b7c17d4aed808a3562468c4db0b89227e02c8098911f00f46b547318bb22342386c4cd028107ee3c782130e61001e0078007011d01e603c81fb113e1c34109896c8e1b30ac0fdc1fb111e0b3c386829b051e09f410888051b0e2bb2447c70d051e09f403c8869111e35ec2ec86ed0c3a36fc6c388928e1b30a43868cd298531c340fdc07903f621dc4ae8d4d1851342616c8cce99a725b403c8618985701e4386829b1855333e0668adf1b3d1c3616c8cc10e190e160e380850709331e26f84db049930de44e8877042a25aa615c89f04222102614c65912a9304e2708556963304cc098820481ef13942ab40f381ee03cc01047ab807600f4126470d80f21c343d54b15800e0262589c2ed1ce12bb656e88348e1b1c3414d894a8a6316c429885c2925b17645ad47ab80f224b44a5457185b2)))) (q (q (ReplayFast.packedGroup 6 0x4bc57c83db061a13ac1ac88f7141a357411f811c86b3131c2648a87154e02941ac81ff139d23de47b83550b26146a47bc5f908aa11442258a7f152616d465543db81c22be40a3857b0d6a18fc62e86e902ea3a7c47b83db06aa0d4c53843db89ee146c1ed859314e10f6e27b851b0afe012c0148e1707b629fc20e88fb152231b454748f781c22be40a386430c4e012c37481750f3e29bc53c85ed14fa29ec24d8e23052a18420a3c04b0dd203840ba88f706820d541a9834d15f237a40a38e1314de2efc5d049df99062efc4ef4e13861a13dc025815d04a617dc0978bbf1c261d046248ed5950e393e2f68a889c2717e422a845108962ab454285b51bdb17b45574de999062efc4ef8a0d14de2e863a08a76941b14845d049df952229fc36b89de8a43011416082b50a4123de07085f7141a23dc0568a2c91ef1ba447b804b1bda1ae43138175177e13dc0ae82530bda1e7c6f44ded9d3e05d427b851b041e35226f4c5f714f6312453b4af98bee283247bc04b02ea2efc47b8af9185b02c45484af991ee1ba475a80e10bee142c0528c2d15f223ec2f68d131bd238ac4c889ce9bd317dc4c88aa69a2713ac2fc824102862a9c4e783a50ab92be6374817501c213dc025815d11ee3ad42858af9185a1ad43378ebc985b02c454a4af99d6a142c28685f7151217b45438a0d8482264247bc17500962efc3748c831d6a35240f780a515f2143428588f713ba2a244e2867500f6393c50648f79d6a05d437484f700962efc47b86b5014a2be4285866f02ba32dc6ae85db13a12be66ae89cc91ef05d40258bbf1d6a011437480e1035a23ec47b850b1bd22a9247bc8fb00962efc75a8af90a1a23da57cceb50a2e384c55248fb8b1e382a47bceb51a9207bc28b85790afe167c2cc8e0b15551d5652885f905820aec10189e10afa31143a3c50d15011d062fc82c10576143436b82030af91ba607081ad1d760cdc4d745219aba37a40f44337815a289a17fc4eb014a272457c80b1151906ee2fb85e10bc6104412984b881c3038475d81ba81c30cdc3a380e11d760ad415d82bf0dd2147c282852104e61d0447b8ed305fe1d542fb82b5057e10b40808abe91ef3b4c47b89310bae2aea47bc5d915751d5647b8923050223ea3a0c12f09be363c76a8b830e823b7c544474186963b4c02282c1056a0afc54c8b1b080e37b45fd824b03d22e82374c12f09be363c19b874701c217e42fb8eb509861ba4537874106820d4453f85270b4e2a2a3a0c5f71266293415d82bf04e62a2412b877101620ddc53f46e98e8200a41a38d130dd20afc15d827302ea1d5461685251db317643b84c2d9da6296a3aac2570bae12e2374c17505820aec52c85010dd2149415e8205155e07cc61685650ea91ba629386e9157607cc2cd8aae9a2717dc49944b9897232da3a0c5f70e8224cc53d4741949614040ba8d130c8619dc02685d714fa0cd4769834b0b4e29c219bced90e8e038475d812f135e137c6c789ab066e3ad43a089a8866f2694280805702ea0b0415d82bf0a3e14142818273136e08144d98cc304ae07cc32188bb1d2619dc2088565066d1d066c785f90bee130c3a089b71267108c2f04741934a17e415d82bf0b9e095c1398ef10ee21d0429289329de326ac1a08343135a149c777c5a71371363e2fc85f7061e363a776c5f908aa11442258a7b14de0c3c2da4eeb8bee170a774c5f315253b9e27585f719713b962f989b49dc7142c4d94ee18be226da76fc4070bde2a1a76ec5ed14d2101c25947478e8e297475a8ed914c6147c76dced314d91d1e75d81bb1d76269c76d8a5f068e29240ba82c1057604bc26f87470a3e1484281820514ce07cc61688d38aca234a3a3ca4902ea17e416085f70576130c76e820514ce07cc61687470aca14943aa4edd857a166c536474185820aec2b081f3040a17643a04edb8bf217dc097830f1db2298c26f8d8e9db33aec28c81ba9daf1ae4313879e9d9f3a045c14ecd872e326a6a0c5ef153e32e620385c2980b17e465c49338ae626ca3cfc353180918ee18785f90bee04bc26184e90f3e18ec767479f8bee18ec55046cd869a0d4c53740e1857e0aec1388ebb02ea114422981bb17321e7c277851f0a42140c283842701c23b4c55d40e184b60b0415d8205057e09c47668ed701c23b543668d41140d1b3612b86cd12663a4c2b38a149daf0b0415d8205149a2a1412b8ed681c30b0415d820501c2281c52a825908323a4c2b3894681c3330c12b86430cee038450a8ed783e63a4e2eb88b681c3095c20c8e93128e03842b28b1b13f53b3616082bb040a0afc1388a491412297c533825f08323b3276aced31516285e53e834713711e7e09782bf057609c475d81bb09be2e642fc85f71d6a130c0dd845108a60c3c21382bf057609c450b879f1daa3b5c4db8a89068e29ea76bc77504ae097c5044ed5934a29341a38a4a942f0c3c15f82bb04e205d41a08525142e3b4c52d845108a60c3c2138abb04ae1dd62eb87749da70ad415d82fd0c1d285e5248a0914be1b34535479f88a2114c1878427057e0aec13887710f3e177c5358a5904aa285a5ccc5f717313b4620585c29d4b3a945358ecf8be62ad2752c5f11d493b360f988b69d972a54764c5f114c13b1e2f88a5c9d8b29b42f88aba855b10841564ec39d860d241a78a6e9d87) (q (ReplayFast.packedGroup 6 0x384777849c85ff0d046f084070c1e179c17f8edf19aa285a76fcedf06960d1c5384edf935a0d0c4d4463781c218da17fcde10682183c2f382ff080e26ac537835114fe3b7666a8a8a8c1f101c1a080e10582114415d860f1d6a1424281852f085a08147384e4f869602b4512460f880e0bfc15a82bb1c66393c307830319ab126c66a460f9516169c3074e4f81c2101c7198e4f07d21272727cde1080e38cc66a8a169adb140c6b64a0d941a26aa719c0e108aa112c1d58e11075133562d3860c885b038422a844b085a355c1d585a3075910b616082b51c65101e2038de105fe3a844d78a8106962a346ae80a51391101e6f082ff0682038415a86cd15da2e0c76e834d080e10b45438cd50bca393a76ec6cd056a101c21689b519aa17942f689b68d9b1b344d58345135132a665489ad069a29fa76dc58b03e60ecc4704eb381c214846ab4de18576378402c84511d03016c0934e23857611440934de1806e0d0407080768a57168c2954dc7950229cc1a18a8c8d630ad4225811885ff0d0417f8de11b8d145e0f987ee85ff1ac4699851714e634cc17f45178d620d5407085171aae3ad471185f10bda3b7457c85211525388e228830f025e112c2fc845509d616d40708d570a422a5228bc5f71c26145c53d4e138be217b452e8af914f137a62f68aac9b8f04bc35889a909d61144187844b0bf211542da89b71a6626bc1a08b83080e26862f689b48d631ac41a9812f1b8e0c041a0834f1bc226942fb85f9061e130c2868451089611542da89b7135a038415d82bf1666268413d825f1366269416082bb040a060c50f4de181c22b526e3c6b106a60d04635c4e909ca129c265830904a231ac023806900d6017c4d089a5136226d44ce84f70e8226cc29981f70b5e357e1cf89b68b5f04b42d7825f094a3506322815e8d63038469986b1135e0d0456a4d33825e137c6c746b186a20d0407082c105762a341cf8aa11666284435885c714a2097c3a08a9d040a060450fc1f30fc11ac61cf82bb057e33cc13d419f8b8e37845d541618b3e2a2a070c0e102c2283435840e18d6203840cf81a3025e0c042748a1e99db01243cf4a1f866e02b451685f3143d28360568a22860317e42fb830f06011ac60b080e1033e068c75d85f90bee04bc4d789a713560c3c28a8d330985091635e86b10a8d05860b08ebb19da26a450680e1034626bc27a819f134e05d42fb8d410be626d44dc89910b86091476983ff133e15fc6444d4181c2068c75d8161135e067c4d38d3389d23b92689c50f0bf20ed42be8201133933b607081a31d7605844d7819f134e3ad42898ee0901f203c5c14a0d81c2068c75d8161135e0cac0cf82b5057e0d041a28ca9135226b45068b82901f10247404161865603840cf81a31d760ad415f880f02c20d041a58ea117062a34506c4070812092c5064c6d856a0aec5eac49b05fa184247bc59f1545058607081a3101e17e42fb88f709de13f427c8aa1153a178c0b0857c91ef03840d1819f101e298c026817511ee13a42758a9f14e617bc0148c6c91ef03840d1819f101e298c026817511ee29cc0148bd5153e17bc636caa1174210446f88c5b8cf23126314806e97ab00a407081a302ea17e42fb89910b86050c1ff806f0c4a3174745831915360e1c2ae48f781c2068c0cf8a630bee3ad42898d411541203e070880f1d6a144c47b85f30be23b9c55a48f781c2203c75a8513033e3b74535480f869a13d4070819f02ea23dc5ea8a5d14d231240a2814318b6203c63e4c5b80521adc62e8e17070e029404e89c10bd227625eac8f701c2067c5ea8c5b069a0134676857f1da62ae262dc04d02ea17dc274879f0c4a31742e183ff07b531262fb899097ab23dc53c834d09ea01340ba8c4917aa37c2624c6790cee18a435c806f014a1b1c01289c314ea27cc1228e2a97ab1044070834d17aa282c75985f70a2609bc2f54bd5882217dc3598d3314f523de070819f11ee17cc52e48f782ea03840cf834d009a3b5c47b4ba18bee34ca47bc4f518fa17cc407c57f1db51ba657c8a57073e17b452c439f8bee145a1acc5ed14ad03860708ebb134a02b450e41478bee203a07bc3451a3503860a386b50af63aec07080f70dd205d457c89b50bda26dc1ac825304d6316c4d043598bee388c62489ab1abe26ca0a3cebb01c203dc37484f702ea17e422a8451089604bc0a389a9061a13ac1ac8af9136a13242f6851b136e26e42da8ca9135a126c6e38a0c86b317e42bf85930b1e26b41cf89b0828f3aec07080f70dd213dc0a389b50bee17b44db89b906b20d144d585178a22107c2f0435982ea17dc63e8d390afe26cc30782951891051e57c80e081ef038457c86e9028e15ec35a8359069a05d428b88fb014a13dc2fc8e9f0a3615fc47b85ed139e03dc55348f78dd2051c2bd86b502ea0d641a684f70a3615fc02580e10a2e107447d8643014a19dc65b841111ee2e842f2850b05223ab471589cc974317e405089d101ef077c07b48f78bf215cc0dd8aae8a2f038437481470c8615ec35a8359069a2be433b8cb70822029447d86e902ea23dc75a832b0dd203840d681750522050c68985e5099217b428b83d501422f5454a48f7941a23dc1ea84c9139e38ac55348f7951e38ac4e343db89960d4c6854359828e15ec35a86e909ee03840ba82b50896) (ReplayFast.packedGroup 6 0xaec0978e11151e16e426f8bb313a627cc38984c30a12140c5278205152207cc3f849f38bf217dc54c8ed30a3a130c2dd870a93a7205c37fc5bb103d16e6195830b151a0dfc27a858f102e1bfc40f88130a3616e429e8c109333042c10e4991872e1ffe41585bb10451fde0168ecc8feb038467c8a930bf213942aa8b3714c20ec42f98a8c8763168454c43af81c2087407b8e330bf20ebc1c6838f0762137c33c86951c221554380c5a113a51a5626f82ff01c217e42fb812f0d2a130c284850314a6351c552469586fa1c0233cc0e10886384405889b0888702c44cd43b1871e0e340708cf90762101c0708cf91c2229947548a9a880f27044e785f313910ec60708cf901ee0cac17f8b37047e139455383b11de10ebe10e80f71c660cac17f80e11026208c1d78bb3076304241bf43af81ee38cc070882b0b76087407080f71c6620ac23182ff19f217e44cc8407153e13d41d78aa71c2213942aa89cf0afe32321d7c4cb09ea163428d86b70d6a31743378d2b1d2200041d883af066a0fdc2218c308c6f2ab41d98820880f29a407087050bf217dc15d82bf025e137c26185090a0a09cc52b8ab504ae1ffa10ec0f71c6603844fa8651080e087441180e110562be4652440781ee27d43288e3305fe0384225845307fe103c274863715f227dc20389f08ca303841c6838f13f238444dd4637902610ac4128cbb0bae27fa203c5f909ea101c4dd8c8d0afe16342aa89f8880f132c17f80e11c2227e41c68d030d8d087607b8e3313ea08742fb85c301ee27d407082b5057e092c0a88037007a267c05389ba843b038415a844b057e114c27284e915b627e44fe840f071a208c41585c10fe9057e0cd89b081ef08740af80f70c6e101a324c3b70d2918de07b8c6c8aeb1adc35a86b918ba19bc3138574880f17cc536421d8c6e101c55085f708a20aec10e84a70bc215a62118122843b18dc2038aa101ee29cc0af82ff01c217e42fb812f043a15a42898ba109863b94311c4330e0115a653182ff01c20aec15f8a510ad226bc1bc8105142209c477286508ad3015c01481850ad2188c03745698af61aac0808a10843b298c53985b701c217e42fb82b508960afc229812f0496103c4fb8151046a100400680370fee130c4d78513030a29420afc0f7080e3b940af840701ee2a7c27485f70c6e2a842e18569153626440708cf914e60bfc1ff89f70062133c69e86690c92199433782b5057e2a8c24d8e210c22167c2bf82f5153a37945d489c913c22b7c0e5821d03de07cc6128a508ad334fc551415f82be132c2638a751a7e29f20afc0f70c6e0bfc22882bb02be1adc35a86b918ba19bc313856914d2266453c81990aea3b844da457589ea00a46858ced1be2383c64d83f708f2037e1c0846101bd15a6337863705fe038409784e919f215a42ba8a7b13e619e41bc89a9004b0134012806e8cf319bc2bd85f90bee1c0426185130a16292c53b8b9b0ad635e22bac0e119f213a427a82ff0bee170c1ff8d3d07b600040188335133e10441bc84371a45057e27a80f705fe03842fb84510576057c2748cf90ad2146c2bf8e210b860ffc53e8a01006234f433686290f3e3b844dc456981c233e427484f501ee18dc17f85f7033229ac52e89f10062170c1ff8d3d0cca19bc2b48c79174228242088055066915a627a832b05fe0aec15f8eb914920cd40c484111d46269a0afc2ff14d206642b440f78c6e101c17f8af901ee2a7c55a84f51d3e14ec52b815f0d6a060c2b4c51b0afe388455c415f8a76295c02b84f50bee19bc19a84110bc2142c6f98aac81ef18dc07b8ebb136e02b451840f7880e0bfc0af80f70ad204344fb45699de629ca07bc53b0afe0bfc27a80f7149604344f784011912066c08789a48a7717dc2898dea81ef2be474f857f05fe038429d859f0ad2060c6f981bb14ee129c07b8b3713f515a627a8c5d0d6e060c28d453b95f20bfc0868de1196e10442f282530ad2060c5d1415f880e0bfc2fc85f7021a3bd427a8edf0bc2178c208842304a609a429d805702be32dc2ba867903de350229dca4b13de281c68d80550a753b7e710851314b6142c2898af905fe101c710810d1dea057c12985e50822378465b415f95f238842b4805705fe057c6428de19bc219c22b4cde10c7d057e02b8af91d3e13d471082ff02be15a476f86b71bc331746f045698ad22ac276fcedf06f2159c5584ef594e627dc779cd1b0cca15ec3378ef509de144c2858a51153a015c65b8b9b08223bcc2f24ef58bee17842f1841104d232dc5284edf9dbe146a779c2530ad6057a778c81f102e17043f947f980f21fe231bc6371ddf041c75f46378c6e101c6368aa29dcb114415d81731dc3041409146379dca3b842038eef0be218dc26582ff0b3e05cc5338df306f235dc5244eef8afe13f417f8c7d0d6a1ae433786270d6617c45048105134e1e7e026879e9dcb101c7098a729dc33884203863715453b7e4dc818914b518de2e7863715f23b126f0cab914fa03dc5004b3780822cda31bcaa30bda2ae2203c377080e3b7c070852f01c2137c6b682ff0bf20b042fb82bb025e169c31b8701098614241028de114b518de2d386370a12060452d4edf880e038426f8d6d1c4702b451545678ad6159c4ba4de183e61f92203c4070c1f038401b837b15a201dc02d8e22880f))) (q (ReplayFast.packedGroup 6 0x1540b780f71c660cc4552838d0656087417f85190b1a25cc1bf8451057606644828a6682df03dc7198055065605bc1d9832f05fe0ed41988a9b0b0e25d41bf821d0332043c53243318bf23922197c0f71c660154195816f0766087417f80e10bf217dc2258453025e15fc1978e1109ca15742d5842b066236e43ce87a506fe0e3c0cc89c1166e0c1c2078651139e10043da433180aa0384708842b043a12d4198838f0332066c0c189c1133626fc1838513139e17b44e8433180aa0ecc0708e1101ee38cc272842b0996087419582ff12de0dfc19980371936054462e8330885702ac4e4433389ca03847088031005a26ec2158b3703322702198c3b305fe0aec34383e3090630e4308432f81ee38cc02a85a902df0ecc27c82ff01c217e42fb812f09be0ccc2618cbd0f4a0e341c783af0afe0cc427e816f03de127c19784110bae2e84050449f871a0384006815105fe17dc338867318ba1b142b6849f0a3a2a9c67c85c31a5e194228ec7bb05fe346c2dd865101a61ed227ec2c10576294c10281f30e990ebe2c587b88667137c1d985f90a120ccc2aa83b505820aec10283ae876b0e342c1897e875f294c2c581f311c10cce28484df05fe17e416085f7057604bc2bf851d076a0e341c7833114a608140f988ce86630384708870080ab03dc71985f9075e29cc26f805514ea15542d08a7c80ab0ebc53980f714e217e402a857f0b06331453b405581ee29c42ee8a770766177453b84f906620ebc53982ff01c213f4364867717360ccc52580550a12395c0758a0a8bbb03841d78a7309be04bc2fb85f90b73140c261853d801a054429cc44b184d13f61d78a7309be03dc71982ff01c217e42fb812f076a13f427785030a1229dc52585331a1d13f62fc85f7098632f43dd87b90a7a29f42cd8a7709f215b40f781f31bc6292a1dac97f12de1e9428e84c286630ebc53980f714e20bfc4ed83b5066214e4339433180a217dc199833109de13f420885e114f514e62fc86c50b0a29dc28185730b3629f21d7c21d01c206640cd818314ba26a4525805d1a1a0eba10ec0f7043a134e5388407816628821d8c051076a32121d7ce1314f50c66337857b1d7a2e8a10ec0f71c660c2c17f80e10bf217dc097821d00620c6426783af09be0ec41c6881310561c143818c9b0986199427785030a0a147441485830a722abc2e8861487630ebc26f8319099e087401880f71c660bfc070812f07623bac1ff8d3d0cca19b43378629080e26b41be810519f6283c3598a94880f013403743b1817e17e42fb844b08a6103c54989d308021ffc41c870b0a7e130c28e8836875f0c6410e8031017e03dc71982ff01c2112c22983af09d2103c1d884f5079e2a4c2008839104614fc64443cf9a561abc4fa43b1951a2a7c1c6840110450ebe18c84cf043a00c407b8e3306160bfc07085f90bee04bc1d783b1151a0e3441587050e06326c4148539098619942c184ef0af62a7430a8cb30a16294455085dd17450ec61d7831901ee38cc07083b1071a163441443b189ea0c6410e80f705fe17dc2c783ce875f0c64267821d006203dc17f85f70afe0ec427a851b19121adc1ff840118ba34ac1d743b18afe0c642678537043a00c407b8e3306560bfc07085f9058217dc15a8a8d071a204c3828c9b06fe199433480370d7e053c0e58d21153a32cc0f487551aa6294218cc21d01ee38cc17f85f90bee0c6454784e50aaa15fc1d88a8d09ea0f3e64483ff08020ebe2e18a928633087407b8e3305fe038418c83af079e101c4f98401102e1c2c2158a9b0d2a19e2215c0e10bf217dc0978e1109ca2724261851d0aa9101e070838f1046100455386371a6a2a7a1e7c4f5079e164c64643cf843a0c641d784f505fe27cc200859319110ebe2fb8ec08633087405f80f71c660bfc070844b08a6103c2748af906320ebc21584291026206c1e28814875f0bfc07083af079e175c40c843510760f1441643cf8bae20921d7c2ff01c20ebc70883cf015627421e7c5f719762e842f08a510a16351c54e43af953632ec050431987fe17e427a8c890afe161c2aa8aab14ca2a9430685f108523474050421d81ee38cc17f80e1075e0ffc2dc821d005a0e3c4098705063210ac21a866518ba2094413857b0d6e175c2698667080e13d464683cf1041199e2fc85f7025e137c26185050a3a155405044d385fe27d43fa840795422e842f28ae314a108762dc80e1043a33e41d783ff01ee38cc17f85f71332134c2038537071a204c18b842b086a317441286b70bae27d45518aa10c1a199c2d449f589ea163463e440781c233e44cc84d307fe0bfc2038b3709ca2a6c1ea86b70d6a31743378d3d062e00041e48c84880f038467c89f3133227d4708840693eb29942f98a9a93e703845538e11139d134e26584d3153d26663fa810b0cf1264602c81268feb137c17f80e10bf217dc097838d10261c14215843509862094282851d0bae183455d45b981c2087467c83af008203dc15f85b9151a2ecc7348c2a8b73087407b83af1c660ffc3fa8a8f09ea038467c8a9309a60bfc2c7851b0d6e3174685810b13590ebe070821d19f203dc719832b05fe0ebc54989990b72271c4c8837f13a526460708cf9152627cc4c88a8e93e7137c389c5f9076215522dcc0e119f203dc54984d31c660bfc2fc82c10bee) (q (ReplayFast.packedGroup 6 0xe342c68537061e0f0c71982ff01c217e42fb812f02c2143426184e90312295c225845306ce042c4f7840f12e106260c184f70a1a163426385f90a361adc62e8d2b00023ac418e416194aa16a40c18828823b010418785f90bee04bc4d789b30a1a130c27489b50bda357a020c023008226a41c689af0b06158429b83c31c66038416082bb071216a446d8829031208140b980651a1a2be44d089b68083008c2c185610a6e0f0c71982ff01c204bc01b811d0b5205841c68040831320a42b082c10576081c11e88db03ea0cba0b0c4c700be160c2b0830f05820ad415d844b02c205bc10389db047a3a54525416f80f60084061811882c314dc16082b503d2270c1c881d51111047601185830a6e29cc1c6856100460f0c71982ff0b5201061b38972804701540b78023023a05845408041135d0586699860f13550476011816f00aa047454080551db904760b7802302c234cc08e8a9d05fe038416082bb0a72294410281f306be1f920b0cd33030214e4528411d804634cc0b785f90a1a23dc2b9402382de015408e802314de29dc602859f14f9008e08e816f004617e40b08041136614342b9859f1371058602a8ebb1355008e08e816f00aa008c54281611c422a2a011c11d02de008c26382ff01c2067c57c821d155a06242bf8e211561062611f8a550312382c35b8c5d06be1bfc745423f8b8e09a46f6421d8bf214342be857303de15fc29c819b05fe1ba4025831c833f04740b7835f02be0d7c28c82ff01c20aec15f8a67033a0874569819f04e228543fe82590c7508762888eae829b00dc07084510576052e73a8e8100ed01060708040823b05bc070821d008205bc10e84f10046160426382ff023a26a40cd851b0d6a15ec0a585391495052e0f98d48823b05bc10e8023098e0bfc0708de50616052c4cd888f136a053462e86b71a7204742f6853b136d053617f80e11a36267c59b835f18d5052e17f84c71bca14dc070819b1a721adc62e8e8b07fe052c44780ad145a0bfc68d89eb05fe038411f853c82970bfc07082c1056a07a40a689cf1a3626ec11f814a86170c2c17f851902e634e435a86c30d6e31740b7821d09e2008c2c0853301c20b0415d8e8b07250c2e17f851902e634e435a86c302de087427880230b0214cc07082c105760c2c1c9c3890ada0d7c1df438983de07cc11e89a48617038417f816f0046160469c86b718ba00a470b821d015a02741c983890d6a0c242788533098e01541fc830b0b5614542e3806b01f60cfa2d5c56105820aec1028d8a87f30b0415d8815077f15842b58cf3040a1f92185c3eb07f211f41df830b0c3e2104353848887f31b0c383856d105e18540f781f308ee12241fc823d0d46265c329430b88fa0efc340861f0db61a9c6ca84890ff108760118561098e015417f8a6f1bca271410e8d390d6a283401184c705fe0384744805900ba278a10ec0550332060c0cd8a5f149a0c1c4d5402380aa008c5378a83043a2a0418589ab0b5606640c18a5f149a0c1e37383071da916d62f68a868b57038470889c5005a087454085ab150a0bfc69c86b718ba385c1c383310b4a2a2a2d5c0e1061626ac70889c50b320cc404d89dd15a20f943068a8a8617038470880a5138908760708e11138a168c10e80a5135508760708e04804703846998023153638444e480a5008226ba011c30f0bf217dc09780230a1a130c2b984e50b3e2aaa0afccf30e81008e0978023023a0c042728cf306c6057a08ec0e10306066c4d2804186c62b52011c5ab061603840118aa51c2207344e680a51365008e17f8d390d6e1ae462e862700460384020814f094e0d7c5698c6b19da284a020c2b50896010401e811c80470bfc0708dcb043a008c70c45ab80aa04bc53a84e51c263bb2185c30f05fe17e422a8451089604bc1858ead1a72139418085b51d562abc57c8de886171ad42bd830f0bf21154228844b025e0c2c55284e5060216d452a8aaf0cea2ccc50a430b85fe03842c4830b06be207229ec35f1de10c2e35a857b061614e61af8cf28617038416082b50576081418585a503d2294c71481f31a9226c2185c2ff01c2296c0f98d490fca0d8c4dc416f80aa29fc6998a8d02de015453f8d33151a0c3c2fc845508a2112c09784e90b6a2be4765421d8bf21eaa0b7ca93025b17b407bc39f152901560b780f7043a0154546812d1526066c0cc8183135a298452786e7195504b60cd8199135a0c1c530405581ee05bc71984df0e26137c0b7805501ee0bfc07085f90bee04bc54785ab152213e4299853d098614142848a95149e04b44e3853919a504b609684cf06161fdc332866f0c2a174c65b453d81c2137c29e45ab82de03dc24f859b1531127e2fc8cc482df03842fc85f7025e05bc24f84df0b7114762fc85950aa913f62fc82c1057615cc2bc850f0405127e0b7821d01c2127c05189e1184629440c0817f135e043c531449f82de087424f80a3065e066c0cc899d13b21b9c18389e70bda279224fc21d01c2308c24f819b033226940878a48893f060c10e432f93c2060c4eb416f81c205bc1978aa51c2202ac4e6432f82de0cbc1dac0b113650cbe29b832f01ee16a401b80e1066714e4615432f82de03dc02a821d1c660bfc2fc85f7025e0cc4552838d065e2a7426f85910f5e25cc261850914aa06041be89b2865f) (ReplayFast.packedGroup 6 0x149c05f81430a7a09f43c787c9045a12b425f830d062617142de84b108061164231840f0f7912c62a784810961153e61085d90eed14f63c78767053e085c38741438a4e1e3c05f84ad001a12fc00d853d0ece361c16c8e2d1a9a367c3e485c3157e1ef422c808f0b76093415b822102862f3c3bb8e6b0f86176c201453d8a4e1e3c143822d095a12fc3e485c50b7a18445e54539858a36bc6dd4527817e373c25a84bf0eee14e429385e30bb2148229ccc3905a20a7425f82b71c862afa293c7c9096a12b400a800d097e043c14e829705421d9c2e287770e1e34640a885bd0a4e178c2ec818d15f5149e5cb818115ad14863e484ad097e1d9c2e285bd05022f2228bc2210526368a289c5bb0a2504761878b6d023a0d145bf43bf877e30ca289c5bd0ec90efe15f82b5010e39742898087148e0c3453e83131402103c1df45138576399a22bc31106262ae422b43ad88de02341d6450d8d461b6c6ca44f987b21222258c5d70f8512663028495990e1212249c4930f5e151439a44938a7e150439444678afe149a216c2d3188510ae2688e9687d70ecc29983ea8803074c70d43f985e62f3a1f5c4f907f10fa6196878287cb1f042df876c877f100411b87648047008c21d83be875f0ecc1d743bf88d20efc3d08311062611fc1f58456879f28cc216402388d2008c247418988ce377a011c3e5077e12b418784bf061a008c5108a331446286c512818914560ecc3ce84350f6a170c2dd8a2c831300cc2cd8597144e06241e78a2887cb0efc18683e508560fa43cc879d0cb21c9416d842d0582008c51985a503c910b6234848e88570f941df84bb096a1e84215842d0f3a15cc46c442b87ca0efc3d083eb8f3a12ec25a849287cb12ec25a83e507d610ac3d787a508d2123c249c5730aca28aa215c3e5097612b41f5855508560c342a2853f0e6a0b6c234848f0582008c0f2448f86220c4c23f845688572e14514842c877f10ac1df830f14460d141a1811d144d0efe1c783be885b0c4418984930932115a1dfc3bf065d10ae1868a21071e2d9208ec341096a12b4187811d16ce10ac5b6411d885a0d041a3848f16ee2b3425684b50a5a149c6f38175036206bc0d4859d170a2d745a28b4f1712133c08e448f885a0d1c1a084b5095a14b42938ce302ea169c2d08b7115922dbc0d881af0352133c5a9809f169204760198057129a0472216c341096a12b41868b6516be10ae2d3852687f3015c0f986cb177d0efe187830d16ca0d0c5b64393896a12b4293439186a61f12197c32f144a2ddc1c7c497092230ca1c4c3d10f490cce03c8766866311d423987b6865f126c2478495146630ca18fccbd01310c66200831e86170d4c265857484cb1344319426384ca098a183c4a70962156216bc04905ad0bfe266851a85af009c0c8806e84d30b546c0424b871e073a11fc4cf0fed07a6268811c8313063c513416f899a063c1ea41618a6a332c2aa414d806634f208ec1d30316325a070c54f010f03840118aed056a0afc043811d06d6203a08ec161023a05345464161810e03840118aed056a0afc1b88b1b1d9d0536043811d14c23ba47738022810f04740118eb501c22bb412080870a2605346568eb3004505360118eb5010e142408e80e11aae14845464087823a008c75a80e11aae0b0422882bb0a420534546850306e208142f3852f085a021c728414d829a047407080231aae148454a8aed048217b4549414d81c2008c576824100463ad428585050a2204740708d5705fe148453f8a93149e2a3454884c91be5047608e802306e6047401180e115da2e0c0a680d3056a0afc678824a829b043c08ec0b10239052e05389c8823b047407089b11c2202ac4cd411d8786008c75a84eb01c204bc29b80b1029605344d7858d02c204744d54161935e0b0415d83010a1a26942d489b3040a060c28b411d80460bfc75a80b1029605344d7858d098e13bc1958161134a04740c1850b0a3626dc18c86b482c3052c058814d135e163407080231aae14dc16082b503d20f0c75a84eb061a17e42fb8cb30a2616a44d989b7076620c40b9888f1341053601183730299052e070802301623ad4277804505fe114415d8d330a0614242c8811d06ea01dc5688e80823b26ac4d989a50a660ecc0f98d15173501567628aa28083117c16b4023808202c4011404180aa03840208d33135600dc199404180aa01044d5802300aa29bc540814b15060e3401b83c31c660bfc07082b5089604bc08e89c502c229340c186d50e0a277402c816e82c30154070802314de2a040a58a83071a0f0c71982b50576058452f81990312288a0b0c055060d04762c684cb1bca026c08e8a85184627720a5c05514de008c1e18e3305fe03847088331138a15fc6388c5d0d6e026c4ee811d18462a1469c8199060e297a08eca4d1d4e0582020c023078638cc070812f008204740a589b1135238442728331047e266c180857f09e205844d2423f861e008c1e18e3301c217e42fb812f1c2213941988301098615fc277850d139a29540b0c1831919052e01b80e108a20aec1b3814a823b010401180e1153638442154041808204740b08a9d08a20aec11f416188a20aec0b08a77047f0d9c10ec6d70249058607082bb057e05842e38279020a043c13a419f88a20aec092418985fa0be440441618046))))) (q (q (q (ReplayFast.packedGroup 6 0x96c1a083e5061e0054186801b15f62f645f38bb5178600a40bd8b0e85530a740c484ad097e043421c82a907dd0a360838d2c82a70a5c075827682030bb425a80151a320a5c07583888193317c03a8189096a12b4006801b0192023c6cf815302020fca064cc5f00ea12d4256800d1a9a054c06481018542373c18285a7131d032616a82a103121834064407586220a3425d84b5095a0c3c25f830d003601d423782d502320404085837f0a52374c18f8d2c80eb0c4403a818902860a341d784ad001a11bc16a846b0872309c08c81531b9e0e4404f83930b0101d6187830d0a4a01d41bf4393896a12fc2f184ad0b960f94666439187a21d841e887b5017e0f4422d85211b7a12041fb87b686230c441c887a1042a1c921c8c311077e0e4c1de8390877f0a340858d30877b06240a183cb07ba1ee21c4cd6b1a750c46146838906220c345dc82d508de06240a1811902160f7c187830d0722168424443898312050c1468311061a1c943d1845f059e2ee429b86010db230640c4814308ee2e9c6e78770851b06240a183890c1e0e2425a84ad077a14b4186828d077e2f441878bdf077a0e2425a84bf082606c414a8af10bc60d1c76c80a088270b544c443bf897612b42ae43bd897612b41df83bd0ab10efe1468389003e0c3c1868bdf17de2f445f58345077a380a146c3bf071206240a184b5095a15cc29684130e7211dc24286a10d46306436d8ba70cc21c741468718882706240a18389095a12d4296857308261ecc23b84850d421a8c60c86db174e19843b9828d0ebd104e2568389096a14b42a28189028615cc23b84850d4230646d88779052a370a1dfc3bd09250e261df83890312183425d84ad0ab2179a1dfc3bf0825115e2678de48827003400d808f12c50efe1be83bc871306241c48142877b007c25d84ad0aba16a2049c2e70ad6024c34143af856a114415d844b1cce0462115c08703a6027a0c4c01f097612b4187822b0c16125c248849b077a155c0c4849318662a0c55283af151d0ef6169822b0922125c30584bb095a332461983ad8582174a115c4690456123a15ecc471915007e00f814308d20ef461982bd0a9e0eb215ec01f028611a415a811b010e0b0415e800d0036167c2cb81e50312023a1dec01f08fe050a1d6c3bf08ad0aa62e283ac84570aec15a8302803f007c08ec54f0625007e29e811d0f4e007c30a8477023a0ef200fc11d04560af42cb82a905d6104c006801b05aa242400f808f0c8e04244b1422b84d20aa200fc2ed095a007c00684bf0b0607040f282c31c9608ac0a84615823a0e261ec83888c1f0f641ef87988c0f0adc61c45b99da2091a244cbd317c20d1c57a441388ee122408e85730786158420980fb07d20b8c172876e882711dc244811d0ae60f0c1dec4850ac21a843518c190cfe181c30182ab05c61dfc3c587830702104c1de4513888a109a244c48905a2183a244c561023a0f0c24482bd0b3e16e42b9826d05ba3182244c5b9023a15cc1e185610a2611dc24486a118321a7c29e878a8a27158408e83c30b72144a307c2bd0b3e12ec25a8d810af916e615e859d0b3e16e425684bf0b8a003418282a102a20a5c0be8e4307c905f625a80151a3212fc2f1830f061a2ff45ed8be918122f145db83450bba05f431145b9878604742b981290eba1e542bac477096336643304313861a0c4c06784b08a2715cc73e43e9892a181a154c4bb096a15f208ec513070e0af42bf84bb096a0c3c188830d0aea11bc08e8bb90756165c5e98be117da16e427a84cb0be2027c7088175163e00a457a81a10afa2ef40f78e98823b0af41548513097612d42cf83e70b3215f408e826905e612b4187800d02521c846a68bcf02a60fa45f281d31749047615e859f096a12ec2be8269057a167c2b0860f08be09b4171811d0ef5183e08e87a28be3132c019818f163d144e188830d07862ee415e85370aa6165c33185f10a42117c28986008be30af42cb86630db230642b084770c0e0b8c0fd451385920b3c39043e58a260f922f3cbf30927124c3e687390a861eca2eec5d90ee9174e04381e48b730c3c1868bd317c20d145f645ab95ee2baa2c6c6cd1d41160e04382c1056a07922c0c7590df604e438e43e987d21e2a08ec30d023a2d921f4c3e90ef50e46187830d07222bbc1a2834d15d10e46187830d179a0e445ee457586220c342ce859517710e761ce82fa8ae7117c22e87b28783024c1e04565976e05dc5e2452187a21eea235c46f18650eb6186831308d6103a0fdc3d10f05050e1d6878f1c861ef43e485bb03f6153c16a8143096a12fc69d87770bc6176459580ad019a2bec08485208a9f12b425f85c51b0e170a22cc0871ab50eb622c83ad0ece0bd40a184ad097e361c06686110b862cb222cc4590f9114f6187848101da03ec73c4459875a1d9c6c3854e875b08b425684bf061a0c4c1d680cf0a790eb63de87c90b82118c0a182871c6a369436f821f0d1e1ddc61880fb0f850cce2df8c3083f707ec19942a986220c342a983ac83f707ec3e484590f1e0b240a1801f002a003400d85bd050e25e43d484650cc2369437282a91c8d07ee0fd845985aa390c69d87770f7a1f2425a84ad097e170c22c454f8b761ef229ec46d0b8a103a29cc2e30a71149e25684bf0b8912c6236840e88b3178c2dd8c4e8287) (q (ReplayFast.packedGroup 6 0x1ae02385f905820aec03580fd015e0d840cf40fd8a0e1b5c2cd8c94815f0b0415d839f015e06c410282bf0576339413d80fd024e293c0598a1c824f0574095812682bb339450180b3141d04ae095816709fe014c0ba825f02ba19140f9873f0e7a363c2e884c50a4612942b188ba81fb0afc15d827b010e290404f8a35148a28140f9858b04be1cf445d85231b1d02be1cf82bf0576339413d8507010e0b0415a835b1bfe339c2968e5f03ca13140578a41146a28fc5228a051472290c0f984fb0a66014c18485ae815f112c22a83a9057e0aec13d80af149e29645298a4b03a60e342ec8864815f05dc07e80af04be049e51880b3152902be0bb8a15015e284a07ec7e10fa607cc07e406b808e01ac66a81270a5e15fc2cd85a1021e021c0dc81f7146a06044d141f782ee06344d241b9810e0b0415a81e5057608140dc8e4f0fca20540fb87d6824f003466a806b010e17e416085f7056a0aec0ba81b1024e15fc2cd85a10a3e148c10281e5098606e4727879b0e461d140fbc56b01f906e64d689a513660fac4d841278362335403582c10576127c10281271c9e26b44d28edb1365049e16082bb040a049c0b3cc2d1365049e2b388d3119d03f60438a4103a62a92035ccd5144629fc0358a4d010e28ec16082b5057614bc2cd85a102ee081454281e5150602be0f981d30f9d01ae0d880af135501a61358ebe80cf15ac40a40558bb2218a023ceef008e29b402a8b99157617bc1548ab880ab29b404385f7056a0afc55185f31d8a2ae42f18531094e0972023c06700aa2a2c5d580471546107c762404780ce01545458515008e0aec15f8c81067a09d202ac00d00ce04c402a8a6d010e291c2fc82c10bee0ad415f80691546142426184db09ba136471d8ab9142e2aac0f2823303a62152034ca6d010e291c02a89b90322009c1a684cd00d2286416b862518f608c40a0406980ce09bc762406784a629b40438a4700aa26e40c8802705760afc52d827304e210945458ba30c7e31ec5938ab90462108c0a08cbb099a2a8a023ca6d010e291c02a89b90322009c15d82bf008e094c035806714b609c407e806915162e8c31f8c7b164e2ae465d82310e1a2a8a033c4510576018c033812680d70aec15f827300ce09d2023ca6d010e291c02a89b9032217e42fb845108a6011c0358067151628640dc8abb084e096420c88031262059c50b834d197a137455141b98bee1fb2023c047157606e40a38a8a8373011c55d8a5b14da021c5238055137206442fc85010372190c6bc8d7103de286403089e903ee3adc55841b994b614040238abb14da021c52380551372064401385f70cd606e455c8b270c6215ec6bc8d711432018421189e90bd607dc2858ab0837314c42d68b9907fe29f41ed8aa2808f296c0238a6d010e291c02a89b90322009c2fc8cc30c7e190c63d8677164e2ae4155806100d227a454582790dba2eb40c48ab1153206e42ce8cc4855729b40438a4700aa26e40c8802714b6011c661863f18f62c9c55c86430c4e286416b82791516019404e89e884f316b450b405594da01541558279010e291c0c582b508960afc22982a91572092417a8d170352042c3fd840f19450bd62fb82bb057e09cc138850512650aa604385f7056a0afc15442ab810e291c2fb822d0466234455c427980aa021c15a85f7057e09e4154c4db0b72234213ccb99157629b42f78ab880ab29b4118805484bb336420582468463021c523822d046608c455c8d0114010156551805504f22a2c27a8087148e1334536818b04ba33c453e8033068a050431c8c7b0cd61adc0a68c9b0a361b1c1ff83870afe341c555425d954629b42f98ab883130aec15f85cf04e632620bec3d10919054e00684e51bdd04760668dac80470a4c6b4400d823a003200fc2f101d60a4c316400d803e14f40068023096a12b425f85e10c22170c5c78b8d0bba145c1f2401f803e008e25a84bf023a008c21884691bae17242f08d9308fe177461983e51569050e2eb8d828047050c094800d0a7a1e2c0a9817d0286008c6108783088a309c0c4878703f7175c0c34189895a12fc2e28312830f11ec1fb845b090a1a8460c86910c0a180c20d82ab0c9105f6006878b096a12fc6eb84370bc21d742e487870bae16fc55a838f1811054e006876f0f1611ec6be86eb0de21b6c342800d02a6050c011848508be1e520a9c00d1bae10dc3ae87871b2a1e5200fc01f071e0f3a0a7c5bb08c61a2a011c00d03f5007e00f830f00460cbc5118a2b07661eea00dc191132500562dd868a801b390c0a78445184e062400a85c900360b4c25a84ad001a0f94306825d166a14a40a8817c829f00540c482ed02461834083830482030bac628401580360b4c25a84ad002a003425f814f02a6178c63482ed1c82310c61c85dd0a4e05440808c6507c9054e743801a829f006c169801f096a00541758c51029e34ec68c414f80360b4c6e94101803615fc0e582f5003e0c3c5f38c0717862ed40bb863c819311dc27c4075892a36c200dc0c9096a12fc720801b0bc2040200dce41096a12fc00d85e102a5006e720800d095a03240a780750312006c721814306620f0c21e837906ee061c37d870b051b36c412dcc871b81006e14e8075001a12b4064814f096a12fc72085eb0bba0a3415485c903120c3c0878107087a) (ReplayFast.packedGroup 6 0x26bc51e8a63031601b40358a8d00d233cc528806703122a82036c087147a06f4531818b056a0aec0368a2705fa0be4403406b85760afc0358cf300ce09ca035c087037a298c2e3806714a22a8412b806a80db052c2c6406b810e06f451e8a6303160b0415d81551c42167c54e8205143d01a61a8814b14e5019e2fb82bb057e109428882710bc5015602a806b066e043c4d7405b939207fc54d405580b601ac023808700aa01a403681b70256019c2cf860d0c960fc2033c10705820aec10287e502be019c52a412b80da0d341a98e210b3e169450682c105760814083839f0256053452c412b8256057e0f98e228257021c16082b503ca1f3c0568a1b03a628a2034c069008e01ac02d805502be043c16082bb040a041c04382b5134a06dc4d9858903e61fbc2d281e5033e1f3a034c12b00d2043c4db415d88120462034c0690bca114415d8568825704ac0878166829b292c0a5835882570154083812b029a26944d585d70bb212e2095c107010e05344d289a3136e26ac26681bb1be63b8a083c087031e060c51a40558a7605346798107136e059c29d89b7010e268c22882bb024604941338d4313661624600899b00aa04ac0ff89a880ab021c16082b503ca067c02a410799e6053429d81b9015a14ec0ae8a31144610640838a0282bb011c02d814d02ba14ec0438e21143628c4511857f09e60bfc67e8df083730d343668a89029616d20b3c6cd029626820aec087031e066c4d1414d88a20aec482414b8bee139c65c40fd9d86371a07bcca9151a26bc1a58a80814f063c0bb8a5080b7029c22882bb01ee016c4c840f780d603dc0538039010e03f40d28e1c81fb00e403b40a781ee04b40358047010e05340b380a701fa027c5d88a3d147e268c51d83551102131c0cd83d50fae16a435a81b70cde0ec40ae89d481fb021c07e8ca9031e13343eb81b702961adc35a8c7b0cde1aa40008027135a26ac18d8c851a2626ca0a5c18f02962a3c53f858f02c713d417f414b831e164c0b782ff0baa14ec54440a782ce04b42fc84e303fe155c2ae8597014e2a340a589ae814f0034053857f010e17dc654818f0e461f5c43f854b036e13bc0b182ff108e1adc2b58c7b18362732053c087014d059e043816703fe06e4053c09f1346029c4de41b983a2110c4e3416782c202c40cf415d8bf2143c100857c829b03dc0358047029a05740b3819f810e268c0e989b082cf011c03580f7029a0574058816184562a3a0aec32b010e03f40b0809f135a063c013815d0d51058607e8087025a053405889a3031e164c0b086d70b521f7467981b682c303f4043812d0162268c0c78cf3133a021c16082bb036e080c70489a4815f021c0b080af147d05860e981d113950576318857b02ba293c098830109ce067a0aec04b13bd053609680870bf217dc27181ff0aae15742cb8e55036e03f40a689ad014a271a0a6c2c1057608140ae81830299057604389a5146a295473d89be829b021c0a6815d134602944de415d83a2110a0a6c7d70f9e0d540f989b281fb03f4546412d810e0b0415a81e303fe0eb207ec0b1135d03de03580f7151a02cc51340f781ee011c04385f901fa027c538803309ae063c0968a9109e216240b0815d1a7217c435b838718ba31ec2ae814d028213841ff8977152505760ae8a7082c3021c04f818f14e200cc0e586a918f61adc0ae8d38825b29c4043809f0bf2165c09689ad06a605840e584a91ca6304c1c381ef15262ca4332857b1a92059a0b0c3530b2e021c04f80330bf2303435483870c6205842aa857b03de13846a4819f9526059e2f6819e825b059c2fc82bb0af204b425780f91106155436b81cb070e3b0c6064167810e0b0422a82b50896059a07ecebb01f9059e1d58df8825b04b427e800d006a0afc229807b15c904b602c84fc825704ac4d940fd808e01ac07b8407069e164c2fc80fd016204ac64f89b28257021c4d1818f0066132c2fc84f11a7217c435b838718ba31ec0a68e1b0282072c2ae84e10b7e26d207ec087036e03f405889a481fb0d3c2c982c10576060c40e8597040a1f940f983b481ef134c2258455075201ac04380fd025613b407b81670372027c5498127025a3b0a0dcc00d02ce163c04385f90bee0e341a78973024e1e5c2d48a430986142c2f68a4482cf003404382c1056a07942fc85f7147a2a340e9838d0b2221f44448727068616a43a384c281ef003422584550752021c16082b503ca17e42fb84ef098603dc51e8a8d03a60e3439340f7826213cc27b80f7149e0e343cb412b80d603f422584550752021c16082b503ca059c09584f309ee03dc0cf838d10fa074c522853b1469067e54a853b149d03de1a780f71d85059e04382c1056a07940358451057628f454681d3071a164443e8889068616a410e8a808257112c22a83a9010e0b0415a81e502560d3c0aec353021e26b2095c58f099e021c093809f071a21f410880870a362c7c35b803118ba27b418b824307fe12aa093c58f099e00cc0e98d4481fb021c5478a3f1536164c01984d7031e0d3c07e812718fa1adc62e8c7b029a05041ff8e1e824f13cc27b80a10a76294a07ec00d1536021c2fc85f709da2a9c07e84ef09ee130c0988a5281fb021c51f84d7006631f435b8c5d18f605342df814080d7114415d806b0c5e048a057c1d51379))) (q (ReplayFast.packedGroup 6 0x84c10287170ac21cac162847d05c630ec6dd40af82561e4410a871e814f117c741406983ea07cc58e406785da12bc00584c1003208a422582b508aa019c2e280a7020e0c0c30680470afe01a412b8207015e0584047420780ce08a425784c10b8a029c15a8303020e18342bf806904ae011c17e84550896114c45f85a5191e0e94086840e82c30f9c1904069808e0d0425e8131025e290c52b81d103a6273c55388bf00d20e1c1d28a9f14f213dc2f8410784520ad418180a700ce12bc11484bd0c16011c2ab8341040e0974083864b0f9616440b04207895e13042e28aa7042a089a083c4af098217140978541044e074c52140a780ce12bc26082290b8a12f439b8207008e2ae41a080a70c16155c3998aa70a7e1644393864b1525029e0978067095e130411485c5040e290c0988a5702ee1bd439b8ab9008e1c5c397860d08be11dc2928661036a1b6414a8c19174e1c6a033cc1504520ad417e80a7051e041c11484c1096e178c2578529026204bc0338a5b02ee291a033c4bd095e04c4099812f0b36019c1028249148228d452281f30bb21cf2124c13102ee296452985d903a61c6a083c28f020d029e12480a70451092614d81b4814f029c56182b5026a04bc08381658492091c2058164820f09f46c3826a814f04c40978107014e28f2135c7110e121bd437c82cf15b9099e098812f0ac9097612e87cb0a861ec212ec5450a821eb212cc1d3176d095e12e85bd04ad094e099813505a60b0a113c7690b7a1f2a0bcc47f0026006460e812305e602620acc0d904c104ee25e84af12f20b6c2aa8e768257084c10d8732822711841c08be2810309640958175010212bc260825305220a540bc813b0b8a03ec178812f1682002c00c8133145a04d41618113164600bc0478159172a2e720acc131169604bc5a08387097a12dc25781330026081419f8b69174618fc62e8c7b08562e041d283a30aae16545b08b7319262dea09dc12b05220a54103813b052a05620bcc4af098217145848179040f1c5c2de873682f312bc26085c5161204ec0acc5bd04261e4a09dc2130eb504ae040812b02761bd414b82170e3d04ee37a813b040e002c00c808f0dea370c38f8d4d050a1c5a095c2110256370c66e413b826204bc5808b0302f22c12095c211052e3372040c13b0256020403f8159055e0824717874882b304ec095822702b2112c114422780fe314c0acc21304121d0a09dc2ef025604c4099812f04ce081471b859901563802095c2270dea04ac14882950e2e1c7c07d85390e5904ae17881590e2a04c41358b47025e2cec11386f5095e04d4129827304e204ec3188c7b0af61adc5d18b51084a04ac107873282570d042bf852502562d5209dc02b0276325c11684d519b22d620acc12f04d62cec0988b47044e1bd425e84af026a094c0f782ef1c7e09cc0ac863f18f604fc5ab826f0aad05665d1815916a213dc052842516aa0da4563426f826204cc0da8595040909ae13e825884cf07540e88b3e84bb1dac2df87be84b304c409a8e3884af16ec3b1422985aa30fa113c2110262085c692871e840f04c40978b3b02ee2d1a0a9c2ef0382081c16d82c3044e08a40a9808301120082121c3c71b3908de1038b19012d08d604382c1075a078c2cb814a8463068449f400d85e60032115c5bf0d1508766ca8c591b8106f616a8469070606f408c41158112398408a41f787a207ea0e4c473032d06f6746819f1c89054e0e08203187a054c0f1400d88fe335c006812283770b8c55e418183022efa0dcc0631add067e03d803b0019065e22d8486816f1364295400d801a02da0c4c00d1cd905ce006869c81e700340794167801a0ce204bc00d012d057e00681c8829b00341eb414b801a366a0a4c00d1b5103d600680f4828f00346594021801a0082096c1ad19a104ae27b82fe81ff18341e9405b80be1a4a02ac75304361d0a023c04700aa016c09580ff18da04b4156812d05760afc13881470292052c0a68a95069e29ea0a6c14d069e3b220a6c14b1d8d052609682bb057e09c40a38ea4825b0afc15a8ca90a3203f467885f705760bf4082861104e23a942f185e5094e10a4650412b808e015402d8cf3056a0aec75d80ff17aa32a207fcebb00b6146402a8087037a05cc40f8047056a0aec17e8611100e0b8c21b8431102e20646148e3481ef0fdc035c4631b790126013804900dd016e02d8055008e021c2fc82c108aa17dc15a844b1d7603dc4688cd51da616840f2812d01fe04ac0a4806b16360ea40a6809f14c208cc549414d829a057c1a88a5d046629e20afc81f0fae16f40e98aa6829b021c51c8a3f06a20e344094149810e0b0415a81e50fe61f440b08351069605240e98a3906b628ea0a4ca7506b62a0a096c00d17220522095c0ff010e269c4d1819f1bf626d207fc08701fe269c0c589a281ff021c0c68197146d03de04382b5057e0aa4124406d8426210a035c08700d628dc521823513d901ae6538233046e27c2034c4d900cf16842ab405b80aa011c358805b08a20aec07f812280b7021c51e8a6303160ad415f89af037a009c0348249153e08cc59387f30c6215ec033805b19e6163202dc087147a04b43e881d303a2016a033c9af010e28f4531818b0bf229440258cc3177e2a8454e80670a162a0407b8d790b3e32fa034c087037a) (q (ReplayFast.packedGroup 6 0x2df2015c12b16c6135c025800516d613dc1a981270056107405880a103de2e1c70a8b748257012c0028b6b02ee03045be84f702562efc6418b87162e1b5c1ab80568257009c31f857b18f6050460d842b06822c2c0ff80a081b7027458b40c1800a2dac04e8b1706c2015e0588b74805705dc27b83531a9215ec0a04005800a00ac02b8acb06960d1c5ba8b63016b2fec037405780560d04002850102ee015c5b1803309ae0d0c5ba810f16b602d431f8c7b1aea10ac70d8b27161602840e58b8b0b460e8c1838c1e816b35c4030c105165d015e00284dd00560d0401c832707fe05dc0828cf116362cbc5c58b25005e02d4060402b800a140402b8177026e0184565802b16ea0dec06d8b63064a2fec05081e7161604ac09f86310af62efc0ad8b87041e167444040db80c22b2c19580da80c302c45ba806100df02945854061804e00140bb8bfb16c6135c03086310cca10ac64b8b290142072c1c3818880c3140402b857b177e056c5c381ef1c0d00165be806f00c22b2c05880a5000a2dd2030cb7d099a01bc6f9850102ee28bc0158b7500c2306c0a386310c72163c2bd866f0cd602846418b9b196e0c9423c8b63039e38941ca838b04860fdc34b406f96fa14040bb813702aa0d041a68349068a2b2c5ba8b6300c200e470e8c1b00b218c458b857b19fd01865be813702aa2c2c0028341069a0d145658b63006a0e8470e800719be11b416d815c800b2c2c266850100ae05dc517813d1596009c0a0857b0d9e352458b81ef00f602640308b2f000a01ba0a0c027099a18c435a8c97042a146a09ec4cd0a0205dc03f86310cca1ad428d857f0b1e02841928b630066386c712814103960ffc2df8baf171501fe2bd8d5319062c5a015c50102ee311458b802b16fa13341ea81b50d6a354c585402b82ee311458b805900562c2c01a8d530c6219945ff8b6306ea07fc6a880a10362134421581d316b600bc09e8b25046610345c5402b82ee351c5c3850100ae04dc03f824b03a22d8c1ba81b7005618c42bd815b03de37f40f388810b362e3a015c02b0a0610ac5eb80a11716165460f41b78a0206d45be850302ee092c5b184dd08cd06d62c9814682270cec06dc10516d6043c59784d702ee28bc5ad86ab18ee095431f84b918ba31ec20a84171c4a2ca420080db0792044a0c4c5a3095101062f98b5a80070e34299858709e20d3c2658309076601047488d2b16520c5c338800300622d0c1228b2519f22e2a020c3b30a66199433486c30d7e1a242b6854700820f8a0c0c37d02d302c4565415388be16f43688660828f063c6b140f985de03e40e0820302d2054c17781c10406318c2fb85f90b06051c2a88c4a82f311dc6da416580620c620afc19d19d904ee0438bf0826b021c5e341018096060207ec349076102360438d6681030d8c586400582ee0012034c47b0cad011e16c81888033361c1914015873a121a009c015008e020400c82db0026373c0808e430e7a07d43a78757095e130439d85cb1b2a170436c8c1902ca2cd413386f6802739dc29b80130eae1d0c09487511b2611a46eb873d02321cec05f85bd00d1004e099812f1cee154c2bf84b7095e04c40058013003a319419482f3179e30fc102833f046a291c52d8a7d0a3a166407e8a8b09ae3a64551406985ee17f436f864d0471015630586f2803304ec0404015808e020400a81ef097a12dc0988013003202642be8068802b083402a808d026204bc10587930dfa0b6c4bc8e770efa168423281b705ce18443c981310016004c09780151c3902360f7820d049101561698e77027602cc176813104520c0c2cb85a5152207cc52740478102057c02a804680d301a459081f1178101561698e770a6e04cc09781e300fe023402a81350eae1cec3a482cd08ca1804370867b07361d2a09ac13505d212f425781d50aa904d625e84af0aaa14dc09a87570e761d2439e82cd08ca180436c8c190cc605963058db10ea1015625e84af05a639dc099812f03c602342aa8ac300aa04d617681d480ab1cf425b84c10bc617641768a310451011e040822702be02040bc8047055e0b7402a85370aa608343ab87490592119430086e50c420bec13e828702ca1cea023c53700aa154c02382db03a9011e09a81330e92011c16d82c280ab083402a4047808e0b8c10687570592119410b86010dee1b942928621160e06d20bcc08102f2094a0eacc3f0262287451981f30b2e075200ac469086a04642178785017e00543c4417983c201fc29b8793011a1df4232817884a70204099812f03c60b6c040422785b639da0bcc1790dc219ec1cd878082f304d409786010bf60b342db8e5d0eb504061298583026204042cb826882bf020425e84b7095e04c409984c1026a04bc16d8e7703c602342aa82f3040a057c2cb8a32820f0a7c0b2408180ce089c033871f172a0204083871b04ba019c38f82f302521cbc6eb8bcf02f21c5c39680d9043e0982083c1351c99020612e8081053e019c38f8b9505e6041a040c4b7098202042f1892d0e350976033871f05f20a0c040871a84af014c5df8b870cea2de211cc27f043e08e2129c2eb04a509263a1820f0f21089e675821704221c7a103c0ad15f507d614e816483ab04cc09a8a2b0585059609a812f02c9058623185bb080504ae0ea81d31601041e0988133172a) (ReplayFast.packedGroup 6 0x2b540d58b5b0d760182015c02716c6006c5be84f70996009428d86b718ba08fc585807f0d69009600d858f16f9006e0158acb021e00ac5658105165e0df4012804300362d345ad827704aa05fc3fe4025804a010e0158acb003601dc5a64025868200945a184df00863a3c5b5404380362d340218b5b00562b2c0128b43006e137c1a0802716c60d0c5ba8d6d1cea2e1c58b83bb02fe006c0158acb169a2d6c0828b2f04aa09dc4004043805600d60878aca8057006c5a6802716c600ac5ad8035068e2dac0028b4309be0d9201ac02b16b6006c5a68035004a2d0c26f81ad02022e1c2818c9d0a5a16740c08b74806b006c5a680450c7e31740158b5b004e2d8c5d981ad164a346c5c5888f00dd00ae00d8b4d0096009c5b18029030a00ac65880348057009c0158b62806b006c5a681850096009c5b18029006a31243364035806a2dac0218ce5165d010e01a8b6b00362d340c2804b004e2d8c01482551ae212840ab84fb193607bc5c38dfd01420e34060403580362d340c2804b004e2d8c0148c5b00362d340c28d7903de1aac65b8b9b006a02846fe81ea806b11e40138b63005228bc2678e8b19360fdc06f402580b6006e0138b63003606a4565802500570d1c1a880c116d500960128b250036068c5a181a91596069c5ad8131014a2c2c01a862518f600ac0244035813a0b5c021402b804e2d8c00d81a3168606a456580a5161600a40d38b5b02ea07a470d80a103960e8c0c44025804e2d8c00d81a91596069c5ad81a3168605d405186390c4e027458b802516d60d840244025868e009200dc0ab1686023401a8acb004e2d8c0158b25006202740c68b1706c22dac1a3804d04ca006c30d80a116b62e2c2d18df6815700d456580a5013a2c2c58b803d00c604d2051c1911ae502360248035806a2c2c046809b162d023601a8b0b004e2d8c0468b4309ae14240158b2518462e1c0558b7506f602dc05083970da61b043358ce702ca2e2a01ac05d006a0dec7064035806a01745ba80a31a522daa051c05d06fa3a6c0468b4300562c942848b5b01460df46738b8a8147009c5b183430316186a015c02b02162b2a015c057093a169c5c740278056009c58d8b7c80ef06bc0224027804e01dc1b98aca80ef01dc05a8b7c80ef009c1b58056808b00145a14043965e067c58b4027805610345c585f30056009c5a184091705009e5ad8045005610345c584c9008601dc0518005169a069456580270812185c6d58387014210ac2c781d30c6a31ec35f86b70a92128c28d40a380ee016c0d280d3159501de03b8acb000a2d3405180d3869a04f2051c045005610345c5840913a501de084802a80b700145a64045805605d40228b5b00b62d0c0ca81091595016e2758b36808b05d4015804303262d0c2758b8301a6054201cccf3169900be0cc8146805700bc5a1803906e600ac58b8059008a01dc0518b7d007233c45c5802f168606ac020404980ae2b2a01ccacb005e2d0c05880a516ea3574585402f80562c5c0518b7d164a00bc0c780390092028402d86b718f6306c3548b0b039600fc1d285e880b72b2c0028b4d16fa063c0708b6b00b602942c48b0b170e01ec0dc40e1800a2d345be818f0a2a038409d8515040214d42be4049959600145a68b7d031e00bc09b858f085618e463d86270d6e016c5b5851501c20bfc02484f1165e2e1c6118df51a8503861a0825080b70d340b14039800a2d345be818f0072038463d86b700b602842c7813f16d613d408982ff16b60d040d28e74827f018c6b0405b800a2d340c784cd064a2dd41ea8b6b0a2a016a070c18f18361aa42158b0b039602841d28ce88057028c5be80e1168613340c7802b013a2b2c1ae836f16d62dd407e8cfd07a904ee5c384f10b120bfa015c0e11686028c5be8b25005e04ec0028b4d01362c2c015813d99e62daa015c039000a2d340c781ff014210ac318866f01fa2dd41598e9d09ce00aa070c4eb008a028c5be809d159604f40d0805d01c211645b5850f00a22e1c1dd8d770682321404d867316161b147088585014104f604e8acb09d6028c5be8b4d1906190c33b813f16d603f45ba836f056604f209fc35d027e2d6c051811316f904fe0d58ad48277027456540a382762c5c0518b7517f604f604d8b0a814704ec0518b16827704ec02c813e827704f45a1813b035e04fe56580b5816a015a09dc13d168601141b8813b18fe2dac6b2815b02aa2dd45fd8e75027e2c2a0adc503155105565a68b8702aa0bcc628415583e60ecc46787e7069605fc5658147821e2d6a09ec005169a04f45ba8bfb06da2c2c0528acb035200e473a413f814a2b2a09ec005169a345c0b4402b80562d6a089ccf1005717cc5c5400582262d8c0158acb000a2dac713803906ba017c09b81551c39044e089813f16e9044e09e8b1700562b2c0028b6b02ee044c5c386d706820da41258b7d161613dc2c98d4a822704f458b802b159600145b5817709f6162c0a3824b1616352c5be83690225051e0028b6b00562b2c02f8341069e31cc5be413f827a2c5c019802b159600145b5817706c202045be813f0d5218c42bd8257028307b4597413f8396074c0e880a116160e8c674413d800a2dac0158acb00be04dc0aa809b161600d40518b7506c631d470e412b81022e1a060cb7506c2036a015c02b0182)))) (q (q (ReplayFast.packedGroup 6 0xf442b5826c801b117406440038006003201cc003037900d600180f28067000c0b340318006025a017c0030299008600180f4803b000c0a4401380060082005c4450245000e00182110025000e01780390062120c0058133003a004c0e580af006608243a182f30f0208dc1e880310c22000c3c984af098204bc2e2803517ee09642cc8c02807300c401c80330f1900e6017846900720abc08c810d026204bc08581b2807311fc098812f02460c5408281b2806b16f43ad40338426004a017c02f00621bf2017c02f04261bd2018c067005f072c009402d95d616ac5f6835315e900ae56c8bbb173e05ec573402988be05f2013c5d90001008e2eb8000803738d4002c6d9183236da001c2d9020d0006001801b16fa009c5b1800106a600bc565400380362df40138b6300020d4c565834f16ea0d145b58081170e0d0402f800316b600145a180230c7e190435e85cd171e34fc05086d3161638340d0810b020a2d345928b2f04aa014c06e402380362df40138b6300020d4c565834f16ea0d145b58005168602041a0802908422cbc12b8b4d0a2a06841288231047a008c07c8d548053006c5be802716c600041a98acb068a2dac1a08c90800b000c5ad80010682009c5b1801b16fa0d145b5804f06a62b2c082810b165e2c945c986310af635c401c400380362df40138b6300020d4c01a400180022b2c02b8003169a01240008acb004e2d8c014802b013a2c5c031801b16fa1adc62e8e17070e31ec0988a31000a08fc2008b0b168601ec01e809905e6025c04781f905b60b0c05d80b9004b33bc091400587860004565802716c600a4015801b16fa1adc62e8e1707b61ad43378025145e02840168599000900b605083c300062d340008acb004e2d8c014802b013a2c5c00d8b7d0d6e317470b83db0d6a19bc0128a2f005a00165c384f1000a11847078df107720edc1fb80a517c500b6287820119b500ae0018b4d0092006c5be802716c634e45c3850f005a028429a802b0afe00c410085768063000406d8aca8057012400d8b7d004e2d8c0008acb004a132c015402d8092006c5be802716c6000456580250996163c015c51b09ea2dac1af80568007000456580b116ea0094001800586be2daa001c0011596006c5be802716c60124517830b000a2d0c0008acb00362df40588b7511f60284052809d16162c5c01e81df074617a2000c025005600040508003169a00145a1812f00362df427b8049004e2d8c2c98c8d00861b545858b6b162e01ec71581df00be33a41d380468003006c5be8003169a13dc0248025004e2d8c265858f0a363a5435b86b5162e317402c823f1616354c03d8b6b06c62dd469580011a3e0c72001c02500362df400184f50089000e012801b16fa000c2c9802a8007000c0248025004e2d8c00d8b7d0996146c58f86b5070e19bc0168b75071a32340508b0b06ce2dac07e8b171a9633a40ef8b42805b0de4012400380362df40138b63005a00c40198b0b164a2d0c0d08cf91c222e2c05080030081012602580491595012e00d819b16f9012600d8b7d00960124050804d169a05d400d8b7d146238442728037039a2c2c0a881dd03b206645ad823b04c6026c0b681fd162d013600d818316f901260ba801b16fa009c5b1819b0306063c0cc8acb169a2d0c5ad80031616026c22b8b1718462e1a001c0251462076c0b88b87000601161b38b6a80070094001802b86f22dd2001c01b16fa009c0018b62804b0094565802716c6006c5be84cb005631741ed83ff008a2dac0268049009e016c5c5805d014208fc58580610a361ae4313805116b6057c5c78b2f09362c52028c04516d6013c0138b6300362df402e80a100a2049c5a14051808a2dac0138b6300362df40128acb00b62e2c0158c5d07b60ffc1208ddd00a1018600d8b7d02ea06740ca8b5b111e2d0a02ec05b1716012400d8b7d004e2d8c0128acb005200ac62e8e17070e0f6c1ff8b8f0b4a341a02dc01b16fa009c5b1802b18ba17cc68d8b5b021a2c92028c25101b5013e00d8b7d09ee00e2024c0250091013600d8b7d009a164c5ba404d804a2b2c015801b16fa009c5b1802918ba385c1c3804c808b006c5be84f5004e2d8c0128acb005200ac62e8e17070e132c0cd804507aa31f45ba804d8afe0fb45c74045809a3b5a015c6b70c4a009c5b180251596006c5be819b1a7202745c38b170dae1e7c5b54025804e2d8c00d8b7d099600945a6805d00562dac27a8045009e016c33886b707aa34e45ba8b871c1a308c5c78b170936014419a84111a4e10f202dc02716c600945a6804f02162c94018801b16fa132c62e8c7b1a7a346c1ff8b8b028e017400d8b7d17262d0c01b84e909661162027c025169a00ac5b5804500362df427a802716c606845a18127014206945ad85f317162e3c02786b702de34fc5ba404f98ba31ec5948e251c360e1c1ff81cb19e9012e0c78b42808b006c0178b7c805700e4012c01b16fa060c01280a100362df40138b63099600ac5b58df3170e010c5ba859907ea126c5c7404380362df427b802716c6132c1ea85930d6a323403f8b0a8057010c0158b168087009c5b1801b16fa132c36a804f16ea1074095402b80362df40138b6309961b5c5c3841d00a60502012c0051686006c5be84f7004e2d8c26580250a361ad42bd802b16d6) (q (ReplayFast.packedGroup 6 0xa0c08740938bca024c0004097841a025c0948213108602d40bc86f10d0a040421f4097841a035c05a8129012d035e09482130225025e17185d705162af404b845b01ae23a2089c28b10a1043e2ed8160820f1f1c6d086a0801300242f44089819a367c7168089010611140198121113e0442082cd4d07fa367a080c3d1114903960728dcc81fb0ac405e4069859606fc03440a7814e1baa07cc5e50e62000207ac5d71b0a2cc2034c56b00d1034614982211a11031606280d1002503ce23d85d7185e315c6c440ed857a369a070c5bb07ee101206fc5db02a503761e8897a81b7249c19689228173071c05c40d38bae06ea064c6a10183306459840238bca008a05dc3d1130102e61778cb4816f0f1403a40a785ce2652037c2e700dd028e05180a680770a7c01d40b58032009a059c92f19162182058c2e70ad60fa2053c0a71196085442240a7841e082443c40a384360834109884e8033390400c409d87a20f6448540998fd21fc46ca87de812f117c22e88dc808b070c022408b85c60052040c4770fc501f61708d4e80f7338448385bb120101761f083d107b225fa02dc2e305ce3a1202bcdb1124d01566d88940805f020c017402d87a20f644a7401980620b6c24589790032016c02a8057005a2bfc48c88ad00ba244202bc2db091625e457f807a80ab03ec16d848b12f2006411680551c62196c32f8c190d0a36c471e800d1269015607d82db091625e402a827d00ad016e23b803101f60b6c24589790906117c308807d00f612ac0168b8d00b616ec47c407b979e0b7468880ed0902028403d407d845a16f472d407b81ce309c6cf84470106004c0328acf157901de30385b080cf11d41e28dc08033120416d801905e607040928123012a045401040199c820062030c21f04fe3692022c08300fa1124605402d91fa228402588fe803334445e782b701da013416d80fb0252018400c8045003203ec026805480332f3c15b80a11a2203b4026897905b603ec24084830546039c61380cd1b3e184422380830866043c009801907de01942138531049e04b4016881080c304a4030829f12f209f4094805788ee015c23b85d91b621bb4378861d0d0a019c67085f480cf23f448083d91b81018601d805592f2120c30884ab08ee015402bc925125223d449783d90439015623b80551b6223f405b890080ab338444e4045819a0444123843315a100ee16d811c805f02240094027804e00bc01d889b041223bc17582111ba220fa01dc027005e00c4477820b085a20fa017c02712d2083447782130062226a013c02f004e00ec0228057005e009c01d804505d63744060404580f602e41508c408077364c6eb80450076084c42d8867012e11fc179812300ee223201dc03b0089014e2ec892a808b02040304027805e009c02982eb008a2cf46e481c105a634ec7218ac11afe00d405884ab018604240a58055015a26d405a4055945a02d2029c02f004e01540538b3505a634ec6eb8e43003a02c4255807100a602b4059849b15e5014e2f280010126083c2ec8946804f009c001802e804f00bc6c980671bae319400e80b1095603a403885e5183a018c01380ad158a2bec570809304be08344954027804e014a033c067101a08343f54067842e082c463402f805e028c05d82eb00ce225c1088dd11075019e01780a301760bac6e78c391c86026404e808b00cd030606087d9042a20f2060c2190422226205dc07b05aa310a05cc0b911da085442540b9841e082444c40a7814e1fac10c88ec814f083c105883c8147028c4c680a7006223aa053c9790096261a051c031005e25e46e78e430146027405388b7008622a2047c0b317e901d623b807480c3212c1068874805f018401782130422259c4ad880d0cb2254c6a681731206010c495402f80c200c4017889702520a2a018c2f303820b6c0508025008e00c401982b90249009607180c3004900be4b3802f10e90186040808f05920834475884b0252319403088e4811f0204463808f10e902de1ec825a816b3134478403b88fe0bcc09281230076256c001811710ea19644a940ab855e39c2029cd9300a624aa033c0ab059e196403340b18b7a16ec48d40af808e11340618cae81430b6c4b5402f92b60f4423a802f18ca028448140679306019c49b40ab9122219c23b828c814f0f4423a85b300961bc44c186851b8102966238d94814700d46cf80cd0093020c02440a1843a258204ec915008624f204dc1c10b3e169472f81e5094e054204cc46f18aa045c67b8085018600cc02340978bb2219a049c5d91d25018623b8060806b032c0448646800711a40014027841a0b6c01a85e5004e22da047c97912a6012c4ad408d80620e12025c04b0d31022e1e883d912f901061e880408103084c54b407f988e029a03dc07b109608443f5407b8412082c3ec40779af603646ac86ec8077038c018403588d20e0c08c803b05e200d403d8cd680df15ac1e28d9080cf36246238db080c3362462c819680bb0f142b58e7c80b70b245d38c0f05bd015e305826880a717940134051858a0b7a027c0850116004a026c48b055e2f3a025c61f0dde16ca024c0330015011e1798031023d002e176800b19ed000e16d8c67010604640448002808b182c6df404180821104049403588fe00d4091404388be36346d8404185ce) (ReplayFast.packedGroup 6 0x319400c8027001200b400a807312b2012c4a84023800231944bc8019004e00fc6e78045012200340268aff08ee0024014806b090a1a8460c80551afa012c011403f800225e46328aff08ee255c00683d9016100a6023898a803f084c42f4007800e00360188000800f013c2088007001a373c049400780de0034004822d000225e416d8e6f002a014400388e911be22d402b802905e2308404086a3088a085c2e786db0236019c04c400780120144162800105b6003400388bd0376007c1788c210b9e0a1422287f100ce046a00ac089119a01cc462400d807e005472080270082390c064800c802b00fc029802700820024037800d0d5a188403e8074801b003400a407580a6009c1738e73020d01ce239821c80df319400040678532039401780ef1bb1014e00c8000809f02d4000404d87b202ea019c0330241011e4c2806f11d100fe4bc8000807b033403f4037801222aa015c2cf19163624486401f88ee022a00ac1c912f5001e28681c880030054000804d004d000601580151a4e0004003848b0562031c1578e430822120c00f861100a600dc0758ddb038a011c674803f08720fbc6378b77091204a44364037802a390c000802b003e014c2418611082217942eb8bf908720fba00fc0151c86007c42b885308ba04a4069402b802a390c24180010c22349c003848b0562031c1578411003e00dc029804f01d6376c0e2804719d2393401f803d08720fbc6378b77013e122409c802a80a70f441ec802d0bae0a1c0a98980809f11cc1098c3700a500de10988fd11fe19644834001802a122c15880c71a4e0abc0678e43022e0094042804f0066002408f8059022209f401b8067082217942eb8153000204a443d4037806e0444033c2990fa900de1048411012604a446680a3115d008e23988b3116222f41e284b0802b00540118009006e11dc039806715fe015c258898a80e7005401180371092235c474865911bd019e02582091109010e4248213118900de0118009002a00dc46f898b05ce010c6ea893b0db203ec60c8da7004d00de23b81170046002400a83d1006e315404280331a5a024403388e9012e12c201bc0370252084c05b40678b6615ac08986f0806f231410488728047005400f802508ee2bfc01180370962015e1ec80dc806f00540128aff07f2009c23b898b07a2175c03a848512861a8407580af1832032c73f800b12c9008e42c8913121a196448f4015802a008c0048037004e390407d84830c22007c25580731b2a170436c86e3171a2adc60c86850252029c033805680e7007c255845b017a021a035c06b1b2a1b6460c8d7d166222c2035c8dd00e624e201bc009006e0f641e888d513020294598403788ee116c242821d0d42030406a4023802a0fe40138023011a00dc01683d907a20b546e989811042175c05c403788ee116c242821d0d4a187401b82d51ba6175c0c388330b7e0a242fa403783f6257a011c47708b6007c04e84850d421a8c60c86db0bae369c0c382a51b12246200ac025001201ac7208bcf01f60b742418611003e12ac22d8015018a01ec1e8803712bd005623b801f058e04a40dd8023002901ae012800908de116c01383f7018633dc05f806b016603560fb88e28187023400f84ab09060314308807b0112030c1e88ab705ce2cc407a822f10e218ac37540c588ee116c10e80b1919a02c44af40c388ee116c2df83330d161a3417386a301123702046c4770285009608b802501c60234019402585e6011c09180c3004a113407e40bd8b7e04a45c640af984203ac05740b98512054a00bc5bf002d02de4248041111501466be8c0f00a102ce173822a814f253c492886f1182029c2d940178502005a051c28101bd01ce2df828101e9007e1cc801e80bb0a746604053890a1a8c36d8075016500ae0948806803f309c222822d00120bcc18a8053003e361c11680091a9a367c613844505e604942f4805d007a03546748bcf08ee02dc61084830c22001c06682d9199e04142598225087a0cfc68c8cc700560dfc1e184850d461b6c094880a80bb0a7c2b883fb00e6148c1124053816e028c05b801f0906184c6138d4d088a0bcc5e78c2100ba0fcc2f28bf90252014a05bc2d1045a0a746608008812b1b447414087925e255c05b895e803f08b400f800880ff0b6414f807f010e34da03fc29f05b208842b780b90a9a15c40094073828a01ca01bc87100fe015a011c5ef1719007e1798023044203ac00f82930a9a075c0b58bcf1842376c2268095018a044405e8047006e3414126402385e62f3c01384110045025e22f845b11d102261e888c28013025c084800911420224452897911460f6472188a71c8207ec4544089812e042400488a11c8222a472188a708b6210c45682cf01e6362406c86df00161a3c07040098fb6353446083d908ba002403a88af05260222084c1090032043c013897918ca027457f84730162246423980b112160a9c4894045806a01140198d2c8213047408784130542082c093410382060424005412784121f4208ec10f012e0456104885280a7175c029410f812e1f6c08741138d0a19f460b8484821f353461b847705ce002400c8027005a175c24c4009819a38b42228c211a9a367c23b8c37005a00246888027090a1a843518c190db635f4059c0b31249040605f814e81af))) (q (ReplayFast.packedGroup 5 0x2c007800d086e24a4018802505ca00a2007c007000a002c497821f050211fc1798159024500361668469000e03dc6c480bf0dbe046430e82db002e218401289250cb2249a005cd93000b001400380010062009442e890f122e196449040058002001c208800505aa390c6e9800b1982247425585e5001209f400a800f001a156c00d8139176900360008005000e003472182eb09562474208800b05aa1794004826901f2374c01a809b011d00560008411001200544a4400f80020b34402800f1069006e00082cd10d2224c007c5c108c6003a00ac47b1b2d002e6e78005800e009400585bd002a002c00c821300020b344438465000a17fa00cc031000d0056000800b000e00c443b8015004a255200ac0011cc9002e0008007006218644b64007801600e4003800b1bae005445088ad1bae006c4538c6500d900560058039041a0064003800b1b2611a46eb805b00290066106800b000e375c4834015822a0b6c632811902022402007c3cd0bfd002e0008007001600dc6cf8c271b0e23cc22288e7184222e406b8b131191002e003800f05da30e40008e430016104407c85e5001224742558022801f083400a400b800230842228471184e245c2eb82e70ad61824377861f04121a64731885c800f001c007800b08d200e46c98019005a00740678042805b0b6c4bc8c650232235c46288b5017e11942de8060801f0834208800b1b2600e4007822d0bca175c003801d019e12ac03d892910e625645598068805321cc0768950800f002c00c8007003b11a423f8c3501560462007c00b08d200e46c9847f045a0b6c00e8c650142046400780e90066018c032820d08221794255807b0bae2f0c59c8be70876043406d82551791002e0008019005a002c4648029117235f410986eb109a1b6c6328d9511cd00a6000802d0016232472c8001184211c4005802d119231940a188e68017000401680191c86239c014884d001622e42ef84630b820a0404a400b800200b472188e7003203ac003800a805300040168e4311ce006401a8029017e373c45c82e5029d00b61068001045a104400a8e43095624746e785e501f20024011c4130206081a00ac0010029006601180390032233423d8143042623a46328850804700044798019841a006401c8d930bae016c23d895f0ad61824377861f04120f0443d897912ad00564a2800112f2005200cc20d000208b44b68e43123a03d413e8412802b2554025895c801b000407f400980021cc2003c0bf01ed00060038129002a008c0008019004e31940508979001a002401480bf01ee015c22f857480530124323401580460004018800112f2) (q (ReplayFast.packedGroup 3 0x17c08c84470a2500160028007800610c401340058062000416d848b0956247400180270c222e346888011015202b45888afd00b200ba001c00305b2001c02e80010006375c0038411003235346cf82f3184e0014222812519d201e400485e50c221952002c03d01a1000e0028039000e00940058005000600342af847b003e175c6d986eb0db6362421b802b10b10036001800b120e23f447f865910a5000e0028003000d002e00580390009002e006800b050e003c2de847b05c6175c6e2400f800e001423d81430bae36cc376864f04260054632848b001e21aa00ac0311129003e157869b08fe1972006c007000a) (ReplayFast.packedGroup 2 0x380050012000c007800080130014005800c800b0fe40084003806a390c1698005000603346cf829d004e020c07380210026044403b80088003000422740118006009a007c00500060a7c01d80cd004e088c6cf80a1010600bc010807102210036000894a800b0014005c0031c82009a004c0f10216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23004 : (runProg 6 (evenMask 217) (s23004,get4 s23004 0) p23004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h76 h78 h79 h80 h88 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5355 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R Z6232 u64 64),Z1193,Z1193⟩,⟨Z2156,Z7846,Z2156,Z2156⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u8 Z263 8),Z5469,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u60 Z1417 60),Z6580,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u79 Z2421 79) 109),Z3682⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5601,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1655 u80 80),(R Z6932 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2591 49),Z4276⟩,⟨⟨(R u24 Z995 24),(R (R Z5794 u103 103) u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z1873 45),(R Z7480 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2841,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5382 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R Z6312 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 Z2224 108),Z3339⟩,⟨⟨(R u8 Z362 8),Z5510,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u76 Z1456 76),Z6668,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u49 Z2494 49),Z3758⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z5645 u126 126),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1749,(R Z7169 u64 64),Z1749,Z1749⟩,Z2664,Z4328⟩,⟨⟨Z1018,Z5968,Z1018,Z1018⟩,⟨Z1963,Z7523,Z1963,Z1963⟩,Z2877,Z4576⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5410 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1348,Z6388,Z1348,Z1348⟩,(R u45 Z2299 45),Z3503⟩,⟨⟨(R Z483 u12 12),Z5533,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),Z6766,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2519 113),Z3816⟩,⟨⟨Z907,(R (R Z5685 u103 103) u126 126),Z907,Z907⟩,⟨Z1818,(R Z7408 u80 80),Z1818,Z1818⟩,Z2749,Z4376⟩,⟨⟨(R u93 Z1070 93),Z6060,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R Z7629 u64 64),Z2001,Z2001⟩,Z2965,(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5443,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,Z6504,Z1383,Z1383⟩,(R u45 Z2334 45),Z3619⟩,⟨⟨(R Z536 u12 12),(R Z5562 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z6815,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z3877⟩,⟨⟨Z967,Z5732,Z967,Z967⟩,⟨Z1850,(R Z7450 u80 80),Z1850,Z1850⟩,Z2787,(R Z4440 u103 103)⟩,⟨⟨Z1141,Z6148,Z1141,Z1141⟩,⟨(R u8 Z2050 8),(R Z7775 u64 64),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R (R Z3046 u124 124) u127 127),Z5328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z6252,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u108 Z2177 108),(R Z7852 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u78 Z290 78),Z5477,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u60 Z1428 60),Z6596,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R Z2459 u64 64),Z3691⟩,⟨⟨(R u76 Z605 76),Z5613,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6943 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2605 113),Z4286⟩,⟨⟨Z999,(R Z5818 u103 103),Z999,Z999⟩,⟨Z1930,(R (R Z7485 u64 64) u80 80),Z1930,Z1930⟩,(R u24 Z2847 24),Z4530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5386,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),(R Z6332 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u108 Z2269 108),Z3359⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z5515,(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨(R u29 Z1473 29),Z6684,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨(R u8 Z797 8),Z5656,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1763,Z7285,Z1763,Z1763⟩,(R Z2676 u124 124),Z4336⟩,⟨⟨Z1025,Z5992,Z1025,Z1025⟩,⟨Z1971,Z7541,Z1971,Z1971⟩,(R Z2889 u88 88),Z4602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5424,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1355,Z6408,Z1355,Z1355⟩,(R u109 Z2315 109),Z3547⟩,⟨⟨(R u78 Z491 78),Z5537,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1504 29),(R Z6785 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2524 49),Z3824⟩,⟨⟨Z926,(R Z5700 u126 126),Z926,Z926⟩,⟨Z1824,(R Z7415 u80 80),Z1824,Z1824⟩,Z2757,Z4386⟩,⟨⟨(R u93 Z1083 93),Z6080,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u8 Z2034 8),Z7730,(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R Z2996 u124 124),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5449,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,Z6524,Z1395,Z1395⟩,(R u109 (R u78 Z2359 78) 109),Z3635⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5570 u126 126),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1580 93),Z6840,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2557 113),Z3881⟩,⟨⟨Z979,(R Z5741 u126 126),Z979,Z979⟩,⟨Z1854,(R Z7458 u80 80),Z1854,Z1854⟩,Z2797,Z4454⟩,⟨⟨(R Z1145 u88 88),(R Z6168 u64 64),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2070,(R Z7795 u64 64),Z2070,Z2070⟩,(R (R Z3050 u124 124) u127 127),Z5333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5371 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z6272,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,Z2189,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z300,Z5488,Z300,Z300⟩,⟨Z1441,Z6616,Z1441,Z1441⟩,(R u108 Z2467 108),Z3716⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5623 u126 126),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7035 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),(R Z4306 u126 126)⟩,⟨⟨Z1003,(R Z5845 u126 126),Z1003,Z1003⟩,⟨Z1940,Z7490,Z1940,Z1940⟩,(R u24 Z2856 24),Z4538⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5393 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R Z6344 u80 80),Z1321,Z1321⟩,(R u108 (R u76 Z2275 76) 108),Z3488⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5523,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1485 93),(R Z6700 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2511 113),Z3767⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1787,(R (R Z7306 u64 64) u80 80),Z1787,Z1787⟩,(R Z2680 u124 124),Z4352⟩,⟨⟨Z1035,Z6012,Z1035,Z1035⟩,⟨Z1982,Z7552,Z1982,Z1982⟩,(R u113 Z2921 113),(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5429 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1359,Z6428,Z1359,Z1359⟩,(R u109 Z2320 109),Z3581⟩,⟨⟨(R u76 Z499 76),Z5546,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1527 93),Z6795,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2529 49),Z3860⟩,⟨⟨Z933,Z5718,Z933,Z933⟩,⟨Z1831,(R Z7435 u80 80),Z1831,Z1831⟩,Z2773,Z4402⟩,⟨⟨(R u24 Z1107 24),Z6096,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u8 Z2039 8),Z7743,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u63 (R u60 Z3000 60) 63),Z5314⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5456 u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1407,Z6540,Z1407,Z1407⟩,Z2382,Z3644⟩,⟨⟨(R u76 Z547 76),Z5577,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6858,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2576 49),Z3885⟩,⟨⟨Z986,Z5754,Z986,Z986⟩,⟨(R u108 Z1858 108),(R Z7464 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2820,Z4476⟩,⟨⟨(R u24 Z1154 24),Z6192,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7810,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u60 Z3061 60),(R Z5338 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z6292 u64 64),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,Z2209,Z3320⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5495,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u76 Z1447 76),(R Z6628 u64 64),(R u76 Z1447 76),(R u76 Z1447 76)⟩,Z2475,Z3737⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z5630 u103 103) u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1734,(R (R Z7081 u64 64) u80 80),Z1734,Z1734⟩,Z2628,Z4320⟩,⟨⟨(R u24 Z1007 24),Z5942,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1947,(R Z7500 u64 64),Z1947,Z1947⟩,Z2869,Z4556⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5401 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,Z6364,Z1330,Z1330⟩,(R u108 (R u76 Z2283 76) 108),Z3495⟩,⟨⟨(R u65 Z440 65),Z5527,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z6708 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨Z894,(R Z5678 u126 126),Z894,Z894⟩,⟨(R Z1813 u103 103),Z7395,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2736,(R Z4364 u126 126)⟩,⟨⟨Z1039,(R Z6028 u64 64),Z1039,Z1039⟩,⟨Z1994,Z7582,Z1994,Z1994⟩,Z2952,(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5436,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1370,Z6444,Z1370,Z1370⟩,Z2329,Z3613⟩,⟨⟨Z512,Z5554,Z512,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6805 u64 64),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2549 113),Z3873⟩,⟨⟨Z958,(R Z5725 u103 103),Z958,Z958⟩,⟨(R u108 Z1846 108),(R Z7441 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2783,Z4424⟩,⟨⟨Z1128,Z6128,Z1128,Z1128⟩,⟨(R u8 Z2045 8),Z7766,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u63 (R u60 Z3006 60) 63),Z5321⟩⟩,⟨⟨⟨Z218,Z5460,Z218,Z218⟩,⟨Z1411,Z6560,Z1411,Z1411⟩,(R u45 Z2393 45),Z3651⟩,⟨⟨(R u79 Z556 79),Z5591,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u24 Z1623 24),Z6876,(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u49 Z2587 49),Z4266⟩,⟨⟨Z991,(R Z5784 u126 126),Z991,Z991⟩,⟨(R u108 Z1862 108),(R Z7475 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2837 u103 103) u127 127),(R Z4508 u126 126)⟩,⟨⟨Z1186,Z6216,Z1186,Z1186⟩,⟨(R u45 Z2089 45),(R Z7817 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u109 (R u93 Z3151 93) 109),Z5347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1195 u88 88),(R Z6236 u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u44 44),(R Z7847 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u78 Z281 78),(R Z5471 u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u60 Z1420 60),Z6584,(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2435,Z3684⟩,⟨⟨(R u76 Z599 76),Z5602,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6933 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2602 113),Z4277⟩,⟨⟨(R u24 Z996 24),Z5796,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1886 45),(R Z7481 u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2843,(R Z4524 u103 103)⟩⟩,⟨⟨⟨Z35,Z5383,Z35,Z35⟩,⟨(R u93 Z1286 93),(R Z6316 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 Z2225 108),Z3351⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5512,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1461 u124 124),(R Z6672 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2495 49),Z3759⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5653,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1760,(R Z7199 u80 80),Z1760,Z1760⟩,Z2667,Z4330⟩,⟨⟨Z1019,Z5976,Z1019,Z1019⟩,⟨Z1966,Z7531,Z1966,Z1966⟩,Z2878,(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5418,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1349,Z6392,Z1349,Z1349⟩,(R (R u45 Z2312 45) u61 61),Z3505⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5534 u103 103),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6770,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2521 113),Z3818⟩,⟨⟨Z920,(R Z5691 u126 126),Z920,Z920⟩,⟨Z1819,(R Z7409 u80 80),Z1819,Z1819⟩,Z2750,Z4378⟩,⟨⟨(R u93 Z1076 93),Z6064,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z7630,Z2030,Z2030⟩,(R (R Z2993 u124 124) u126 126),Z4676⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5444,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z6512,Z1388,Z1388⟩,(R u45 Z2335 45),Z3620⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5564 u103 103) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6817 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2554 113),Z3878⟩,⟨⟨Z969,Z5733,Z969,Z969⟩,⟨Z1851,(R Z7451 u80 80),Z1851,Z1851⟩,(R u63 Z2789 63),Z4442⟩,⟨⟨(R Z1142 u88 88),Z6156,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2051,Z7789,Z2051,Z2051⟩,(R (R Z3047 u124 124) u127 127),Z5329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z6256,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R u108 Z2178 108),Z3310⟩,⟨⟨(R u78 Z291 78),(R Z5481 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u60 Z1431 60),(R Z6600 u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5617 u103 103),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6944 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z4288⟩,⟨⟨(R u24 Z1000 24),(R (R Z5821 u103 103) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1931,(R Z7486 u80 80),Z1931,Z1931⟩,(R u24 Z2850 24),Z4532⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5388 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,(R Z6336 u80 80),Z1304,Z1304⟩,(R u108 Z2270 108),Z3366⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5516,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1475 29),(R Z6688 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5657,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z7290,Z1765,Z1765⟩,Z2677,(R Z4338 u103 103)⟩,⟨⟨Z1029,Z5996,Z1029,Z1029⟩,⟨Z1972,Z7542,Z1972,Z1972⟩,(R Z2891 u88 88),Z4604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5425,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,Z6412,Z1356,Z1356⟩,(R u109 Z2316 109),Z3563⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5538,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1505 29),(R Z6791 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2525 49),Z3825⟩,⟨⟨Z930,Z5712,Z930,Z930⟩,⟨Z1825,(R Z7420 u80 80),Z1825,Z1825⟩,Z2763,(R Z4390 u103 103)⟩,⟨⟨Z1095,Z6084,Z1095,Z1095⟩,⟨Z2035,(R Z7731 u64 64),Z2035,Z2035⟩,(R Z2997 u126 126),(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5452 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,Z6528,Z1396,Z1396⟩,(R u109 Z2360 109),Z3639⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5572,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1581 93),(R Z6847 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2558 113),Z3882⟩,⟨⟨Z980,Z5743,Z980,Z980⟩,⟨(R u108 Z1855 108),(R Z7459 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u63 Z2807 63),(R Z4462 u126 126)⟩,⟨⟨Z1146,(R Z6176 u80 80),Z1146,Z1146⟩,⟨Z2073,Z7803,Z2073,Z2073⟩,(R Z3051 u127 127),Z5334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z6276,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,Z2203,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u8 Z310 8),Z5489,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u76 Z1442 76),Z6620,(R u76 Z1442 76),(R u76 Z1442 76)⟩,Z2469,Z3719⟩,⟨⟨(R u78 Z714 78),(R Z5625 u103 103),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7073 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),(R Z4308 u126 126)⟩,⟨⟨Z1004,Z5853,Z1004,Z1004⟩,⟨Z1941,Z7493,Z1941,Z1941⟩,(R u24 Z2859 24),(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5395 u103 103) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R (R Z6348 u64 64) u80 80),Z1322,Z1322⟩,(R u108 (R u76 Z2277 76) 108),Z3489⟩,⟨⟨(R u24 (R u8 Z373 8) 24),(R Z5524 u103 103),(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨(R u93 Z1486 93),Z6701,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,Z7312,Z1788,Z1788⟩,(R u49 Z2682 49),Z4354⟩,⟨⟨(R Z1036 u88 88),Z6016,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1983,Z7559,Z1983,Z1983⟩,(R u113 Z2928 113),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5432,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,Z6432,Z1360,Z1360⟩,(R u109 Z2323 109),Z3591⟩,⟨⟨(R u76 Z501 76),Z5547,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1528 93),Z6798,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨Z934,Z5719,Z934,Z934⟩,⟨Z1834,(R Z7436 u80 80),Z1834,Z1834⟩,Z2776,Z4406⟩,⟨⟨(R u24 Z1108 24),(R Z6100 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u8 Z2040 8),(R Z7747 u64 64),(R u8 Z2040 8),(R u8 Z2040 8)⟩,(R u60 Z3002 60),Z5315⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5457,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1408,Z6548,Z1408,Z1408⟩,(R u45 Z2383 45),Z3645⟩,⟨⟨(R u79 Z550 79),(R Z5579 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6860,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2577 49),Z3886⟩,⟨⟨Z988,Z5757,Z988,Z988⟩,⟨(R u108 Z1859 108),(R Z7465 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2834 u103 103) u127 127),Z4480⟩,⟨⟨(R u24 Z1155 24),Z6196,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7811 u64 64),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u60 Z3067 60),Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5377,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z6296 u80 80),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R Z2210 u44 44),Z3328⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5497 u126 126),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1450,Z6656,Z1450,Z1450⟩,(R u108 Z2478 108),Z3738⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5632,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1735,Z7087,Z1735,Z1735⟩,Z2651,Z4322⟩,⟨⟨(R u24 Z1008 24),Z5956,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1948,Z7514,Z1948,Z1948⟩,Z2871,(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1335,Z6368,Z1335,Z1335⟩,(R u108 (R u76 Z2286 76) 108),Z3496⟩,⟨⟨(R u65 Z446 65),Z5528,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z6712 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2516 113),Z3800⟩,⟨⟨Z904,(R Z5680 u103 103),Z904,Z904⟩,⟨(R Z1814 u103 103),(R Z7400 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2737,Z4370⟩,⟨⟨(R Z1040 u88 88),Z6036,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,(R Z7587 u64 64),Z1996,Z1996⟩,(R u60 Z2958 60),(R (R Z4644 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5437,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1374,(R Z6448 u64 64),Z1374,Z1374⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨Z528,Z5555,Z528,Z528⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6807,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2550 113),Z3874⟩,⟨⟨Z959,(R Z5726 u103 103),Z959,Z959⟩,⟨Z1847,(R Z7442 u80 80),Z1847,Z1847⟩,(R Z2784 u126 126),Z4426⟩,⟨⟨Z1138,Z6132,Z1138,Z1138⟩,⟨(R u8 Z2046 8),(R Z7767 u64 64),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u60 Z3009 60),Z5322⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5462 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,Z6564,Z1412,Z1412⟩,(R u63 (R u45 Z2394 45) 63),Z3675⟩,⟨⟨(R u79 Z557 79),Z5598,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1629 u64 64),Z6881,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2588 49),Z4268⟩,⟨⟨Z992,(R Z5789 u103 103),Z992,Z992⟩,⟨Z1863,(R Z7476 u80 80),Z1863,Z1863⟩,(R (R Z2838 u103 103) u127 127),Z4516⟩,⟨⟨Z1187,Z6220,Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z7835,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3179 u61 61) u64 64),(R Z5350 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5358,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1196 u88 88),Z6240,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2159 u44 44),(R Z7848 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u78 Z282 78),Z5474,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1424,Z6588,Z1424,Z1424⟩,(R (R Z2456 u44 44) u64 64),Z3686⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5603,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6935 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2603 113),Z4280⟩,⟨⟨Z997,(R Z5800 u126 126),Z997,Z997⟩,⟨(R u109 Z1906 109),(R (R Z7482 u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u24 Z2844 24),Z4526⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5384,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),(R Z6320 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2235,Z3352⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5513 u103 103),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1468 29),Z6676,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5654,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1761,(R Z7200 u80 80),Z1761,Z1761⟩,Z2673,Z4332⟩,⟨⟨Z1023,Z5980,Z1023,Z1023⟩,⟨Z1969,(R Z7538 u64 64),Z1969,Z1969⟩,Z2880,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5420,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1353,Z6396,Z1353,Z1353⟩,(R u109 Z2313 109),Z3506⟩,⟨⟨(R u76 Z488 76),Z5535,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),Z6776,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2522,Z3821⟩,⟨⟨Z923,Z5693,Z923,Z923⟩,⟨Z1821,(R (R Z7410 u64 64) u80 80),Z1821,Z1821⟩,Z2754,Z4382⟩,⟨⟨(R u93 Z1077 93),Z6068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,(R Z7631 u64 64),Z2032,Z2032⟩,(R (R Z2994 u124 124) u126 126),Z4694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5445,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1391,Z6516,Z1391,Z1391⟩,(R u45 Z2337 45),Z3632⟩,⟨⟨(R u76 Z541 76),Z5566,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6833,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2555 113),Z3879⟩,⟨⟨Z970,(R Z5736 u126 126),Z970,Z970⟩,⟨(R u108 Z1852 108),(R (R Z7452 u64 64) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u63 Z2795 63),Z4444⟩,⟨⟨(R Z1143 u88 88),Z6160,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,(R Z7790 u64 64),Z2067,Z2067⟩,(R (R Z3048 u124 124) u127 127),Z5330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5367,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z6260,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,Z2182,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R u78 Z293 78),(R Z5482 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1434 u12 12),Z6608,(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5618,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),Z4294⟩,⟨⟨(R u24 Z1001 24),(R Z5823 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1936,(R (R Z7487 u64 64) u80 80),Z1936,Z1936⟩,Z2852,Z4534⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5391 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R Z6340 u80 80),Z1307,Z1307⟩,(R u108 (R u76 Z2272 76) 108),Z3417⟩,⟨⟨(R u24 (R u8 Z370 8) 24),(R Z5519 u126 126),(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6692,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2509 113),Z3764⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5658,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R Z7291 u64 64),Z1770,Z1770⟩,(R Z2678 u124 124),Z4346⟩,⟨⟨Z1030,Z6000,Z1030,Z1030⟩,⟨Z1975,Z7543,Z1975,Z1975⟩,Z2893,Z4606⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,Z6416,Z1357,Z1357⟩,(R u109 Z2318 109),Z3566⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z5540 u126 126),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1507 29),(R (R Z6792 u64 64) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z3830⟩,⟨⟨Z931,Z5713,Z931,Z931⟩,⟨Z1828,(R Z7421 u80 80),Z1828,Z1828⟩,Z2764,(R Z4392 u103 103)⟩,⟨⟨(R u24 Z1096 24),Z6088,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u8 Z2037 8),Z7733,(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R (R Z2998 u124 124) u126 126),(R Z4716 u126 126)⟩⟩,⟨⟨⟨Z141,Z5454,Z141,Z141⟩,⟨Z1404,(R Z6532 u64 64),Z1404,Z1404⟩,(R u109 (R u78 Z2362 78) 109),Z3641⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5573,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6848,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,Z2574,Z3883⟩,⟨⟨Z983,(R Z5745 u126 126),Z983,Z983⟩,⟨Z1856,(R (R Z7460 u64 64) u80 80),Z1856,Z1856⟩,Z2810,(R Z4464 u126 126)⟩,⟨⟨(R Z1147 u88 88),Z6180,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2077 u103 103),(R Z7807 u64 64),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u60 Z3054 60),Z5335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5374 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z6280,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,Z2204,Z3318⟩,⟨⟨(R u79 Z340 79),(R Z5492 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1444,Z6624,Z1444,Z1444⟩,(R u108 Z2472 108),Z3733⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z5626 u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1723,(R Z7078 u80 80),Z1723,Z1723⟩,(R u113 Z2617 113),Z4314⟩,⟨⟨Z1005,(R Z5864 u126 126),Z1005,Z1005⟩,⟨Z1942,Z7495,Z1942,Z1942⟩,Z2867,(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5398,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,Z6352,Z1323,Z1323⟩,(R u108 Z2279 108),Z3491⟩,⟨⟨(R u1 Z408 1),Z5525,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z6704,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5673,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z7323,Z1789,Z1789⟩,(R u113 Z2708 113),Z4356⟩,⟨⟨(R Z1037 u88 88),Z6020,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1984,Z7564,Z1984,Z1984⟩,(R u113 Z2933 113),(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5433,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1368,Z6436,Z1368,Z1368⟩,(R u109 Z2325 109),Z3594⟩,⟨⟨(R u78 Z502 78),(R Z5551 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6800,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u49 Z2531 49),Z3866⟩,⟨⟨Z936,Z5720,Z936,Z936⟩,⟨Z1837,(R Z7438 u80 80),Z1837,Z1837⟩,(R Z2781 u126 126),Z4408⟩,⟨⟨(R u24 Z1111 24),Z6116,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2041,(R Z7758 u64 64),Z2041,Z2041⟩,(R u63 (R u60 Z3004 60) 63),Z5316⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5458,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1409,Z6552,Z1409,Z1409⟩,(R u45 Z2384 45),Z3647⟩,⟨⟨(R u79 Z551 79),Z5587,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,(R Z6862 u64 64),Z1606,Z1606⟩,(R u49 Z2578 49),Z4254⟩,⟨⟨Z989,(R Z5764 u103 103),Z989,Z989⟩,⟨Z1860,(R Z7466 u80 80),Z1860,Z1860⟩,(R Z2835 u127 127),Z4492⟩,⟨⟨(R u24 Z1158 24),Z6204,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7815,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z5343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1223 24),(R Z6300 u80 80),(R u24 Z1223 24),(R u24 Z1223 24)⟩,(R Z2212 u44 44),Z3333⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5499,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u76 Z1451 76),Z6660,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u49 Z2490 49),Z3739⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5633,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1736,(R Z7106 u64 64),Z1736,Z1736⟩,Z2660,Z4324⟩,⟨⟨Z1009,Z5960,Z1009,Z1009⟩,⟨Z1950,Z7516,Z1950,Z1950⟩,Z2872,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1344,Z6380,Z1344,Z1344⟩,(R (R u108 Z2289 108) u124 124),Z3498⟩,⟨⟨(R Z455 u77 77),(R Z5530 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1493 93),(R Z6716 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2517 113),Z3811⟩,⟨⟨Z905,(R Z5681 u103 103),Z905,Z905⟩,⟨Z1815,(R Z7403 u80 80),Z1815,Z1815⟩,Z2742,Z4374⟩,⟨⟨(R Z1041 u88 88),Z6048,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1998,(R Z7611 u64 64),Z1998,Z1998⟩,(R u60 Z2959 60),Z4656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5438,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1377,Z6496,Z1377,Z1377⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z5557 u126 126),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1553,Z6809,Z1553,Z1553⟩,(R u113 Z2551 113),Z3875⟩,⟨⟨Z960,(R Z5727 u103 103),Z960,Z960⟩,⟨Z1848,(R (R Z7443 u64 64) u80 80),Z1848,Z1848⟩,(R Z2785 u126 126),Z4428⟩,⟨⟨Z1139,Z6136,Z1139,Z1139⟩,⟨Z2047,Z7770,Z2047,Z2047⟩,(R u63 Z3012 63),Z5323⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5464,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1413,(R Z6568 u64 64),Z1413,Z1413⟩,(R u63 (R u45 Z2396 45) 63),Z3677⟩,⟨⟨Z558,Z5599,Z558,Z558⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6882 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2589 49),Z4270⟩,⟨⟨Z993,(R Z5790 u103 103),Z993,Z993⟩,⟨(R u108 Z1864 108),(R Z7477 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R Z2839 u103 103) u127 127),Z4518⟩,⟨⟨Z1191,Z6224,Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z7841 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3180 u61 61) u64 64),Z5353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),Z6244,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2176 108),Z7849,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z283,Z5476,Z283,Z283⟩,⟨(R u60 Z1426 60),Z6592,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5606 u126 126),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6938 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2604 113),(R Z4281 u103 103)⟩,⟨⟨Z998,Z5802,Z998,Z998⟩,⟨Z1924,(R Z7484 u80 80),Z1924,Z1924⟩,Z2846,Z4528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),(R Z6328 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2241,Z3357⟩,⟨⟨(R u8 Z366 8),Z5514,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1471 29),Z6680,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5655 u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1762,Z7207,Z1762,Z1762⟩,(R Z2675 u124 124),Z4334⟩,⟨⟨Z1024,Z5988,Z1024,Z1024⟩,⟨Z1970,Z7540,Z1970,Z1970⟩,Z2883,Z4596⟩⟩,⟨⟨⟨Z88,Z5421,Z88,Z88⟩,⟨Z1354,(R Z6400 u64 64),Z1354,Z1354⟩,(R u109 Z2314 109),Z3545⟩,⟨⟨(R u76 Z489 76),Z5536,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),(R Z6782 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2523 49),Z3823⟩,⟨⟨Z924,Z5694,Z924,Z924⟩,⟨Z1822,(R Z7412 u80 80),Z1822,Z1822⟩,Z2755,Z4384⟩,⟨⟨(R u93 Z1082 93),Z6072,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2033,Z7725,Z2033,Z2033⟩,(R (R Z2995 u124 124) u126 126),Z4696⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,Z6520,Z1394,Z1394⟩,(R u109 Z2357 109),Z3633⟩,⟨⟨(R u76 Z542 76),Z5567,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6838 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨Z972,Z5738,Z972,Z972⟩,⟨(R u108 Z1853 108),(R Z7453 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u63 Z2796 63),Z4452⟩,⟨⟨(R Z1144 u88 88),Z6164,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2068,Z7794,Z2068,Z2068⟩,(R Z3049 u124 124),(R Z5332 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z6264,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,Z2187,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z296 u72 72),(R Z5483 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1440,Z6612,Z1440,Z1440⟩,(R u108 Z2466 108),Z3710⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5620,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7029,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),Z4296⟩,⟨⟨(R u24 Z1002 24),Z5843,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1937,(R (R Z7488 u64 64) u80 80),Z1937,Z1937⟩,(R u24 Z2853 24),Z4536⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5392 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1310,(R Z6341 u80 80),Z1310,Z1310⟩,(R u108 Z2273 108),Z3427⟩,⟨⟨(R u8 Z371 8),Z5521,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u93 Z1484 93),Z6696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2510 113),Z3765⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5661 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1786,(R Z7305 u80 80),Z1786,Z1786⟩,(R Z2679 u124 124),Z4350⟩,⟨⟨Z1031,Z6008,Z1031,Z1031⟩,⟨Z1978,Z7544,Z1978,Z1978⟩,(R u49 Z2895 49),Z4608⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5427,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z6420,Z1358,Z1358⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z5543 u103 103),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1509 29),Z6793,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2528 49),Z3854⟩,⟨⟨Z932,(R Z5717 u103 103),Z932,Z932⟩,⟨Z1830,(R (R Z7422 u64 64) u80 80),Z1830,Z1830⟩,Z2772,Z4394⟩,⟨⟨(R u24 Z1106 24),Z6092,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2038,Z7742,Z2038,Z2038⟩,Z2999,Z5313⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5455,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1406,Z6536,Z1406,Z1406⟩,(R u109 (R u78 Z2364 78) 109),Z3642⟩,⟨⟨(R u76 Z546 76),(R Z5575 u126 126),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),Z6857,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2575,Z3884⟩,⟨⟨Z985,(R Z5753 u103 103),Z985,Z985⟩,⟨Z1857,(R Z7463 u80 80),Z1857,Z1857⟩,Z2817,Z4472⟩,⟨⟨Z1148,Z6184,Z1148,Z1148⟩,⟨(R (R Z2078 u72 72) u103 103),Z7808,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u60 Z3056 60),Z5336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z6288,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,Z2207,Z3319⟩,⟨⟨(R u79 Z343 79),Z5494,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1445 76),(R Z6625 u64 64),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u108 Z2473 108),Z3735⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5627 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1733,(R Z7080 u80 80),Z1733,Z1733⟩,Z2626,Z4318⟩,⟨⟨(R u24 Z1006 24),Z5902,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1943,Z7498,Z1943,Z1943⟩,Z2868,Z4554⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5399,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,Z6360,Z1327,Z1327⟩,(R u108 (R u76 Z2281 76) 108),Z3493⟩,⟨⟨(R u65 Z434 65),Z5526,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z6705 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2514 113),Z3794⟩,⟨⟨Z883,Z5674,Z883,Z883⟩,⟨Z1791,Z7390,Z1791,Z1791⟩,Z2734,(R Z4362 u126 126)⟩,⟨⟨(R Z1038 u88 88),Z6024,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1989,(R Z7565 u64 64),Z1989,Z1989⟩,Z2946,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5434,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,Z6440,Z1369,Z1369⟩,(R u109 (R Z2328 u77 77) 109),Z3596⟩,⟨⟨(R u78 Z504 78),Z5552,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1531 93),Z6803,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2532 49),Z3868⟩,⟨⟨Z957,(R Z5723 u126 126),Z957,Z957⟩,⟨Z1845,(R Z7439 u80 80),Z1845,Z1845⟩,(R Z2782 u126 126),(R Z4414 u126 126)⟩,⟨⟨Z1114,Z6120,Z1114,Z1114⟩,⟨(R u8 Z2043 8),Z7761,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u63 (R u60 Z3005 60) 63),Z5317⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5459,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1410,Z6556,Z1410,Z1410⟩,(R u63 (R u45 Z2385 45) 63),Z3649⟩,⟨⟨(R u79 Z555 79),Z5588,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u24 Z1620 24),(R Z6873 u64 64),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u49 Z2579 49),Z4258⟩,⟨⟨(R u24 Z990 24),(R Z5772 u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u108 Z1861 108),(R (R Z7467 u64 64) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2836 u103 103),Z4496⟩,⟨⟨Z1167,Z6212,Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z7816 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109),Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5380 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R Z6308 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 Z2223 108),Z3335⟩,⟨⟨(R u24 (R u8 Z361 8) 24),(R Z5501 u126 126),(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨(R u76 Z1453 76),Z6664,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u49 Z2491 49),Z3756⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z5636 u126 126),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1737,Z7165,Z1737,Z1737⟩,Z2661,Z4326⟩,⟨⟨Z1017,Z5964,Z1017,Z1017⟩,⟨Z1962,(R Z7521 u64 64),Z1962,Z1962⟩,Z2874,Z4568⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5406 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1347,Z6384,Z1347,Z1347⟩,(R u45 Z2297 45),Z3500⟩,⟨⟨Z459,Z5532,Z459,Z459⟩,⟨(R u93 Z1495 93),Z6723,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2518 113),Z3813⟩,⟨⟨Z906,(R Z5682 u103 103),Z906,Z906⟩,⟨(R Z1817 u103 103),(R Z7406 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2748,Z4375⟩,⟨⟨(R u29 Z1044 29),Z6052,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1999,Z7625,Z1999,Z1999⟩,(R u60 Z2962 60),(R Z4666 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5441 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1380,Z6500,Z1380,Z1380⟩,(R u45 Z2332 45),Z3618⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z5559 u103 103),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1554 29),Z6812,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z3876⟩,⟨⟨Z962,(R (R Z5730 u103 103) u126 126),Z962,Z962⟩,⟨(R u108 Z1849 108),(R Z7445 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2786 u126 126),Z4436⟩,⟨⟨Z1140,Z6140,Z1140,Z1140⟩,⟨(R u8 Z2048 8),Z7771,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u63 Z3018 63),Z5327⟩⟩,⟨⟨⟨Z247,(R Z5465 u103 103),Z247,Z247⟩,⟨Z1414,Z6572,Z1414,Z1414⟩,(R u109 (R u79 Z2412 79) 109),Z3680⟩,⟨⟨(R u76 Z593 76),(R Z5600 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1654 u88 88),(R Z6883 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2590 49),Z4273⟩,⟨⟨(R u24 Z994 24),(R Z5792 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1867,(R (R Z7478 u64 64) u80 80),Z1867,Z1867⟩,Z2840,Z4520⟩,⟨⟨Z1192,Z6228,Z1192,Z1192⟩,⟨Z2136,Z7844,Z2136,Z2136⟩,(R (R Z3181 u61 61) u64 64),Z5354⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23004 ok23004)
