import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s28094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 352291) (lf 7379409283991684235292) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 8265105225299742343240) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 1044949469739221024) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 774706001822973982) (lf 10268778629) (lf 10268778629)) (node (lf 11745452171) (lf 6641602572536254922782) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 828752501791981604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407344877742) (lf 7674737355146901635140) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5570207763) (lf 963870381587324982) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 8265105207707556298792) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754050555918) (lf 1062924286098145288) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 25636487230)) (node (node (lf 18143619768341) (lf 7526983234382605828120) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543159) (lf 123156980039726) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 140747018076174) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 7527046286976412385308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 747682759421771784) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 1134993975838007326) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611234445) (lf 7527082316872943042590) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 1130534359494672422) (lf 128106595147973) (lf 128106595147973)) (node (lf 13724936101522781798452) (lf 135253218738246) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931263069331460) (lf 1135012667535679552) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 9297969755648862617644) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 8560117987306438590472) (lf 1990867) (lf 1990867)) (lf 3449251)) (node (node (lf 828746454143238280) (lf 7084324427007554584600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 7896107282434980642868) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832738461) (lf 9076870019049658892302) (lf 14832738461) (lf 14832738461)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 1008895936929988632) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 7896017197248293535772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568160) (lf 85221680873486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1153051257985663012) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758603405) (lf 918828887084392492) (lf 13758603405) (lf 13758603405)) (node (lf 11142328850567594852366) (lf 8265060166213724373022) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 140754334302278) (lf 1679437) (lf 1679437)) (node (lf 135805995245751) (lf 135255500439656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925125) (lf 1135019269370642508) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508503) (lf 9298077842039919706156) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 8781713103371979554824) (lf 65426781003799) (lf 65426781003799)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 7896017195049270280216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516147) (lf 7896071254737473241142) (lf 516147) (lf 516147)) (node (lf 1153045214564942032) (lf 1153051257046138902) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277139))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 11208302727) (lf 11208302727)) (node (lf 12416524455) (lf 8265042150715703230492) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 90170355646496) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 1153052357631524902) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 1008913530592428078) (lf 10671480967) (lf 10671480967)) (node (lf 1417385) (lf 7084360464600666636328) (lf 1417385) (lf 1417385)) (node (lf 130306960629957) (lf 140753326931995) (lf 130306960629957) (lf 130306960629957)) (lf 2056427)) (node (node (lf 100615582834823) (lf 6420169582758764707864) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 7896071250339426730030) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 114358605185036) (lf 761883) (lf 761883)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 7896107267041817853976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 7896107289032050409536) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 1044936275599491104) (lf 1990851) (lf 1990851)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 86871887822876) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 9298167929425630068808) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 16375513120) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 864780749256523806) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 7895981169550786134046) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 11007123492) (lf 1646665) (lf 1646665)) (node (lf 16577896691) (lf 8560226106682844512324) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 1135007169977540662) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 138549740404776) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 90169080578056) (lf 6510223437) (lf 6510223437)) (lf 17249042624)) (node (node (lf 31338296188951) (lf 9297870665461944008728) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953542185) (lf 7379517383576880857140) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 8560117990604973473806) (lf 6510321693) (lf 6510321693)) (lf 3473719))) (node (node (node (lf 2483101701) (lf 734173610880778264) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 516143) (lf 1044920334828765192) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 101166076067876) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 1008898686447255592) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992653) (lf 100066161770526) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 1130533261190987832) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980549861) (lf 8781713137456840015942) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 13423108168) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 7379562415175108132908) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400389) (lf 7674737322161552801800) (lf 16443400389) (lf 16443400389)) (lf 3383707)) (node (node (lf 101165338624136) (lf 9297933715856727310360) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288703129) (lf 7896125296833490157620) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 101165002326036) (lf 14967038111) (lf 14967038111)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 7379517370382741323804) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575609) (lf 1044920335231418382) (lf 12953575609) (lf 12953575609)) (node (lf 1941613) (lf 8560118003799113007142) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 1008900880973979692) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 117658348077086) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 15570526312) (lf 59928551661581) (lf 59928551661581)) (node (lf 135805928128694) (lf 135255903092846) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 17044108140551) (lf 1135024762163740739) (lf 17044108140551) (lf 17044108140551)) (node (lf 93694038668630720082395158) (lf 9298167914032467279916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1540295949585793046) (lf 7674485122781442850828) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3440925)) (node (node (lf 990895282651873428) (lf 7084369463003828371480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417819) (lf 7896107283534492270646) (lf 417819) (lf 417819)) (node (lf 1892581) (lf 1044925280483049504) (lf 1892581) (lf 1892581)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 918823944650850332) (lf 13355835527) (lf 13355835527)) (node (lf 11342749833) (lf 8265060165114212745244) (lf 11342749833) (lf 11342749833)) (node (lf 11953940559313576148996) (lf 138001863180320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135037413527748780) (lf 114361557975096) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9597722761) (lf 864790088998453300) (lf 9597722761) (lf 9597722761)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 630578716770140168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436585126035516)) (node (node (lf 118208171532435) (lf 7379400274593406222360) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 7527172397661583638574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 17181016076) (lf 1810635) (lf 1810635)) (lf 3162407)) (node (node (lf 35736342749209) (lf 7896125281440327368728) (lf 35736342749209) (lf 35736342749209)) (node (lf 2056347) (lf 7896125303430559924288) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 936856480001851424) (lf 7047258181) (lf 7047258181)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 7379454319987958022172) (lf 29140078338053) (lf 29140078338053)) (node (lf 12684992669) (lf 123158993305676) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 140753058463776) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885787659) (lf 918821190502998046) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 6715398556030482104350) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 828753601303609382) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224480056519836713138) (lf 135253084520516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 963875879145439267) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 6789149491433807593480) (lf 123709085556937) (lf 123709085556937)) (lf 141304157438144)) (node (node (lf 31337759285257) (lf 7084306412609045069848) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 100067638165556) (lf 3825639465) (lf 3825639465)) (node (lf 1843421) (lf 129751902421006) (lf 1843421) (lf 1843421)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 783709901133471768) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 7379481341585722294300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 1130481581190922252) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 1153022670682914852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537246859) (lf 783720904101576748) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 8265006123018195828766) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 13154607172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135041812513980596) (lf 129756331606096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339658901) (lf 963882476215304259) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 105564659515436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184259268) (lf 8560226073697495678984) (lf 134155184259268) (lf 134155184259268)) (lf 3326217)) (node (node (lf 1286299) (lf 7527055291976643887128) (lf 1286299) (lf 1286299)) (node (lf 864792845495992472) (lf 8265105214304626065460) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401323032608) (lf 10066591766) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 734173611149213724) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 9297978754052024352796) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 85222217744406) (lf 17248559289) (lf 17248559289)) (node (lf 68726792233005) (lf 127554489745446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080497675) (lf 1135001672419401772) (lf 2080497675) (lf 2080497675)) (node (lf 16040583343) (lf 6641602578033813061672) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947084) (lf 16846323828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913337) (lf 8781713156148537688168) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 98967723868206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 9076437672385918910476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3359007)) (node (node (lf 18144022421519) (lf 100065759117336) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548459) (lf 112162400469046) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 936839987327189024) (lf 1876131) (lf 1876131)) (lf 3539287))) (node (node (node (lf 1122313) (lf 1008895937198424092) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 117658213859356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15369609413) (lf 127553751547936) (lf 15369609413) (lf 15369609413)) (node (lf 909415) (lf 134152767569976) (lf 909415) (lf 909415))) (node (node (lf 14026924169) (lf 1008913530995081268) (lf 14026924169) (lf 14026924169)) (node (lf 7717937171) (lf 105564391079976) (lf 7717937171) (lf 7717937171)) (node (lf 7449747527) (lf 82472499068936) (lf 7449747527) (lf 7449747527)) (lf 141304224653533)) (node (node (lf 118209782210711) (lf 85772107743256) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 9298059828740921819182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1153052355886694412) (lf 1827019) (lf 1827019)) (lf 3424553)) (node (node (lf 53328528777241) (lf 9298122867041077215256) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 140750642249760) (lf 7852564517) (lf 7852564517)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 6641602571436743295004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 9298167937122211463254) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 1108016358136594464) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 1008913529518686238) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 7895990176750040891422) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 11141341222) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727329415221) (lf 8560226107782356140102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 12885426211) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025331) (lf 7527082324569524437036) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 8707610875103090622472) (lf 123159329734856) (lf 123159329734856)) (lf 3260675)) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 7896071253637961613364) (lf 4362543129) (lf 4362543129)) (node (lf 1810637) (lf 8781695092272004923406) (lf 1810637) (lf 1810637)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 918823944382414872) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 9297942725255005323292) (lf 127005875364007) (lf 127005875364007)) (node (lf 864796144030826654) (lf 1071941932861472780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1049465172316979368) (lf 130852890460196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537246853) (lf 864785697394393132) (lf 10537246853) (lf 10537246853)) (node (lf 61026049777679) (lf 8265042151815214858270) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1044943975603830854) (lf 15772262603) (lf 15772262603)) (node (lf 974935) (lf 8781713142954398154832) (lf 974935) (lf 974935))) (node (node (lf 12147957909) (lf 13691543628) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796967) (lf 9298059827641410191404) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269451923604) (lf 17180983304) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3195157)) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 9298167918430513791028) (lf 516157) (lf 516157)) (node (lf 141302345490641) (lf 91269531746326) (lf 141302345490641) (lf 141302345490641)) (lf 3490125))) (node (node (node (lf 2617434119) (lf 774708756574732316) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999369) (lf 8265006121918684200988) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 16845553686) (lf 614467) (lf 614467)) (node (lf 139104127590605) (lf 1153049059096592422) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 864786790463569966) (lf 3154239495) (lf 3154239495)) (node (lf 1433773) (lf 7895990182247599030312) (lf 1433773) (lf 1433773)) (node (lf 130305886871749) (lf 1071984265065775208) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716105719864) (lf 1153052362329145452) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505339063) (lf 100067235512366) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 1044912086343483404) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522847)) (node (node (lf 855771350710796430) (lf 7896071238244798824472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 9298122883533751631926) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 140748628738080) (lf 1892515) (lf 1892515)) (lf 3490139))) (node (node (node (lf 79791760605869319544422404) (lf 10469531676) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7181017131) (lf 7084306415907579953182) (lf 7181017131) (lf 7181017131)) (node (lf 5839069255) (lf 17181138976) (lf 5839069255) (lf 5839069255)) (node (lf 131407344877742) (lf 9076870042139403075640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1712269) (lf 864791188308672547) (lf 1712269) (lf 1712269)) (node (lf 12282388627) (lf 9298059825442386935848) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 882780298318970888) (lf 7449665551) (lf 7449665551)) (lf 9335178535360133824700)) (node (node (lf 7896026202252887867526) (lf 6420178589958019465240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 9298077843139431333934) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 936826793187606542) (lf 2056403) (lf 2056403)) (lf 3359023)) (node (node (lf 10625756967207516225560) (lf 6346391615862070296604) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4094074909) (lf 138551351017536) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 1062958370958917664) (lf 15638241477) (lf 15638241477)) (lf 3252619))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 7526983236581629083676) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 1071971067906097184) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 783715955963707422) (lf 13490004101) (lf 13490004101)) (node (lf 15772016811) (lf 7084324430306089467934) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 1130504672546062372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852679219) (lf 108864805060676) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 117659019165736) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504262753647902734) (lf 1071931485487104008) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 210014640652350)) (node (node (lf 13745439023113) (lf 7895918115857467949080) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 9298167915131978907694) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 90169483231246) (lf 1810525) (lf 1810525)) (lf 3359031))) (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 7895981168451274506268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 1130512367248523272) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 8560036937906308562980) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 774711505823563816) (lf 42333143932939) (lf 42333143932939)) (node (lf 12684992677) (lf 98966650126366) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 12349300792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980549875) (lf 17181491270) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 963880277192015907) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 7084369473998944649260) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 8781478916191355863048) (lf 1728659) (lf 1728659)) (lf 3482023)) (node (node (lf 84122707067016) (lf 7527046284777389129752) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719513) (lf 8265042163909842763828) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 82473304375316) (lf 16980353181) (lf 16980353181)) (lf 3506497))) (node (node (node (lf 13221601413) (lf 1008889885857701912) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702560) (lf 738675560569667598) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906726091) (lf 9076870031144286797860) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734477) (lf 963864889196724268) (lf 13758734477) (lf 13758734477)) (node (lf 11142328850567594819598) (lf 112160789856286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 16846028880) (lf 59928820162629) (lf 59928820162629)) (node (lf 135805189939383) (lf 130857722298476) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6641530511650192507012) (lf 14362001443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 117659287601196) (lf 30239992635415) (lf 30239992635415)) (node (lf 1540295949585891398) (lf 1153051256106614792) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3522841)) (node (node (lf 85837127663780156267462668) (lf 8264952076524132401176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 8265006136212335362102) (lf 516139) (lf 516139)) (node (lf 140752589668560) (lf 1153052356557783062) (lf 140752589668560) (lf 140752589668560)) (lf 3293523))) (node (node (node (lf 13355786375) (lf 864776894858919964) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 109961632350236) (lf 11342766217) (lf 11342766217)) (node (lf 1728707) (lf 91269867290656) (lf 1728707) (lf 1728707)) (node (lf 1067481769849749676) (lf 7674737348549831868472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 11677319203) (lf 11745222791) (lf 11745222791)) (node (lf 1581229) (lf 8264952085320225423400) (lf 1581229) (lf 1581229)) (node (lf 130305886822541) (lf 1108016358136594459) (lf 130305886822541) (lf 130305886822541)) (lf 2072701)) (node (node (lf 118207768879239) (lf 6641530511643681980440) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 8265006131814288850990) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558296054108602394) (lf 8781587004781436207116) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3227941)) (node (node (lf 18144022470681) (lf 8265042148516679974936) (lf 18144022470681) (lf 18144022470681)) (node (lf 2056371) (lf 8265042170506912530496) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1071957873766367264) (lf 1990819) (lf 1990819)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 9297870667660967264284) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 138551887888456) (lf 12685058221) (lf 12685058221)) (node (lf 7449944167) (lf 16509747232) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490266249) (lf 864777994370547742) (lf 13490266249) (lf 13490266249)) (node (lf 59926403964965) (lf 8264916051025648255006) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 16845668388) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443662547) (lf 127556503011396) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 918839888039215168) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 6641611587432091074604) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 8560027915313891016712) (lf 6510223433) (lf 6510223433)) (lf 141304157438144)) (node (node (lf 31337759301641) (lf 6346436649659320827928) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 7527091336166825705524) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 1153022669206519822) (lf 8389369933) (lf 8389369933)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 711652308504789016) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 6641611578635998052380) (lf 56628003282983) (lf 56628003282983)) (node (lf 516127) (lf 1130534357481406472) (lf 516127) (lf 516127)) (node (lf 9076870068535266164902) (lf 8560118002699601379364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474035109892) (lf 11275624488) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15906349229) (lf 7379562407478526738462) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 1130534360702631992) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104664461493) (lf 9076870049835984470086) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312403) (lf 13423370312) (lf 10537312403) (lf 10537312403)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14161584277) (lf 108860778528776) (lf 14161584277) (lf 14161584277)) (lf 3178761)) (node (node (lf 237595) (lf 6641611576436974796824) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 8265060178308352278580) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 127553281785876) (lf 1843297) (lf 1843297)) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 13087473688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 7527091322972686172188) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559295) (lf 140754333843470) (lf 17248559295) (lf 17248559295)) (node (lf 68726792478765) (lf 8781478932684030279718) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980775231620) (lf 1008913530458210348) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745419407) (lf 9298122870339612098590) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947140) (lf 16846225512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1112522164304265398) (lf 17181818990) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650343447) (lf 15033172003) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 138550008840236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 78074720927756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473693)) (node (node (lf 990895282651873420) (lf 7527091320773662916632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 8265042165009354391606) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 1071946878649925664) (lf 1925349) (lf 1925349)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 918841536836894748) (lf 11208417415) (lf 11208417415)) (node (lf 15637749925) (lf 112160655638556) (lf 15637749925) (lf 15637749925)) (node (lf 13758963909) (lf 108862053597216) (lf 13758963909) (lf 13758963909)) (node (lf 1957999) (lf 1153035866164822072) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 918833285130903604) (lf 1171597) (lf 1171597)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 8559919828922833928200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14020088509751603462204)) (node (node (lf 118209782145171) (lf 7526974227183351070744) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7896107279136445759534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 8707908114877520871436) (lf 2056413) (lf 2056413)) (lf 3211559)) (node (node (lf 53328528793625) (lf 112160387203096) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227824150015983770) (lf 8265060184905422045248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 13153894432) (lf 7047258149) (lf 7047258149)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 7895963154052764991516) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 9298167931624653324364) (lf 16980091053) (lf 16980091053)) (node (lf 7449927719) (lf 1071986461069115424) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 963859941058854942) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 7084333437505344225310) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007157) (lf 17181474884) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 963875879145463872) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 7674593206973476683784) (lf 14027432137) (lf 14027432137)) (lf 3162371)) (node (node (lf 31338296188937) (lf 7527028270378879615000) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 9297978767246163886132) (lf 3825639449) (lf 3825639449)) (node (lf 15101305037) (lf 130851414065166) (lf 15101305037) (lf 15101305037)) (lf 3440955))) (node (node (node (lf 2483200005) (lf 819738699561877528) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 7527055294175667142684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 85221546655756) (lf 12819292335) (lf 12819292335)) (node (lf 128108541542600) (lf 108862657576996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988683) (lf 783720897659125804) (lf 11610988683) (lf 11610988683)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 16845930564) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023543) (lf 130855843250256) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 1008918477656555596) (lf 10537345173) (lf 10537345173)) (node (lf 9002857884217955877012) (lf 7896107278036934131756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960373522580) (lf 127552476479496) (lf 120960373522580) (lf 120960373522580)) (lf 3244301)) (node (node (lf 1302683) (lf 7895990173451506008088) (lf 1302683) (lf 1302683)) (node (lf 833265998702641304) (lf 117659824472116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556802080) (lf 1071939182068498454) (lf 193520556802080) (lf 193520556802080)) (lf 3375437))) (node (node (node (lf 4764803079) (lf 711654507528044572) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 7379562406379015110684) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 747682760361295894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127639757) (lf 134151559610406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154239499) (lf 1135014320024813612) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 16846340214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986815033) (lf 1153051262549065832) (lf 7986815033) (lf 7986815033))) (node (node (lf 84023517546404981246148614) (lf 1135030259721961539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 7084369475098456277038) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 1152999579327774732) (lf 999917328870719638) (lf 999917328870719638)) (lf 3408159)) (node (node (lf 10551816850933027127318) (lf 9297978751853001097240) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1548443) (lf 9298077847537477845046) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 11140382752) (lf 1925351) (lf 1925351)) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 1008892084880957468) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 9298122869240100470812) (lf 1400875) (lf 1400875)) (node (lf 13758931077) (lf 130849265942555) (lf 13758931077) (lf 13758931077)) (node (lf 7449927727) (lf 135252279214136) (lf 7449927727) (lf 7449927727))) (node (node (lf 1712271) (lf 12080930868) (lf 1712271) (lf 1712271)) (node (lf 12282405043) (lf 7896107275837910876200) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 738665108095631368) (lf 5436399631) (lf 5436399631)) (lf 9445872513900345131196)) (node (node (lf 6715326495144419672198) (lf 9297861658262689251352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 7896125293534955274286) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 738668406630514702) (lf 2056415) (lf 2056415)) (lf 3457321)) (node (node (lf 53330676293661) (lf 123155503644696) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575901) (lf 9298122889031309770816) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 936857579513495584) (lf 6778560549) (lf 6778560549)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 138552827412566) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 140753461166112) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 8264925058224903012382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 16845684774) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389566517) (lf 127556637229126) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182728842672787832836) (lf 12886237248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 7896017206044386557996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1153012773199069192) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 101715094462613) (lf 6420241640352802766872) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825541145) (lf 8265006135112823734324) (lf 3825541145) (lf 3825541145)) (node (lf 2072797) (lf 1153049057485979662) (lf 2072797) (lf 2072797)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 918817891968114712) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 7084360458003596869660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 1130534357749841932) (lf 1581121) (lf 1581121)) (node (lf 128108541313192) (lf 135250937036836) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11610988677) (lf 864785690951942188) (lf 11610988677) (lf 11610988677)) (node (lf 11142112669538808283150) (lf 109961766567966) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 1130531063107223622) (lf 13758980235) (lf 13758980235)) (node (lf 974903) (lf 129757942218856) (lf 974903) (lf 974903))) (node (node (lf 99516339626117) (lf 13690830915) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 7896125292435443646508) (lf 31339772796951) (lf 31339772796951)) (node (lf 134155184144532) (lf 8707908112678497615880) (lf 134155184144532) (lf 134155184144532)) (lf 3277077)) (node (node (lf 18143888187405) (lf 7084360455804573614104) (lf 18143888187405) (lf 18143888187405)) (node (lf 499763) (lf 138550545711156) (lf 499763) (lf 499763)) (node (lf 141302345474257) (lf 127553416003606) (lf 141302345474257) (lf 141302345474257)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 4765048839) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 105563585773596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 1044920335768289302) (lf 680003) (lf 680003)) (node (lf 139104127590573) (lf 8781713119864653971494) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154370575) (lf 918829986596020270) (lf 3154370575) (lf 3154370575)) (node (lf 1433769) (lf 95668786282536) (lf 1433769) (lf 1433769)) (node (lf 130305886871693) (lf 1130538761970434152) (lf 130305886871693) (lf 130305886871693)) (node (lf 206715971502136) (lf 1153055660998295662) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 87421443301511) (lf 5829873772398985314328) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 9297978763947629002798) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1071933684510359564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211553)) (node (node (lf 999886538786652302) (lf 8265006119719660945432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 123157516910646) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 891813885987192864) (lf 1990891) (lf 1990891)) (lf 3539291))) (node (node (node (lf 10268778631) (lf 13087506460) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 7379454321087469649950) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 17181925408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407344877742) (lf 1153052358839484472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1712265) (lf 864791188510081078) (lf 1712265) (lf 1712265)) (node (lf 16308953267) (lf 7896125290236420390952) (lf 16308953267) (lf 16308953267)) (node (lf 1504262754050588742) (lf 891787497707929608) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 25636552814)) (node (node (lf 7896026205551489900678) (lf 6641539518842936737816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 8265105211006091182126) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 9529720846) (lf 1728667) (lf 1728667)) (lf 3457327)) (node (node (lf 1335331) (lf 6420178592157042720796) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 8265060189303468556360) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 1071965570347876384) (lf 15638241445) (lf 15638241445)) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 9298122893429356281928) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 15570108448) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 810737553727979550) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 7379472335485979164702) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 891802896575283236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896979) (lf 9076689904751377694788) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 123156577386536) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (lf 141304224555201)) (node (node (lf 31337759301653) (lf 8264852997332330070040) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 138550143057966) (lf 3825655849) (lf 3825655849)) (node (lf 6510321741) (lf 8781388847497343172622) (lf 6510321741) (lf 6510321741)) (lf 3408183))) (node (node (node (lf 872488965) (lf 734172511369134104) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516151) (lf 10402988040) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 8707610890496253411364) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888517) (lf 864783498371137576) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611185293) (lf 7527091324072197799966) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 16845832248) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104664576181) (lf 8781695123058330501190) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 1008916274136809507) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 7896026213243641315372) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 7674728314962298044424) (lf 16309215443) (lf 16309215443)) (lf 3514795)) (node (node (lf 101165338640532) (lf 7895981166252251250712) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107875993) (lf 109963242962996) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321431) (lf 828743699054985236) (lf 15101321431) (lf 15101321431)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 1008913529116033048) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 9297969746852769595420) (lf 1384489) (lf 1384489)) (node (lf 1441187619047669792) (lf 747682759824424974) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15772246187) (lf 1153052357497307172) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 963864884029186092) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 9298077834343338311710) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1044949473161969744) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805928259798) (lf 135255768875116) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 9298122878036193493036) (lf 65424633258023) (lf 65424633258023)) (node (lf 1540278906820018198) (lf 9076870015751124008968) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3375389)) (node (node (lf 846763051944411276) (lf 98966247473176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516123) (lf 105565330604086) (lf 516123) (lf 516123)) (node (lf 140752589652176) (lf 747687700647411744) (lf 140752589652176) (lf 140752589652176)) (lf 3342675))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 9298059818845317169180) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 101165472088096) (lf 1613893) (lf 1613893)) (node (lf 1135037413930401964) (lf 108863999754296) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 1581225) (lf 98967321215016) (lf 1581225) (lf 1581225)) (node (lf 8707854109071898132676) (lf 140754334629998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1711436585663037500)) (node (node (lf 118209782161559) (lf 6715317487938654404632) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 127552744914956) (lf 1827037) (lf 1827037)) (lf 3260709)) (node (node (lf 35736342749213) (lf 109961363914776) (lf 35736342749213) (lf 35736342749213)) (node (lf 1400987) (lf 109964048269376) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 140749836845088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 6346436651858344083484) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 117661435084876) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 2097184) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 878307491057238046) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 94568603549726) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 1044925283906158628) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 129755526299716) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 918839882200670272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 6715398563727063498796) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 8707601867903835865096) (lf 53331750395977) (lf 53331750395977)) (lf 141304157438144)) (node (node (lf 18143619751945) (lf 6641584554839210524696) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543157) (lf 7896026217641687826484) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 8707800029585975410702) (lf 6241755165) (lf 6241755165)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 878288798956634136) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 6715398554930970476572) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575607) (lf 140754333794312) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 8781478931584518651940) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 13087604776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 7527136360068471586846) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 140754334187576) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980549813) (lf 1153052359779008582) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 1135017065582231619) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 7896071249239915102252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482309) (lf 9076689871766028861448) (lf 16443482309) (lf 16443482309)) (lf 3211529)) (node (node (lf 253979) (lf 6715398552731947221016) (lf 253979) (lf 253979)) (node (lf 7084382990303170461848) (lf 112162266251316) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332555735073) (lf 1153049057888632852) (lf 53332555735073) (lf 53332555735073)) (lf 3342661))) (node (node (node (lf 1105927) (lf 1134996726496591896) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 7896026204447548293148) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559225) (lf 85222083526676) (lf 12953559225) (lf 12953559225)) (node (lf 68726792429645) (lf 9076626837863919976486) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 11544059948) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 123155906297886) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 15838961772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805122822326) (lf 135256305746036) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 7379508373079091216430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 8559928838321111941132) (lf 135804116164759) (lf 135804116164759)) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 7896026202248525037592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 140748494503968) (lf 1990885) (lf 1990885)) (lf 3473751))) (node (node (node (lf 13355901063) (lf 963859940924637212) (lf 13355901063) (lf 13355901063)) (node (lf 15637881001) (lf 9298077833243826683932) (lf 15637881001) (lf 15637881001)) (node (lf 15369576645) (lf 114359611818016) (lf 15369576645) (lf 15369576645)) (node (lf 909419) (lf 127555697705016) (lf 909419) (lf 909419))) (node (node (lf 14026924173) (lf 963869287243235380) (lf 14026924173) (lf 14026924173)) (node (lf 3557187603) (lf 7379562412976084877352) (lf 3557187603) (lf 3557187603)) (node (lf 8707854107422429315212) (lf 1152999579059339272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304224719085)) (node (node (lf 100615985488007) (lf 7895909108658213191704) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 8265042160611307880494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 1153049057351761932) (lf 1810587) (lf 1810587)) (lf 3227943)) (node (node (lf 53330676293663) (lf 9298077831044803428376) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1044942872669356064) (lf 7852630117) (lf 7852630117)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 8264898035527627112476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 138552156323916) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 140753326932000) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 1008895937332641822) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 7379481342685233922078) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 891803996086911014) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389566579) (lf 9076843027138708570180) (lf 8389566579) (lf 8389566579))) (node (node (lf 29139004497941) (lf 1008911880586788928) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 6715425585324827770924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206733) (lf 91268592222216) (lf 15101206733) (lf 15101206733)) (lf 3195139)) (node (node (lf 10330428900450345598996) (lf 7895963151853741735960) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953443865) (lf 7379562419573154644020) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 17181032462) (lf 16980386013) (lf 16980386013)) (lf 3473723))) (node (node (node (lf 4630814725) (lf 864780748853870616) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 7895990175650529263644) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 10403020812) (lf 12819292319) (lf 12819292319)) (node (lf 128108541542568) (lf 114360215797796) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13758472331) (lf 810742494416699427) (lf 13758472331) (lf 13758472331)) (node (lf 61026049810471) (lf 9298023791147809767454) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249731208) (lf 13288824902) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974963) (lf 135253889826896) (lf 974963) (lf 974963))) (node (node (lf 99516071190661) (lf 1008918473160097859) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 8265042159511796252716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134155184259220) (lf 129751499767816) (lf 134155184259220) (lf 134155184259220)) (lf 3260685)) (node (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 9298122882434240004148) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401323032608) (lf 6789140491931134230550) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391821))) (node (node (node (lf 1543626759) (lf 878288799225069596) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 7527136358968959959068) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 882790749182656534) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 17181229094) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750407) (lf 864786790262095907) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468585) (lf 8264916056523206393896) (lf 11745468585) (lf 11745468585)) (node (lf 100344827939109294114897932) (lf 2097403) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852597305) (lf 9076870068527682142312) (lf 7852597305) (lf 7852597305))) (node (node (lf 87421443301523) (lf 16912769148) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 7527091332868290822190) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 828739301008474124) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440927)) (node (node (lf 10551816850933027127310) (lf 7379562404179991855128) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2056381) (lf 8265105215404137693238) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 1044926379994693664) (lf 1990887) (lf 1990887)) (lf 3391835))) (node (node (node (lf 9740061028098481635332) (lf 1008913529384468508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154485291) (lf 123155772080156) (lf 3154485291) (lf 3154485291)) (node (lf 15369543813) (lf 130852286480416) (lf 15369543813) (lf 15369543813)) (node (lf 909359) (lf 17181376568) (lf 909359) (lf 909359))) (node (node (lf 1155209) (lf 12080144436) (lf 1155209) (lf 1155209)) (node (lf 12148170899) (lf 8265042157312772997160) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 747672307484590088) (lf 7449747471) (lf 7449747471)) (lf 9445872513900345000124)) (node (node (lf 7895918115861830975622) (lf 6198817661073102192664) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 8265060175009817395246) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 747675606019473422) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389140541) (lf 123158187999296) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 13288128544) (lf 15906709733) (lf 15906709733)) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 7084324429206577840156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 140753863868448) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856010252) (lf 95668115193886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 1044926383417786406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836931263069331474) (lf 12885450816) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702322573461) (lf 8264952087519248678956) (lf 134702322573461) (lf 134702322573461)) (node (lf 12470512451469747699730) (lf 7674674271766769500168) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3326211)) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810589) (lf 8781713106670514438158) (lf 1810589) (lf 1810589)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 963859940656201752) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 7379508363183486566428) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806208975238779568160) (lf 140754333827084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 128108407095464) (lf 8707908128071660404772) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13758472325) (lf 900814488306475052) (lf 13758472325) (lf 13758472325)) (node (lf 11142328850567594852390) (lf 9298059819944828796958) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772246155) (lf 1130533262130511942) (lf 15772246155) (lf 15772246155)) (node (lf 7986667575) (lf 130857453863016) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 13691805772) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 8265060173910305767468) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8781695088973470040072) (lf 1761367) (lf 1761367)) (lf 3211543)) (node (node (lf 85835946946058649289785356) (lf 7379508360984463310872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499755) (lf 7379562420672666271798) (lf 499755) (lf 499755)) (node (lf 123709958095056) (lf 130851950936086) (lf 123709958095056) (lf 123709958095056)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786378440740) (lf 9298023790048298139676) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1614019) (lf 1071941933532561430) (lf 1614019) (lf 1614019)) (node (lf 139104127393965) (lf 1153051258119880742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 963865983540813870) (lf 10671480971) (lf 10671480971)) (node (lf 1581231) (lf 9297942731852075089960) (lf 1581231) (lf 1581231)) (node (lf 130306155323589) (lf 140754334580840) (lf 130306155323589) (lf 130306155323589)) (node (lf 2072827) (lf 1153056760509939822) (lf 2072827) (lf 2072827))) (node (node (lf 100615985504407) (lf 6198808653873847435288) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 7379562416274619760686) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 7674593209172499939340) (lf 761939) (lf 761939)) (lf 3277089)) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 138550679928886) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 936849882931986464) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13490004103) (lf 1134996726765027356) (lf 13490004103) (lf 13490004103)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 747687708499165220) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040935598) (lf 1153055657374416952) (lf 16040935598) (lf 16040935598))) (node (node (lf 114358739894408) (lf 918834384642531382) (lf 114358739894408) (lf 114358739894408)) (node (lf 8929043885775664726162) (lf 8265060171711282511912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504246260973486094) (lf 9127067656) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 210014640652350)) (node (node (lf 7896026205551422750854) (lf 7084261376612771282968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 117659421818926) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 1044913185855111182) (lf 2056395) (lf 2056395)) (lf 3506479)) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 140750776483872) (lf 16443613413) (lf 16443613413)) (lf 3408249))))) (node (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 123158724870216) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 15972810784) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342651529) (lf 810734798842003486) (lf 11342651529) (lf 11342651529)) (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1130512369127571492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986896947) (lf 114362363281476) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 9298167911833444024360) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 6789140484234552836104) (lf 5436448841) (lf 5436448841)) (lf 17249042656)) (node (node (lf 18143619768329) (lf 86871619387416) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825655833) (lf 7084369478396991160372) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 1153011674090078222) (lf 8389402717) (lf 8389402717)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 702645109250031640) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 16845438984) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 1153012775078117412) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 963862690173468712) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906218149) (lf 7896026205547059920926) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 1130531062167699512) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662517) (lf 9076843028238220197958) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268876947) (lf 13422362659) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 100067101294636) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 101165338640520) (lf 94568200896536) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703145) (lf 9298059832039456702516) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 9932374036) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 7084369465202851627036) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187618913452064) (lf 891797947900542990) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 9224444023324234301610) (lf 7674674288259443916838) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 1008900885470511148) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452175) (lf 8265105202209998159902) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 1130533262801600592) (lf 59928820162573) (lf 59928820162573)) (node (lf 135805928259766) (lf 17181802604) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 17044108140563) (lf 1135024764781297750) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258007) (lf 123156845821996) (lf 65424633258007) (lf 65424633258007)) (node (lf 1540295949585891350) (lf 1153052355618258952) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3391773)) (node (node (lf 990878240020267148) (lf 9297969744653746339864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 9298023804341949300790) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 828752495148040224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 900809546141335580) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 7896125283639350624284) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 107762541953056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298226494919463764140) (lf 1153030368606601272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564794618024) (lf 7379517376979811090472) (lf 105564794618024) (lf 105564794618024)) (node (lf 8117504253868195217548) (lf 140754334695542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1711436585662906428)) (node (node (lf 100615985488019) (lf 7084252369413516525592) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 9298023799943902789678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 130851279847436) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 53328528793629) (lf 9298059816646293913624) (lf 53328528793629) (lf 53328528793629)) (node (lf 2056363) (lf 9298059838636526469184) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 891820483057057824) (lf 7315726437) (lf 7315726437)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 7084306414808068325404) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 9298122895628379537484) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 1071984262045827104) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 900806791725080606) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 9297933719155262193694) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 1130534359360454692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 130855037943876) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 7895990184446622285868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513262256791060552) (lf 1153011673687425032) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17248813248)) (node (node (lf 31338296188949) (lf 6715371531134182948888) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638497305) (lf 8264961099116549947444) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 127552879132686) (lf 8389369885) (lf 8389369885)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 774702703288090648) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 7084333436405832597532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 698136016963354636) (lf 12953575599) (lf 12953575599)) (node (lf 7047028777) (lf 9076626836764408348708) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797121271134789636) (lf 1134999473396146216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707709974640019669132) (lf 7896071241543333707806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 13153894427) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547829) (lf 127557308317776) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 963882481382768716) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 8265006130714777223212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 114358336749576) (lf 16443285653) (lf 16443285653)) (lf 3293449)) (node (node (lf 221203) (lf 7084333434206809341976) (lf 221203) (lf 221203)) (node (lf 864792845495992488) (lf 9298077846437966217268) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 193520556802128) (lf 1153051256911921172) (lf 193520556802128) (lf 193520556802128)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 1134990677303123992) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559293) (lf 16845537300) (lf 17248559293) (lf 17248559293)) (node (lf 68726792429613) (lf 8707800042780114944038) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750411) (lf 13087637548) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226767) (lf 138549069316126) (lf 12819226767) (lf 12819226767)) (node (lf 100344827885064449117683724) (lf 16846258284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986913385) (lf 17181884534) (lf 7986913385) (lf 7986913385))) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 7527082325669036064814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 8781289767206029213708) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 1302559) (lf 8264961083723387158552) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 7896125297933001785398) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 828753594659684384) (lf 1876163) (lf 1876163)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 963856087936163868) (lf 13356032135) (lf 13356032135)) (node (lf 15637749897) (lf 8265105201110486532124) (lf 15637749897) (lf 15637749897)) (node (lf 13490495621) (lf 1269792) (lf 13490495621) (lf 13490495621)) (node (lf 7449960495) (lf 130854232637496) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171593) (lf 963869282075697204) (lf 1171593) (lf 1171593)) (node (lf 7717953587) (lf 8265006128515753967656) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 81372987424776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141304224719037)) (node (node (lf 118208171532423) (lf 8264843990133075312664) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 109962840309806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 9076870017950147264524) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 35736342732825) (lf 117657945423896) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575925) (lf 9298077853035035983936) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 1071964470836232224) (lf 7315693605) (lf 7315693605)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 92369446043676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1099009158747635744) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 1008893184392585246) (lf 13624254603) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 7527055295275178770462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 936839992360697894) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852679221) (lf 114362497499206) (lf 7852679221) (lf 7852679221))) (node (node (lf 29138736029701) (lf 1008913531800387648) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740181) (lf 7084360466799689891884) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 8560036922513145774088) (lf 15101206729) (lf 15101206729)) (lf 3219847)) (node (node (lf 10330428896601853558792) (lf 8264898033328603856920) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 7527136372163099492404) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 8707908115977032499214) (lf 15101304989) (lf 15101304989)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 864774695835664408) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 16845471756) (lf 12819226783) (lf 12819226783)) (node (lf 1049465172316979368) (lf 127554355527716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049483) (lf 810742501865848876) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810447) (lf 7896107270340352737310) (lf 61026049810447) (lf 61026049810447)) (node (lf 630859) (lf 16845946950) (lf 630859) (lf 630859)) (node (lf 974951) (lf 9076843033735778336848) (lf 974951) (lf 974951))) (node (node (lf 10268876933) (lf 1008918479804039244) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 134154513055892) (lf 130851011411976) (lf 134154513055892) (lf 134154513055892)) (lf 3178773)) (node (node (lf 1269899) (lf 9297942723055982067736) (lf 1269899) (lf 1269899)) (node (lf 864792845361676440) (lf 123157382692916) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556703776) (lf 90170020102166) (lf 193520556703776) (lf 193520556703776)) (lf 3457357))) (node (node (node (lf 2617368583) (lf 756694358065217564) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 7896071240443822080028) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 891797948437413910) (lf 581699) (lf 581699)) (node (lf 130307900154029) (lf 8707908129171172032550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497671) (lf 864786796906020910) (lf 2080497671) (lf 2080497671)) (node (lf 12953444525) (lf 94569274638376) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082885) (lf 1130533264412213352) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716105818168) (lf 9076897090125446414440) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 7896026214343152943150) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 9395503116) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490079)) (node (node (lf 10551816850382935736334) (lf 7527136356769936703512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 117659958689846) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1071947978161569824) (lf 1892547) (lf 1892547)) (lf 3473755))) (node (node (node (lf 9740205152082650513412) (lf 10940022812) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3020251147) (lf 138548935098396) (lf 3020251147) (lf 3020251147)) (node (lf 8412634141899923931268) (lf 134150821412896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040935654) (lf 1153051259327840312) (lf 16040935654) (lf 16040935654))) (node (node (lf 14026907785) (lf 1135006070465912884) (lf 14026907785) (lf 14026907785)) (node (lf 16308936883) (lf 109962437656616) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 828737101985218568) (lf 7449698319) (lf 7449698319)) (lf 9445872513899808129212)) (node (node (lf 7896026205551489900690) (lf 6346391613663047041048) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 112161863598126) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 828740400520101902) (lf 1728715) (lf 1728715)) (lf 3457325)) (node (node (lf 10625612834976808796184) (lf 6198817663272125448220) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4094074925) (lf 9298167925027583557696) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 1044943972181000224) (lf 16443580645) (lf 16443580645)) (lf 3277173)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 7379472334386467536924) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532543) (lf 738675560167014408) (lf 532543) (lf 532543)) (node (lf 16577847527) (lf 6789149506826970382372) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 1134996726899245086) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 9297942726354516951070) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 1130531060959739942) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727329300533) (lf 130855172161606) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182836929063844724740) (lf 13087801408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761491) (lf 101164197019656) (lf 1761491) (lf 1761491)) (lf 3416479)) (node (node (lf 101715094446217) (lf 6715389545532692463640) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974313) (lf 9298023803242437673012) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353229) (lf 1153051256509267982) (lf 16980353229) (lf 16980353229)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 963853888912908312) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7527082315773431414812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 698140415144149006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 1153049058962374692) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 918828892922937388) (lf 11611119757) (lf 11611119757)) (node (lf 11142328842320922066958) (lf 7896125284738862252062) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1053954476615417994) (lf 1071965573368102982) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986667575) (lf 134155988795496) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 1135019264605519939) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 47834326425623) (lf 1153049057083326472) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 85837127663781805736280084) (lf 7527082313574408159256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499739) (lf 7527136373262611120182) (lf 499739) (lf 499739)) (node (lf 140752589668572) (lf 135249997512726) (lf 140752589668572) (lf 140752589668572)) (lf 3260753))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 11342766245) (lf 7896107269240841109532) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 140747891458070) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598604) (lf 9076870032243798425638) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 11745222795) (lf 11745222795)) (node (lf 12953428137) (lf 6715425583125804515368) (lf 12953428137) (lf 12953428137)) (node (lf 114912724033677) (lf 1130534364192292972) (lf 114912724033677) (lf 114912724033677)) (lf 2056435)) (node (node (lf 118208171548823) (lf 6346382606463792283672) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 7527136368864564609070) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 9076689873965052117004) (lf 761931) (lf 761931)) (lf 3178789)) (node (node (lf 999903581552459918) (lf 9298023787849274884120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 7527172407557188288576) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 12348489760) (lf 1925283) (lf 1925283)) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 756694358199435294) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772000427) (lf 92369580261406) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 1130494776941264932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040902830) (lf 1153056756886061112) (lf 16040902830) (lf 16040902830))) (node (node (lf 1543675923) (lf 963870386754863158) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588686) (lf 1044909887320227848) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 25636552766)) (node (node (lf 1253401) (lf 7379409281792660979736) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 9298122879135705120814) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1071934784021987342) (lf 1663131) (lf 1663131)) (lf 3391797)) (node (node (lf 319523) (lf 7084261378811794538524) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 9298077857433082495048) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 13959299104) (lf 15906676933) (lf 15906676933)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p28094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x902810cf1f0879407e0378f5c8ab31564362422f83fe0ae4117446988aa11a2118c1ff04610cf60ff860f0679407620783ea848701ac10383650485406e04b8580a03301a47b042418c4e090280bc6430b013f0e7e18730a02b117c036854f0909404e2cc85348907117c0318482a023005c073478f902e1e3c1e5435d8c360d72340c68101f9403e2ed86c49ea71a24363453b840e3d4a29bc5370ace14ea805c59d038d0cf619e8230863f1174021900a862f0c7c18b83eaa01b175c2ec8020a017138c23b435d8bf20d72804c61d0c69401e1228634a00b186431a435d894218ca120c35d0481400e2fa8264a0030a0c1f542658c3a099431a4fff83fe18541184ffd8a7a1b223f8c7310f321fc4318468185520a841f545598bb61a022abc5570ade15627fdc06f1ed11cbe28f855486df1f74397436d86da0f5c1b7403383fa00ca7fcc00502e911fe22f847e8e7f1fcc39f433580d2120a198c335079e0cc27fbc5911feb16942de4f5380de3d4a7f9c15f0b5215527f8c1330b3a14d27f7c5110cd12e7e7f68b9f07fe2c5a7f6c3f507de0fc4590417b9bbe05de0c88da6802305ec00881769bc33fb47f78dc904a637827f7c25704b2371a7f6ccff19ee09546794feb840a010410e4fe9883a157a7f3c38f06ee0e244e44fe587360e5c4dd4fe38206050a334c5910b79199633485cb0cc93f8640787778fea1dda7efc7090b853f7613a82c09fb7181c1124fd98c8219e27ebc6890d613f5634486030d61077e1e983cd0b4e077a7e9c5950e113f4621983669f9f040c0ba4fcd8b92172c33c4fc38f321fc210ac1fd005e0a4410a46cd8dba1c2a364c6c90baa1b3278cc1b31e3216022e2c12b1f85090e31382428b8717142b285c29f9720843cbc3cb0f4e1e5a7e4c34d1f8f206c3c3c8010f0d3f162ce852f08893f0e2ce84449f831b1c36283650aa5072e0d881ca9f7f169c2de4fbd8a421a427ddc31702853ee6104827d00413ede16886789d9b3b3436a8e729f6b188433b4fb388ae016c23d47f78fe61fda7d8c2f307d539b619983b6900b1b44736476180ee1d84402872c8d1f179436f868f0b013ebe30b86349013106c21f471f90121c7c7d6c7e10b653eae3178af08fff203436b87218e421ffa7d4c3f50dc9119e22a84668f5f200c3d74fa78ada15fc2734fa597ca2aec0f489e4940307f410a496994a628040f489688bd311542f4849708cd1d8e399876280670c1c2f58033042d3e8e35686f49f4312dc2c284cc9dff10d477f455f8abe16ca7cfc59908d6139a7cec1ad0846052c0e94f9b835a109c06d81d49d6b106c75a4f998d521a8c2f24f978d721bea7cac3ff0ca21ba27c9c5b50abf110c26ac7e70fd21e8a0eec1b303b9133e267855f09a93e462a38f8f8f961d527c6c56d0aca077a37bc59f0ded1c5e36e86f50dee1a242fe85e48e2b000c38b8714890f01b42434f8b8b6a3e263808f879dca1f7a3a0c8010e81121e22f854f0c4a121a7c2c5290a5a16027c1c2f306d13ad61fa84429cd339a475786d31d693e0624f8f709eff1174102804900413df628f85808e73201439c4f7b8c0e012423b47ab8fba1eaa7bcc8050ec13dde34486ca9eeb186c7b84f73820a0faa04ec1b701390b2616482c507d5120622f84809ee3117c2414f6988be3dc277dc01702f91d467b487508f7b3bec3de4f718c52120a7b7c62704813db608181729ed710440e44f69902e1f7a7b3c13d025600827b2c127026e00820e4c59d03913d8e2cc85329ec3117c2434f5f9e9e16d27aec45f0c52121a7a6c1b11e993d6e103862904853d662c9851109cd1fe628f85388e671fe43994f4b83623d2a3ddc8170f751cee3f9873a9eaf164c2734f558dba1bda3d4c8050f513d4e31482408f8f205c3e34f518e8e1f82391c7230f791dd640587749e9f3bb43f047cf8fd21f3a3e5c7210f953d260d88f489e9b16847a5c40703951d362d0874c9e93168c20a81ca96bb107c2148b5c9e8f1a6c1fd86e69e8b3b9437f4f438c3218ca7a0c5f70d6217543194f3f8b921b1a31ece050daa377a31dc63b0b9218f279ec20f1b8d3cee2ea85db0ced3ce62e485cb0ced205639288108e531ca440a87009e6f1bfc79acee5100d3cce40c8f319dda3c8e1fc8f22877710fc1dd834c9e5f0e3421f4f2d86e20f7c1694f2b8412082c1f54f2988823b8c3804f278dba104c32e86f89e4b1b3c7024f238b1e1a6c3734f2188323c1a78fc79d0e8f202c3a34f1d9e1610fa78dc3f507e22ce278cc10b03b93c5e3ce877f90161dfa78ac46108c61602789c6e7021e1a4c29a4f1185e609ec20583ea9e1f06ac2c781be9e1b0e3434d843f0dca3c2e776879c937b0e641c689bc9e13103409884449e0f0bac1a64f05874a069a781c58f0dcd3c0609c81a89dff06cc0ae81dc8ed317dc319467f90061da233ec67d0ba619fa77ec8210f4b10fc393c7270f493bee3fa881c80ff0e9403f8161034d3be63808ef785823bd640e877b8fea1dea217c42f0e111de640b87789de7040c0104ef18366077a777c51f0a693bb640588089dd71e6c774c8170ea13b9e40f87578fd21d5a772c81710293b8e40a88170f351d360d880c90822072a392c7250e99111e20a85a3039306c409981c8888b06c40e443b9888e0ee42224ee1835616241f981f3037d3b7e0d6841d03a5) (ReplayFast.packedGroup 6 0x431e77290c2a15f42d4328858b096e14142cb8407215e072a85ec3ff0ca2162c25b8ceb0a0a42f434d86eb100e203c77287b7218b13440548a4f21871094860c6bb0dfd42fe2b78530a17b0ffc328858b0a0a165c20381cb013e13443db880f0d361baa85dc5a50b7d42e60728802a16f16442df50b599d6145459f8b2716962c7c2c590b3884a1aec79b8f46847b187411e50b18f9e207a241c625090542be04f90a71f2942b63cc8810a157181410f50a9897e1602853c80f0f6e1342852c0bf0395428629a85312133011c40b50958bfa1ac42ed865e9b17011410e4d6b8cea39ba6acc1450d660daa6a6ca8d01522822675c42d0a2a145c07980fb05c603e417288031a9a2aec53f863b151a426c5048ac3015235643178ac3151a33ac0398987211210243328d6b159d35665618a8d0e0a1994567862f1ad5353607c909b05ba0b9417180f30a2a145c6ac87050c76353484a90912132362c853509997fa18bc57f509195ae18bc59b4d8b8152352a6a6c6650cfa362c6a690a1213e036c84c8b769a9b35346cc8d97015219d45bb4d978cea2c426c5c665144e28dc5358a7701b6365a6acc0f905ba0b9417180fb01e6145428b90a52136362c84990911ab1362e6c08d9b19da354c6c590a794c618bc50b4d8b83c6429c0548ad71b16269a853caff13d6362e12c83a31b15429617290a38a2e18ea850c0db1621427e06d8b84a13b17ec10f509b8b2e3d2a6cbc6511b2d356684d9089211a036c5bb8b11146e26d405481e31ab1426e20384090cca036c5bb8b11146e2e1484cc0a91ad719446b55097843e08742e48005047d4256848909381b62b6a848c0db0c5e2dba847c1e314c542362cb81caa11701b42405089885a0e8c229508783323f3a3f6c4a50fd93bce0328ef2a03b0bcc80e5085820a0bf2808c065202205f2841c5a903b94206020822088d317cc234507f8b523bc2346c68d05f941f602286050652088a83bc50913e518363e485428bd7183424a80290bd641da83dc025009e01da83cc267064a088a83bc7f100ed135e26b85808fbb010c3ee50758646088a838c30920e13dd60368f74a0e717cc23350718be2085a837c4b90c8d1eb6179836a8e631eb4398807680eb009403a506d8c5208fa835c605044541a6179843306d5419e2b28554a0cb04e4777506382b20432830c05f033a023282fc53320bb15bc2de505b8c0e088a37ecfcb0df941663038220a0af00ec10e44ef826210342d0844488d300d423444e989d215a42775029820640a47e750558b661f043f0505385e60caa828c627047d413e17d8fbca09b174c32f504b812a0a12719c617209118866c18e3509e618822f4c4c30bd1188671a8e3300c61882824c5f50c69411e3a38ee0a08b0f440e5433d80b20cf2310c4f51ec2188471c50438c423d82820c59309c940fe096810c92df00c44b7503d807a17e423b503b8ae2170281cc6190c7140de2038444a06b10c40ec503185ea04327fec2f902193fa6299857709cd3f062b885bc84c7098c03082cc9f771d642b14fa388ee180c29a4fa18b4e076a38ac08f0e293cee03184809e5b021c31d47ed80c61fb2790c4bb0139321e6428c870b0126162198f2c92df13142f448178bfe11da405c0b10041201679d8ffc9007169c77846238b2e071a166c2cd0c4608fa400c73b00051fd64ed898503ca25ba3f9c9710fdf07cc4ee44858c5212123f6c61b09091fa63138fc08fcf07b47f445598c3e156231ec63d1c111f7622e90308fb704147dd47d98d9e20120bbc19302ed1f5e36e8fa28f4f14247d041bf835606fa0eac1ad03a908660fe8218842f07f410b41c1835607020e1c1ab038506f60d581bc84670dd479041d7835a075a0e9c1ad03a507fe0ff823288f7115c23d478d8f4e1e323acc7a70eb11d3e3d3874e8e871e9c3a147c38fd21f0a3dcc7e90fcd1e663f487b88e3b1e6438e47318f321cc23cac7dd0f291c6e3ee871a8f6f1fd43db47738fea1dca3c0c8010f011dc640087708f83202c3e0471990161c623dac80b0f691f1640b87c48f07205c3c147938fe61e4a3aec7f30eb91c4e40187128b8f1fbc2e347d58fda171a2b1c7db0ac51f4e3eb85628f8b1f4c2b147c38fb2158a3e0c7d50ac514763e2851c8f2b1f0c28e47938f8214721e5c79307951e463ca83ca8e331e441e540038e32000a389c71300051c6e38d80028e3b1c74001500b8362402a819c62108fd3ffe2cb8fbe80b7016c7ff433588be0cd27edc2051fb53ef636f8fbc842b17bc10a46f78dba1bda019c255006504360da810c8d231b7c348428584120a1211fc207047d08f6103823c897f118425f4edf83da3b7a0e2c1b10389071e0d881c6839b06c40e64225840a0892111c2050445087e102821e84430814110423b840e08ea323c6e10c8d1bd636e86f48de71b74379448588be121217ec20b05f90876102821c83b706cc0ed41e1836607820ecc1b303b11be636e86f89e071004781447788ba11da1b2c06b06c9405631290149eb701bc7ad4f7b88ba3dea793c59f1e4d40c626f8476a05f00842eb823ea05b147c2a8502b82aa0082814c0dd00410b2e030820704c60b2c11f5027821e0692812c4a31ee1408e3108f70863f17fc18f4f1188663c4219ec24f06793ff630f86c49edf0cdc7fe4365840e0d947b74241840e)) (q (ReplayFast.packedGroup 6 0x45e628a8fdea2ef04cc8b8c0c1038d456638485be9f93163c85943a7a1861aec7e442bb95760e9c15d917121b6113c2e142bb85ca2bdc8ba82b1074e2aec8b8915922ee0ea415d8bcd22d60bcc6059179100e3b9485e915ca2f33c0c34990ea85772aac15d8275166d0aee11482bb01b62aea15dcabb084e0aec3bd881d218145de8bb8a62a2b345dc5558abb074e45c41728b3715ee298c5d283fd041e43bc3828c0b0d363c8c406880f0f021ddc8ba915904ea06ec149508f8b2a423a77bc6751dee1c0a8bbc1c9074d45d616e8b6ea2e345c48b9c407039145c660381e714c545be2c38f46a2db149c086516b88121c14844516988123d528a7c42b0d7e453a8b3c4030752114a8b2c0670475458e13a82290579458634d86d6a2bf40542428368a2bb10ac380515b86021e3a8acc3f7041e0e4418a5157826207128aac601044143e608790f8a11f1c147aa4fcb8d760bac7e586fe874f2aec1d3908f13c9454e36b90cf0dfd453e0a887031dce075a1d3caab1576453c8a98705074e170a8a9cf4d166e436c5fe8c0b0ca2162c60583ff08561ba44038ee50dfe1ae48a8cff71805442e06d910aa29f301c0f589e4a29b1df4160479180d608ea1e5c601043d0d2621181ad07961e443c3877b06911df63ab877ca297164485d5149843e451e30286010df13d360608f4ca28b09d414c46eb8ca2162c3755143882a3d528a0c58b1f2944fe1e08312a27b021c1d581a89e6f1ae479b86e6a2770fc43288f0ca27316942e05137887e1e6c89acee522052aae5558abaa26708dc7e85131883e10fa897c6931e0544b635c912b883e1bfa894d0b10a8d449e35d86d695570b8c5558be4a24b104405f81c5024604bc852856900f600847dc80ef0139448e77291218856440a813c145204d447e28a85930b79447605d80b300412aae0f28aab14c5446e179832ea2331454061865d21d9444e2b884ea95572aac5249112a22f1af411951158f3a10fa889c1ed22253c761fa8f1d0dcd444e7b589e2a2230794531510f9e161ba2886cefd21853f1e35f834d1f8e1bfa87ac41121e943fe1fd90fea217108c0a886bd03ae0d343c38754a213180c23b50e39dca4302524c41121c525a64b48a49074228f2883c1ed180d4416291810ca2071ae437f50e38b2e4292530d0e314a607b453043498692074415d510181b6075a87fc3130f02203437350fd8a3e154a87dc0bf1e9143e6349832ea1ef08a41a550f5817e0712879c2eb0d7643c6114834b0f0e206c86150efa1b6170a5e4c6b90d762f22876cfc109d543ae09c832ea1d32044873c7b90b5d2aae0bf81e903d60b8c4b48aab0b2e2f8a555caab214a25a2555c405082225a64b48aab03de07944bf4aab93aa078c55550e58b4e3bfa871c1e703ca2f8a7f0cfe10529438617582290f221dec15e4a95885210ac54a50b9886e42e286fc42b0dfe3b9c0ea50dd8c4a11fa86dc2e3074d1ef63de84faa18b12dc27f50918cea1c026cbc6b91e6d33ae08a81be99c73bb47a346418cea2b6a27fc7010f7a13fa280c09f03850e9e67585150a2e141432084030a021c142dd8ce3074e2cfc5e884250d761bfc40d87cb10323bb43a383ff17fa4364535858f1e061ba43498d970a6214d47bd8047021e11dc0e185cd0b920a443638e3a9b2f146c28f8c0d08f2150a1d3c4030b1643641d38f95100e203c77287b70ca2162c25b90c4874f162c5938a27096e06ac20086bb1b2e206440d8eed0f821c84373851b0d2614c429a8047027211dc4d385cd0b920e1c36386d91ce60e9c848509f896e13426cbd0c3164d338e2018c1517ba2d2c25b84250d761bfc40c87b50e8e436453b81ab0b1a0ff405487c1099a070c28d8465021e14ca280c641080633ac28a85170a0a0b742c887d72176433433e85011b2e2f745678ce3183612dc211909f0d7e13fc3de87028a032f445fe8b77181a2b0c211867508f21afc06d87030f7a140286cc13f0889433621880f31005365e28a85910c82100c3eb90bb05ba33ac33286c91b2e19448668ed89b2f2c9c6cb86bb1db9435e33a8a36a1ab194453b50d39e6a1b9a868c6d7219f1c8440d50cd8b1619d46cb8b591f2a42be79a90c299c719d45c247998f32207a37ec7c3103d190667585150a2e42bc2ca870508121bd47aa85fd0cc6176c2e98641179a165436390bb08fe2f5c35c8ea08c8342bc3828595217633ac85784090e0a165437a8f550bfa145433185d30bb61b1c21282dd0c82145c23f8ce316fa2d0c5d9867504ea0fdc17586bb0df9338e67590af08121c142ca86f51eaa17f428a86630ba6176c363842505ba190428b86bf1d422e9459b8b6f217a0fdc17582750dfb338c37e50c98cea1c0a85ec67516dd3a8623c8ea0a16b11e42a450af99d6145485a90af17a22eb460a842507ee0bac1bd869b218620643bf8eed06221b9c372856105161c62857d0b519d612dc8578bdd17760bac21290bd14ee165c20381cb01da430c40d837b0d761e1c1a681451f420724567814b13e942f66758bdd084a0fdc28281ab0b1a02a42c890c9099a119485e87450386043c299851b0a3e1f0460d881921971afc37f50bd835633ac5ee842507ee0bac85e50c983560fdc6758bdd05d61ecc85ec78f04ea0b745c250af896e42d467585050b16194485e8b91215e290c05484d10f66) (ReplayFast.packedGroup 6 0x216011819d048a15d42bd8085059617d425290390fd90b2e01b808508be46748d58c88810b03bc01b8023048a0b2c2fa863b010a2b7c31a42cb806e008c0cf82cb061a17fc8d2430d836a06dc2578f7f18850b2e01182cb033a15d42bd8553006e06d40db81b3057632c42ff8f7f23561882165c245198a098e10c8c60806f01ec011c2450432322401b8023048a0174030806300be30fc6298c570496316c71984f918b905ce27384890106321464b866305c620b441a403780460914186803704c605cc165835b23550b2e12285750af6316c12587af18a505ce12281b50aea15ec0d9817318b6092c62982410a76156a131c1b5036605d462d824b18a63d74103919f18aa098c62e81b318ae123415d83e105960f6a1f0c08315bd0f6e27c8c3e806f06d41ed83e1036617d4802803702ea18d4262861d06e113161da845118bd0c361228219004606d40d98c5100be05d40b9835f06b6318401b8cc4843300ec8d340378c7615d42bd84a50aa1008e1228829004600f401d8037007221ac2e585d3188a0a1c32b865518d630cc6308c670be603ec63684c5061a08643b387ab20e625bc244863718e10c3662682ff061a425463b4c45905221ac2e985cb048a3114635c005007a06cc04182bb0c6e3dc46584c45905200dc01c803d01f615fc2b684e70cca15ec63c86ed0a7121ae414824510d615fc01e856d006e00e407d84e700760f4c1f08c8708a219941db86ed066521ae4148037007200ec01e82450afe15b407d82e309ce21ac2e4865f188a1bb43eb83b6988b0f4c1f08e6c90d720a401c803b048a0f4c1f0886b0bfa39b2435c3d307c2197c736800b001a1aac1db4829828a09142bf856d01f646a4077886b011a03d456f8c85188a32542738c970cc60b6431a81b7036a09140468adf0afe15b464a84e7047e31ac01085750b7a20a46628c6098d715d42b6845f1fb231ac2de882c992f06d40db900c992b15d42b6857b0956467c25185530b7a081c3108829198931160a282450aea15ec16e82e308a208fc8248c871f4e128c2a986211fb2325c65f8c44990f0f4c2b686650cc617f437a4c85836a06dc2ee85df004131ae6358c6c9887310c64b8c4509e6321464a4c459892092c6224c438aea15fc2b6857b1c6a321c2798c4290d7018c03080ef235203ec122857f0aea15b42bd81b300fa18ec4358e35190e31846468491057521ae0d98c97198a0aec43591ad09e632e28d6c24b092232528d5ccc904963262662cc63049631c264bcc97049633128d4c245234d321665c824b1909469e1539154a34b15ec2b68532a0f3181483c47618ec228028cec1b5036e4672111d07904460c8c29a51a383ce2ab2318c5e704a218c2836caef142a079453e4c478b1e1004374490f9dd61102435cc490922311a41ac1b5036e06cc15d808301120084414c1b1036620a4430882503ea21c2414c829106a078c444482983de20a2416c1b310d6243c0f7882c98d731ac2788c749edf01bc83647a18eee1e8265fc4f509e632fa3d7c2410aa911ee8618ee71f39016e33f87af00b63dbc23d48019002047a8d0c5f50c6d32c66588cc9091a32d2806c5cf0ba200822ffc5ff007a12a4806490f90d606cc487888d122e079c8d0486b836206cc435885510ea21940f691a18a1231b28cfc1b5036e117401e8020a33b081401d8020a07340e42aa4763965e28740f38a82815b1d8c056517b808a45ea2f5c0530bd5466e0dd8a0ea333011c7f1500d89ba11da44ac89503ca245256fc1b5036e4032398c33f15bd119e3988466a32f107422047d78b36103c3eb5195827e04cc1d65193864a087a8c8c0a90381463e2ff85fd0a61026e2ce809b012616041ea81caa31b1624675518b9e9200fc712416f82d205bc0105189835616243e051858a3e14ca8bdc3292311450e22e846109c9427e2c2909e8d571a9435585e4a20f430c7c385b2a14f10d42d4817103b93d8625a84b10c363d827d2c43502ba076274cc5a902be076a3e6c6b908f2150c27e87230f993a262d4815f03b934c621486751df12aae21a816d03b10ef60ea829d8ea216ca14bc29d077a0a5a530c4310e1d21167448d31091e3a62416c84503da20b2414c82903da21024dec3f1083a26f421f4969882a1bd2375c58b214e1baa15dc2bb1f4a0aec55d8aab12d2298271ec5a3228538962d1917a94c3441c5304d0d87e24512594cd0d1c7a09447124a6194c22ca45ef8f958182455a594ca6116523e543289184a313181411251778b4645da7caca611f2a46162238be69f2b2f8c5948a61096e14247ca8585101e1edc268809f22af04cc8054f958b0a3e52888c40d22ad43a62c290e91f2925a615d8abb230a25a45314b89871a0e045c44f1b826614ca4b4c2bb12d2165c0e48133082a06a40e39159006e03042b78ff1221214ca50fc7270ac525a655d82bb2222461c50f82ff230a2aec215837305762aac529896921863c6c77e51878b2e3c2250fd11105fe0dcc15d8abb155616548bb842b230a294c50f896907e244328c2c1e517c9460e40d86fea2ef04c48bd511185762aec8889176a30303047a4511197ca111c888517b882a11128bbc2bb17ca0dcc5558fed22f645dc605517f887e45f677186fea2ef2aac59b8abb083a10fc5d2879d1dda165c34d86eb22ee2ff28bdd1111575))) (q (q (ReplayFast.packedGroup 6 0x476e14586e48d97176c2e986caa3b3147c8ebc46b1ec547562fe86609ccb11e473251cf8656473c11050018dc240027bec51f0b3211ac298416d82da059c0104347884a237c1a381d299eb16647be4cf399fe33d41258cf2a3a742c42a151d187e2110a49bc7550e820652499c933126e0082840d1cf21020caa6acc42b1dd23b946ac51cf8656181419751cd886a0da28e5c06d02f132061798c8091970cb430088caa393207c3ab88288e973b9446f42998e960a62394c4290e51471e20f8442a38b3b948e1c429212146be13a82929a2f3c2c7814d1188623bc20f0c5a902e207821b5d1af06d534166888d0504aa345a828d1b720a20daa8e0c5790ad614ca865c70f0fad273e86589cf15dd44ce0b09132a37f175c2ee8676a37b10c422949cf870a0e6c4e750398d66051481c51bb88023c3a8dcc6b917a934a62468d28a36f0bcc1b351b583ba019477851b3881604ec06281c4a363201c7728c549a371c2c7064d0f9a1e346a616ccad19ba096461651af8c4e019c11f51ada35a094c1268dc4a35b33d41238cf2a35746ac127824d19fd46ae6ea825919e946a62149102a34f1c1c22951a58daa383a8cfc757103e43228cec8991031464e02f817893b70e1c4ed51919dce4572642cc8510254636174833299231674648514d883e446622191138f363b9484850f98b16131c3744d0f9a1e092c69f50d988320dfc22041bd821e06f2865d0cb072a0dfc57450cb939e0df44cb50c787ea1b9a366c6cd18f543061f983f1144906f604f81bca14b0e0484fc3b90f363b9420f90c0a12b04e41984121883e0e04090508fa2fa1102843c64905311c5e78a8716a0e71c3c6f2505987b20aba81ec41f02431104863879a823b010c29940018242000408e503991be3b9c0e94d5991be35640e9502b8ace15dc276500d872e0ee26bec20b1af9401e2b29112a00b1b8413f83ea9ae7056c81540c9819235ca801c15522093fc628f8ff09fb73bb43744fd18b1e10047e881be9fb308341954fd1902a3c0a3a5c7770e953e9e23591849f2301ac11f4f7f825204ec0104f6987320e044e74f5f9e3e110a64bc599192d3d7620e8399121e20a278dc41b083a2a6a786c16f03b93b3604f8d0c9cdb3ba47cd4e33824a0082348c2f70d21232e196832f008a0882463c8c7119617926e8c94d12a217926bec2f5004131962cc846b18ca14c26bacf9b084e45326b9c5a1039933ae09c8c94999b12e425d8284998b0a041694cbf9c0238d41258dd0997335d46b9824b1af932c678f83b89947243c7ce4c99878e0af264bc46b09c9026604c8284992b11ac29b4c91827e073248bc59d122d323639384409913043c3498536990f10740ea4c858e4e110a640c43507d531f63bb8d0c98ef0e642204c6d886e0b4a626c40d189931ae0a881d290b71c9c42d4c658aee139218dc31b055d18c63078630813706c404d4c618b2a446262fc51f1e353176284909e98b707c48c64c5787f233aa2f5c2570bd51e5622d87948f27116c3c9451d88b61472610c3fd1841315621290ca8d1b10043464c5380be421a628c411214931362ce90d8988b10c44014c4387ea3c3218ececd0d9e1b4c7384105863a041261fc04920b130de204908e92d3168c4b44485895640f2037c06f090930d60248fda985310ac7748ee5185130ce2188e889853237c0e986b3028a1552610c58d2321307e2d385be95bf16342208f1f232125be2c483f903e216cc7a8918c922f11140e580931ecd237e21586fe913310042c787471dda06fc87c8f02911b103c09c86ad065d220e11a8fd090eb107c35c917d10b521ae05f911090cb16242d9485b87320ee242acc37186a160241acf9103a520b620681c89003023c0168800905305340e947ed8b661ebe7c386fe8f57157420f86b922521bfa37bc15d086a0d9a346c58f0381195e2d081ca8c6f197437b44e18cea2daa26cc03b04d2469a1a8c4d909c216021a7c35107820d3a082c1050d1917ce03280e68ab707945f544c591be220c0f3885a895b00d42f98a00894b07cc0f6895a87c3079c4b342ad9ebe1ba210cc0410559008e666802304310f6e376830d88a21c22011c023061a0f6c64c824919110f6e12285f5054e469c13180412092174c3318fa70a2618ea186c5f50c3a401a011c0231849098e02491a6843333341318601048a0a9c10c9193234e0124165c0450a6d098e0118c251992095c64442198046309466482591945018607380fc806f018401b8c2882e718bc15d406180c232741248c8c80c3094412b8c7c806f30841258c1e804709140118173006e06cc15d8219040e01848cf8f69196109060b281a4843318748d0402382e60c3412282190046021431d824082e70c341228219006e008c2ba856d04c6021412084ad095616f42bf856d01ea022403e817284c701842448037059615d42b680fb04c50b2e12282ca861b008c65142cb80c20b740418adf047d098e2de8262855b1804156822084c706c441a8263059607940f68874859721940f3891684c706c40d9888d10aa07cc44c4037806e098c8018c6284c7008c6328245048e098a120cc8d048e3272042c08504aa093c63e40859902092c6484037804609146328c7104aa098a011c2450aea15ec0d98023033a00dc04282070482467c2aa90030112121465882bb18dd) (ReplayFast.packedGroup 6 0x181c2f252c78da6334a955c40925554b1620381c49b8b33cc12b82511b89467e214919f1f354b0e20f92c18b0e4aa295fc41d1f253ece0ee82ba9d470e048ee4d398b4e10c40ee476d9a723a8a399c7330ed934e669c848f1d253ac61528c3e8c2b18547d94d6181f603d471a8eb1042a358267bcdc71b9e092467b52bd90323bb462352bb9dc207cc7af517d883e45f48e352b98b3213b292bd25722554ade79a912aa45b48b45db52b58b2214c2689c2471a254ace203923aa563169487e52af93d6269c0548970a55b16642984f0d88623c320a5c14b08460a72955c7050de93bbe2c88eeea31f163c2d78f4f1e05405e8c7865f0dc2405a902c2eb24090b0e16183b8a5530fd42d987ed0fc21fac7768727218e1b4422052a785e60e8487552a58ffe431a951c44109aa16da8fdc375087d3d1635c83ef1e8a47ea950c3ef071a44da837c65320dd4a7e32c86a90df14a762d5929b8e1e18da94cc3f9037d075e21581d6a52f1ae42a4529588521fb2943c1e9250d4a4e20391bca007049c80152918b22307a62dc3f918b5438621090e09f9710947e5502980ca40a28afc06d22bd4a3e2128b52a0430fcc8104f899f1216ca693cd27092e34ca946c3ff0dcd38ae1fe81c09a2b450450e48899c56222210dc21b1a293f6e1fa8fdaa517003c00280caa05f081c817528998422c8a810d0210381418e0929062902b20548a05287883a20a2942c06b1f9d4a0e21c83ea8c5318a42f2436586ca1542940c6e91dda107c88a526da4d6349c9368d32a4ff15dc2b48534a4fb103c37c5257a4ae207a3d7c7af0b6949ee20f8f92a4f316dc26a83b8a4ef168c37c4e33883e3e2a532c5870b122992648c40d19210bd629182f485ef0bdc719527589363a1a640c1b3190149ce7bf8444a4e30fcc0e0526ba4d63a2c2478e9aa4df49ac693926d891a34aa935c49509363a0a8e3c3f5238d418e2939062a4d317dc2fd832ca4cf3bac8e852658d76293256fc3fd15bd498e20786ab0df1496e29985350d5e11da8d1c427053927fe5418c2113fd40fe05e802085eb0bd481f506385ea418a7dec41d08853946191925a9c93161c2c4858514d938ce3538fbc894b12940f681f313ed222644481e710c138ae0f681f310a112962528a789c4700fc7194e219d2e3abc24a8d2e9a4334848d18a549a4307b40f98a02894b079c50743e1894a0f84252897d03e227fa252c1f509490f860f583e09a2b04d40254d0b87e60fc41fa8a28853b0a740e94d0783460c8c0d34d059a163454683824b04ae341268acd0b04b2093c6824d079a0e094470f4d0b9a16345412382531a09345672482491a41342e7158e23049a342a684ce511a12092c12b8d149a1334241288e209ca338dc69982491ca149861ef83d10665497e17a81250219019e0328067236d49762c385851589496e7bd83250a6d49662c3858517dd495e3dc85b4990b0fd464290c68caf030432b5255883a1d462da875103a9494e48781d4a4a3109c1de524f88363ad48e88a8ea1ef108487b524d883a0ef2375c65107fe1baa925c59d18a13c7e6108f1f23a144de20f9136994707a465151dfa3be3d1a924c2750579491e61f83cb1fd613a2900c56d2402008a922c59b1f321bd2921c14d126e20a2920c51f185148fe17591c8a47b3fac6c581c48c0b18143584f778d121ac42e48f7698bf167462f523b8b3a072a5c7cb8f15d22b8c1ba8aeea473031409781c4a46f1dd41494c9984520e1464c90f6a46b06ac0d68a06a46703347d25113a22610fa063c5a1025e031a918cefd18a9433e78588089deb433c36c42bf9dea0afa879c1511f8d0dde1bb842921e53c362d48f0c81931044064522f8b521cba916cb05041e2d1a1e1c3f705120c2418083c28de742ac1e586f29aab35547f58dc6a4570fbc1895229828a08ca913c79b23a1031e06381c6a44b0fbc221522387ea1ba2910ce7f1cfa3d4c34491f28d1f189434751c984ea0fdc38c5039885647248814883886608d4215888320720da2372ceed0dca487e3ba8719060a0a528f0cc1d23c22d1a31bc4130c6d32c61c58cb118ad487620983ea9e630fe4798521b8c02197a90cc4730095328e2158ca285f70bec1b4521785d60c42794c41f1e51485674486c8a42717642ef8676a4230fbc8fd520f87e6110a7a2cf450f3548361c5902118ad482e185879ca41319d45c0520786720af2902c14f1f8d3c3e2c78f0e85870b0c3cd51fb883e47ea901c3b120e5480632491688d2f1a5c34e85c6a3ff186c2f241e1886a0782181c303052547f611a8984a13f0dd484f4f319e621e748fdc38d08810c2e200830a9f8f10947e351f98222046438e43c38f2e204c372436b9f4a05741b586f685873ba48f242bf85860f0c15f51f79b2e3c8a8f8d1d70aee3e7a787d1f11e450c2e3a38eed1e1e0c2c78151f58d661552635c42318d547ce2e486b0a0b71d1c0df4bc38092416a5c7d1f3171e0e245e151f386ee0df45cd51f190221c9462b51b98d7646e23a5c74b0f3547be1f88294a3db103c46586f8a3d71b2473f51e98856074a8f3c40f0d5a166c37c51e5885607527b4c59909da15dc29c4f45883e3d124edc9db23c900ee8e7803b0655276e7b489da899f133c8569140a3cb3da45e151e38bae187c6628020a3c3194460851df8aba151a8eec4190879)) (q (ReplayFast.packedGroup 6 0x179a6f4c2e50c69363e20e91d092b30dcc3d646298c522562230c46108ba4ae2272d2871dd6465a26ec46108ba141427284dc9aeb177400d83eb05c60a12694c58907e64afa692c58707ea4afa67bc4951a491f963db87e489f711e427d4ce7871a1a6c35992a499c713542204cdf8a1216d266ec5af19c61f8266dc39d08a5335e08a8194987b195c87d8c3c991b06fc3a3879d0bf50f061c6869b07ea3d1c87f88130782323265ec2751977036c6ba4cad8d661eb2654c7071c29329e0608c90991347144034c699e16465a633c4150d6130f63318e3c985b10540e64c2b8b3a14e2611c0bf19210cbe201832e983f16848b84a59891e33fa49ec38504523932499c6b91e66237a495c40307520b948b383d705c6473a481c089035123c622e84630b3614ca197c2f3073a0cba470c3f521b10d9e179839d085a0d9a463c50921d120568d68cf68dab3e1c2d74633872e44da045c6d50bae173c22f845d011618ca3f8cc1f05751d860f488748117145c04584b08e573ae475484f31b391b5622f845d04de145c257426f84de24aa314c93d0ca2233a30fc2eb21e518762d285528b7710c483f426f8c3a16ec137845d0c52187c2dd46cf886e3a22347c4f91b1d18a622f845d1d0612242eb85cf0c523a5c24b86331d3518a607d85ba8c3b16ec22f845d0c3a187c7418e9b01f6125c74b461f81f6187c743848d1d5d187e248848b1d15187624485d70b9e18e22ddc45d08be18742dd926a8c3b117422f84890bae173c93786331a65185e37187068bcf10dc77844a38c2e117422f8de70946179c2dd8ded092a33e407d8de88c2f128c2f385bb0c2e12342478cff01f6380230bc4a30bce16ec22f8df31bee126c07d8cfa8bcf128c2f3845f08ba185c6f384911bd9185e24584971bed179e25185bb8912175c2e786328957126c69444a9902a3082252c20104061c62251c4a90946007c00a800d003612ac2b5856d0b3224cc25285bb1032128c2c785dd0bae173c2f090c31206470c47085e710221c9461082d9118d179e2ee85d70b9e17848a08f47118e3c4447844ab88ba118c25545bb8e8e3bb434684c9188d128e2f3858f0b6a117425187e0894b179c2dd86e30e0e12922ddc617094a11742dc85bb18d2319c78a461788ba37a22f3c5e7125517ee20f84408bcf141422e845f095e12c42eb85cf0117022c31a452d88021d1c77690f90d191376284893c89471d1c77684a2895712ac29844a988ba118c2c884a9095714cc349810f1fa112a622e84632569129622e8df089473c0c64491ba893f07ac0f38970867f29ac56181e517d90c962e485d30cc501de027849d00ed014e02980290ec109ae35692a684c7101c48b4259a1ca48520ddc1e503de25d20c8cfa30a6502be252906c80f3137429685290dda405c2dc851880b72c143178c068093165495540278092330c0dd851500b6098c83e8c4f04d62f0c1928ca5259218240578f7b0952129c24f8c27199632dc52c8191004e09640298ccf00f2179c3f841bb83763352131c05b04d6181c2b5857904c61cd429a4263994a09ac13184a70e56332a131c26b1ef6098c665872b0dba1b54656426380b609ac07d92c9015e32946138af70c3a093464d407189463cea024c049095601c4135860708ba016c370857d07d215cc2b5820504c632f465485fb0d1e0cfa255c07104d64b2402d8263009212ac2788cde895732a430b861f067f3b1466b42238b561c1a038c0710a0a09ac96486cf044612ac2fd8617184613c461542238a0a15cc2b585bd04d6012411192c90dba1c1c653861f19ce3372111c26b0a0a1b3c03884a3184d01c613585050092016c36782232592181c22e85730ad6081403885fb0c2e16f4653407180e21b842be83e90ae615ac25986290d1e0cfc66d42238a0a15cc2b585bd04d6016c758856b0afa01c4282862d0c92016c36e84eb00921c1c6168c3c809309ac303804900b615ac2bc8222987b2bfc2638c3c994f1b743838ce509e23302186c6dd0619327e35f8ae694b31b8436e921a867f327c35983dd07c6329c1b4824d067e2baa39ac04520e91b5628a870684d715ac2bc853100b641f48e040af815e122402d863a83771b7438340afa3fe1b541358a59197500060dd818d015e000439d8734a3ff1b541358c27092a32da367c6cf1ef51b5613584890afa15ac26c80fb01ea13ac7bd8cb3196e122c66146cf80b615f42b582631d6213aa135c6d523fe32cc96386cf259a09ac66852c78ae6117c102856b0dc215f41f486070d1e334a8ffc6d50936125c61380fb19851b5666585fb840a17ec36a4bbd8e563292314c6e10dbe117c314405b84be099c02d426b8dbe1b741354b9588760ec2135c3250c09016e02d826a97132e245de837b17291b5637086df08be47fa02dc05b194a1b7c36e86d519a2181419491c095631b74134c2e50e11016e6528ab104d2016c395c6d519a1016e2978c9b0322125402992c90c1209143698c4f19a6009c03c805b0e5506460c88c4e84d309a46134ec58da63b12558cca5196e15cc303820508ba15ac370857d07d21a3c963426b84d6332a52ccccb092a309a503c6b916ad1fd61f087f5140e07a40f18a58940f2ac40f78a0699cf32b43698ce6a5a34b1c65252cf8a2a11da966c6d319494b2e2e486c4a5931b8436f820508ba) (ReplayFast.packedGroup 6 0xa0c83742ad855a0f048ab89d0878313445ed8ccf082a2f742c382ad19222e4463f8bc503ea402c08783c0999f0ab491d4cc7829a0a72156c2ad155231fc5e284d117b6331c05881f513a2241405c84ad01d607641e681c8999710dc07281d8998f13445ed8c7f178a02fc59383f101822f442c2850924f533063288c82855b13445ed8c7f178a07b466085a30b422f745e880bf164e19441564cc198a203045e88c7f178a2c9c2688bdb03da10746608cc38fd61c9c8e84cc189a22f6c2c28c7f178a07b466f4cb7989620225deceeb1f352e561cc919689a331fc5e2859709a22ef44e88a49164e2414384839923163d240588cb717ae16942de80ed19822aa40f48ddf189a2e52660c16f1f4132de1cc8cb387e244da5dec9d10b7e169c2d28aa900222f5c0a68bbc89a3292459385970392455c0998f95082a027c5e88bdd0b16450432884b7101e1edc26884d30a0a119482f4ca38b4e12b407081da98ff45cc4e88c7f1552328c5ed81eb1e9a2f442c282dd16b2329621380db0779328e63f8aa9194610ac3828bdd1e9a292486d8bd1164e45044038ee522063fdc5eb4ca398fe2aa4651917313a207ac5ed90db05ba165c2e08b590cfa16945eb80110cea05346e14ca398fe2aa416e846316b1324e8e287de9917101c2cb908d1916111263fc905080e10c464d85a717b631fc3ef8ee523860b745ac4c7f98fe324a64dcef1236a0fa2649c5af1e9a14245e84c8d883e07bc1cc91031dc61372645cd3915623112641c3f5221e110a63fc58517a216247a68a4e855b160c2cb85a30b422f6c5ee8bd10a120fd41564c6787e6323262cc535233214c2627c6751f15312e8e2879a984f107c0f783ef0b1e483249bc1e9083a24dc0e94bbd8a7a1b2435c8dbe95c30e641fa84e583d21392568c7471dda3c4c8dd4ac18a3614d2233c41f0fd9014634d838d254900ae015849900a2119a558c093007e00324bacef1122f0f340e54855866230fc7b448018b2a169c20a8445211a462c40181dd0126003203ac0690901013e02780748fd346ec400868c8fbb07a44ba476b8b2614542e0473182ae05844ae40978c86025c25f400d801a3bca131c00d04c51b860068f0c8dbf003493946ab801a498a2f4c00d1af9179600692448afb00347114579801a3dfa0b6c00d02d912b60068d7287d3003448b416f801a05ba1f3c00d1ec90f8e00686aa87ab00347b3433d801a4472186c00d2249093e006902880f300347dc4063801a3e6202fc00d0bc9008600680208073018c812403380662ac418680390dbe15cc2bc87e925a100e67fd8033956218b41868cd5004e00e4019827100be2b0464d8ca5049e309c01383e70afa0fa41ea85730ad60f8c2bc849b1916334465986030a5e01e43ee832b189e333c1578855060e0a44568424f804e18b41388c27004e0f8c1ea8693065a00e424a8c8b196e00a457090710e621d7c80a867f067a316202fcab10c5a0c34013803304e22bdc01cc0270072312c6414039804e09541278c7e806b120c2a9403395620c3466a802707aa15ac36e83e30af22ef4019803906564b447ea85328067017c62580270dc21b746528c9b18b20cf43b587a91ef200cc627852f196600d4256828723aa333c2f48d6080bf009c64540398072066402f4bbd861a2ef45584c4b84aa092c6494ae1994a0c24668473187c60f741b48ca51936334c12387309563332c66a8ab10c7502361bf8ca280bf017c134808c9583309c24e8cc2861b0c3466a4a698cea2df2083c1071e320f34222498d9ebe07024bac38b09c921ee28f85308ec721ec3b18a2503ca2a2a4aec00d016a40fa405c00d0172202a4a8c95113220e344c6495187260e64570494192ea26440f2895c8d1300247fc42fb8d120bea48fc50b17f923c60d483530345156e6908ac10ab629a243dc87b03ce07b450e487b93f207cc5414463a3863b9c7cd408b874241a2006c08b08c6003423045e18b66173e3ef8ee52259128e2d987eb0e4e483a231c4630946022c4a881f310f512be0728fa488c7313425785cf0bc20724633846290b7216c3f548d38732233e2c485b309ab135426e48ad883e157a425d0470fc1199e1f7838b088118a621486751f1117761fa87e68baf16a42f344dd87e617ea257c08b001a1c3c4a88e0d094607d442544a3801a247a230c70f1c190036171800c88bf35e470184f91be51126216844884df0e747c1401f8daa430a006c01f10f60034045895104de07c4425444d8b5e3e1c7cb426f919e022c4a8844d0b1209bc28284610fc21d1c22f858907fa06fc08788f088c309bc282808b0b6a254222fc5890bba173c33084a311a6117c3a387e10b6d117e6108e2b1282027c230444d803e21ea224c39d0f590bf607c8f48844310ac414401f84de167407c8f4a8037343c12482571cb100566ad8dcb0522384a006c2e5002a007c006801b05ba40bc13780fb0b9e088422685d70c6a22b400f85e11a0a00dc1d183a905fa112222ec5870e3e1ba2137c26f08ba137422f84ae89bb175c2e78de8889b022c4a884dd0ad61b742ee85cf0cc2450c22644dd81e61b740458707237e117c6258cc109f23392226c5dd0dba173c333856b09ba18a466344498892113416e8d749c033cd48a04df1883e0e648104c2b81ca0782231c45d08c604cc61545e781ca)))) (q (q (q (ReplayFast.packedGroup 6 0x23c1028dcb0052092402b8e1b0dc617640fd82170ebe1d943b382310fee0dbc707907b10461224389876905da0bc43508e16842f085410b8e13060a0d0e3768e168463183c02b875f0ece19fc1b7823120f60d141a18489092a38646d990151bf5138e042891a86bb130407a84e31a0637bc124802a851f0d742798dfa8417386c0c68085082e0f343cd887f040a372c04285df0ba2082c45c83fd051e21847418e128417177c2e8820b040a215c1dc83f1116e3d24712865706e60cb407c852f0cc622fc7018def0986384a43fc443123521662ef85d9040e3edc6eb485787e20fcc42c46798a2e3efa262c94d03e621da0c7c58d2041021642b844b0bb2215c2e8889f048a18d4382818f08121b742ef82070412082c102890b07d600dc16e845101de19e40428c7119b2312464e82b90989215e0c784090dba177c2e882090416224c44a83eb0ada15d463c920105c60b948b4866310fe215c3b58cf0912b0b742ef85d90cf210b44728905112a08a444fc2e51155225610386751cc1224e2ef85d1187922261c09136910b0dd4175922a8cbb0824102865c90fb318c62082b918e921c619383b090bf0e5c56f485d88660dc241ec2070412358241cc4430f363b94199418f83661b740c7465d8cba0aba0c6c5d908960f342e8820704120814170883d055e02fc07a80f9107229840c688ab0c6a33ca41cc839123600742ca8fbe907317642e88207040a246c00e85950c6a21dc41c8cf3115520f642f885d05b20b842ef85d91f6e112c20b884d107a21c40c6887712360fcc221879b1dd223947cd889a90e322ac438801d123521c62ec85d1040e081437888770c6a246c41c8cbf197213d4436c207040a375c6e5824b1c1d20f6426885f05c2112c2ec8207040a141407d883d0a2e468468488aa907b063441e88a510fe215c69488a890d30fcc2c681be90bf0b64170844b109a21dc48d88ab07e610d420b88e5120a470c1be8efc90bb0b64170844b079a08240098205003203bc07580f3055e039c455891b109a217400e870c90bb20f4426887703e61bc47df894c909b177c2e890fb0e9a197a41ec5d9040e08148248cf290730fcc0f28ff510fe18cc449469f88a2376234cc69f0d32171a1b6c6931ba9007600e843b10a10da607d85c2846b0e7c11a4333a38623920c0c5151b7d00e62d381dc803b00e40c0841f0bc61764362820704160ccc1b9838d06da0da40a2801d079a10d441c888511da07948818ee723d120e6105820510d10cce20f8333128e3234881884d10424394393889f0c73079426e4333883e178c2ec86c507e610ec2e882070016082c102858f10ba20f468b8c6720421a4c34d810f013e23b4198833307420e7c1e6840b114e0dc44618adf1072328c830863919e520f60f781e5107a4394449485d87e644da0c0c18107022412412c7092521060620f81812206430c47f4181883e00e41f98efc807321f41fa8039104a0e640c0913710d9060621d818110a31c248a546f783d23d720c0c87d007210ec0c092c310e11b1e20582ae80731bdc42f86c70d7600e2363c6f70bb2178c363403980721bdc42f83811ce500e643e86f710be0e0401c886d10830fd489b403990fa0fd437b885f08320e0401c814502be214442088710336174400585910a3e3fdc2998517259d210621d8889121d00e643e86f710ba21c42c3884110be225434981390bb2388c29b8039034522562c3838108323c7242ec5a50dee17642f186c70e5d210637b885f070221f420c885d112a3c7237bc87d0ba2178c37b886d02ca2104428841d18d21ac442e838d112a219c4388f1d0b4a160c87e887b1af23fd2634c207041608141d091b7079a21a609c832a90cf161c0f683f5071a31a47a348418dee429c43646f790fa081c105884110a21bdc872815d086a0e84438837110ba161c673484190fa0fd42e885e3083a39c41d283a10d62217444a8e9710e23cdc42b853d10fa17642e885e30b1621a428a884108d61b1431c88670d7218bc76b4e9783da161c38f8e589ce317442f18e970d6221741c688951ce13a5e29e85d9040e178c105820502720cac1e686c506d121063348591217d06060c0882503e62102743c74718b53a0e32b86629cb3161c8634e4da4821e6a68bcd170881388e2ec85e30d8e155a6f9ceed22dd37a62c385b29bab043c77748b787de0fc445b4c2d8b4630b26d4c5872519368e33a80db229d245648a88cc9a3f145c3344cf183ce22a2677c5d90ba218d248ac9550ca224e244ac69b10f9063e21884091e550636444889510e106060c081f503e221820c0c87103de24520bbc1771a3e063c677417782ee06346d4417582ea061c0c68da282eb33bc0c08cf0803b081c009801d041605d48e681789b8b083c7204dc39ffe226a6dfc59321d933ce6e28cf31baa09246e44309828a3f1a183cdcd1bca0c1c1844d7d87ea10fc3ce8eed10ee29247ca88cd228224e26bcc5d900263e02184c3091fa124de0a689369aeb0fe40f7920c9ae714442e1492fa4260b4a485c1b10dba105479548758f3a471a41cc839125e21d44854d6188660b4a66ac6ad20c9334e30d9018846b08d47c14cd18b5641dc4f54ccf82a20dec35e84231e0d243e48781d2994716442358f590aee14ca63fc00f000a328a268c5a70ed50f0620d8f1e8507) (ReplayFast.packedGroup 6 0x113e00585e48897002c2be43e9801615e20b6c00b02d90f9e00584ac8463002c118428d80160a321f1c00b07d105be005816e87ab002c1f3433d80160f8a199c00b07a90c36005833c8583002c186424f8016093a031c00b00c5017e005805e8043002c010414b83d6052a125c1c5038e0f342b281dc848f19d465e420987de49ea103c5870a163372102c4291df1023635e8e0a810b2ca40428e57049234ea042c2570496346200ec20f0629004e0668d308017002c17288ab00260074411808c803b004c00582e5100222aa009c00b05c617442ef80130cc2233416e88e50bb219ec10280fb01de03d400e80850412081c27a8ed905223912104c0f501f6002c17185d10bbe0b9445580130cc2113c225808d0ada15fc01184eb1229081e6cf82911b0d023600582e511560b7447285df0bb219ec1038451089e112c7958675048d021607a80ef001602146a98c31185e113c2258f2a810b177c2ec800b05ba19ec47282e3119a1744009866101f603bc07a801d01b613d444d8d71187630e4218844f1e55007610382051c6a00741488d491ac60ae46ae401d9d72393c15c8d8c80270214005c5df0bb217442f1891b002600740058dd10412292448588cd07e202341604209803a246c103820910ee0fcc16082db11562134046892e8583007448d88e5083620e2005c01d0026246c005887707e6162419988e508363e4c1608509098624e2199c01d1236177c2ec820704120b6c455884d011a19dc16942c190ee16241f992bb10ae110c7c9810f12721e74282850b0e8e24a40e0809f23e1023621990a51209002e00e8013123606e4485800b11360b0447282d90866233417883f1011a111c42342c1803a004c485800b1136105c2d1891b1f363ba43cd91d118a22332005c437001619d4472401d8026246c00e894d098a07b4485885914c2226a00ec91b003a21dc1f981ef03ca211c44d90b921ca107c199890510420e043d2401d8026246c7a4841501f2072442381e91b85004e00988ab1236007416084c50ffd0b0600e870d129a484c00988ab12aa246c3b382e710c2226c0f68d25109a386c27a8d80803b246c20f9213002622ac4aa83f5003a2924173886111360b0442381e9011a213441e89048583246c00e81b9002622ac4aa918711e60e246be401392aa246c2ef85d905c20b6c466867b11ca09d420d801310f624541998675103a20843bd87270582471c066887f003a077c32b487f92360814262870d018239141488d7090f70b6c2ef85d90cf61744170866111ca19d43848ed880270b6c4728675002500665de8eb480270b6c472889b01b6004c00c80e705c2233413a85df0bb219ec2e886611236081465d8d9d1b0a079448a829110ee03046a7484d840e08140778cef19e51ffe2ec85d10c6a1c443ff4767909a1d9a436ce2d1a4609247254861840e08240728c6c90b3105444947678412081405f87668987030c261485790ee3c7c4664823848a081c1028cef006d1ffe10382050ffd20062ec82450ba20814103863500351ffe6e68e11049637623fbc3ff228219447f0401b8036343c71382511c7d15b62b5856d1e551f7635d8e0a8ef31ae470542cfa1a64482123c2cf1956091c6504769871a3c723b3c411055d1d961f88381196d062e0c58cfc8ebf30fc165473587ce3db21b2c53b06c91c5e2cf86f88dbf1ae477a910286c7394c3768e5486c30d8c1b083ea8d430be48b646838bb6198a303c60704ce1cd20dec5710ade3e7c0de91d6899f1944267467f8b0e1a6c3ff8f468cbb105493b463183b607642b2891682f300240028178868303fc1a0818502a5189e08781c28377250431389f7037629e2313c1e303d2283a307c38d00ed17be66185b689c707c443244db87de1f72263c509123d12ae24b84aa86f30de490244c3882619721e1c59122710d76485880084df10b413743438b2221ea135c40f04d50c162cf929e85e30ab4527409789b6025a167c027191d0ace1fb921e851f0a441e1428d8dba1c5a144c421193108c631391e2842f103436f420b83da49520fdc1ed249906360f78cb0815b10a477b4091a2461f7a03bcce30b6500a61bd8028805f3224791402b8dba4872014c2eb1f8d005633a8e1a8017484c70d844b0e12177c2ec8fb700160914677886c8017386c0c6800b1a0603d46ad80fb1c0600a40778d7f011e08146e5802f10b20acc1058c730dc6105c11880150dda385c015828d0f1e085c34183050eca1fdc350402b805e02b200ac205002a2332014c5df0ba20a22005ce1b040a372c159818d10b20f342ef85d10016006412480290056138c04f8f4910b208146e58e1b031a00a41248231041631cc20b8076805308146e5802910b2092470d82b3031a177c2e88d7f01e603ac7018d5b03f60244144c4c1098e198c70941fb9afe03ac7a482cf04161de470d818d18e6021420b82c111ae01de03b88570f1d02461448091015b02b4500407790b2386c1058779031a105c1e683c700ee35fc16082cf11c901de1028dcb0492386c15985df0ba2002c00c81fb0057356c07c8e0300ee198c0658e130b46389437c852f1bde130c015407781f2380c0148249056613041ae802b1c2637bc1478e0f093a01dc7e1863083f7386c1028dcb03f60ace2f785f10686384a118c2890566228c16d88b083f7)) (q (ReplayFast.packedGroup 6 0x83c457486386e615121e2c3c511411e6680187e507ce0762318c7e50c610f1604f80b9016202fc42c83e719961e6446088db078a09d433a86bf040a48cc47e479988aa218c45987a70f32470a431c45508b222fa42cc45508b2214e44088bf1121211e22a8459117622a448648439f2a0172413c1cb079a1f940ec897502b621ec1f347e581c2037401047e388b6115c42c405d80ba209c2b188431072161c4278585230220ea3a1c60d086a16740ec8ef102ce15c42b687ff112518360708aaa8a87116c22c81ad03da415202ec05d10f10f1622d84570a8618343e583c52305151622d84590b661d0c3ef83bf0f89098e1b98cac80bb15140a7814d110e098c4728145111623ec21a81d900ba248492580e101ba21bc45d8333121a211c874405d882a01741f147d18b0e1c7e38f8f468eb30fbc1c5874388b6116403b83c520a9098e0a6845508b23d3413188910b3a16147a5809f099b214c26685ae84c7051481a805d04c513363f284cc80bb01a402e84570e86061c6fa474388ae34aa2d6c52f1bd5151644388790eb2115c22d85450f961f8c3e48eed0f6a1d0c0fa85ad0fa2218c2c288388fa33d3422b845b0a8a1f2c40d88bd11223d2471280b10666038455587d0917b3d2404f84150b46115c22d85450f921ed422a84590b0a134c32486f91f8a32bc45e45ad88aa11642d688a1111616742c38f4d24963d2c4488881013e22a632884d28b5b16b44908c4d0b0e492c47485af11760fec28291410dd224343248657018221bc1e690071de116b645485ad0b5d22a62c28587125116b62d688388fa3315447e4743910e21e422b845b0a8a1f2c3f185b30b0a161c4548743127e3d34490474388ae116c2a287d10e86235a3c6c6b90f19235e6268e25021e06541c988f49153221c22b845b0a8a1f2c3f187ab0b651d6622b845b0a8a1f443ac81eb23d1224e199900a910f158c4a7487b8ae21ffa437c0e1115115f620384310af9214e2b18509112d211e2848c1f12190d3e114834e907b030484d483990720f1446b47cd90c62482306c45b08ae18322b1c917128a24542b1884722e631343e6845b08ae1ae446b854308561f1c41588870ff60e4c8b047cda136224c22a87cd0e0a30dc18f8e928f9b21ec4504563908e158c48b886f10f6214a3c6c3930dad158e2b1891d125e1f34483878d1079241e0d5858f10711e363e6892f0d72116c22b8705127245ac2a187d10f1a227448387d7199e23d249cc6b908b6115c2a187d10eb22274424842b127120f649781ab08ae228441e88389273078c41447cd925e06ac69c8145117a163c2c18c45019a169c449845b08b23efc46185050f9a24b2497c9171289237637e88dc92533d3449f491fa2ba246e27a91e4922f239c48ac5631239242e359889a920b45cc41d48e7a1b63fda461c5950e0a16fa2b1c563083e235c4a248bd88b6115c46145638ac63fda458c5151fed22a606e8333183d229e2d3911e86db3bb43a391bb06da3c0a44dc5a50e5d223e1ea802108e614ca43fc6ad1e4d21660a88c6b1f1e15123e9cfdb1031158e2b1851512751f0e23f84810b92001423b47bd88ee0d0a2b1c41f0ac6235c43f45638f7a22743e987c30fae23d42b18879088e452c42484db1289158e20f858d1aea158a3e9c89d08761f4c43c81e51162158e2b188488fa716e444e841f0f86111c7128849115207a43338e4d10b11f0e42387c3113a21240f488a68f87211c44d91571ed6027c4ab889308aa1f0c44788810a0e133a3e1c58b1126115422d8459035a1f0c3e988110f6e450426685071179226e43c889d0ac7163422c845b0356158c3a787c30f46107c0f28639113621a41b99026914f22744ab88490732229a423c5a70f7a19a219ac5530c4a0cd23dec50508ae116485c88e7238619d43de46fd88b6116437e460d908e183247fc69b071a162c78e408d866e0232453c1ad08b611642c58a1f114d23ce32486930cb923b67fa8fd30b85239620f88d6811b1b2404648d788b6115c35c91d3220523361c08808912722e444946fd8dfa470a461c8470f92151245fd1410ca2203c3db84d29173145c45b48939126227245bc5a70cd106f61f981bc916306b422d84590b1a1f143cd891d11570e6426e454b88b6115c35f854a913706b422d8459113521664a28457107a2162454c13f11e9229e1fa919690b306b422d84590f821f2442c48a58b2e16f2451c0890345227e40f912091373eec0e948958a2e3fda449c87b0a2e21fe7fb894490ef21e47ca893a8da30fd486386d1232d20f643b883c9073116c22b84590f8220e243dc45b08ae1ae443b854290c724348c0886290ef1f2c40d912090c324c48c0886e90b3116c22b814d0a8920e63e4883890af16a487e484d88063ec2423c45908b61f0241ec55d10731ae42a148238a42194c02f480b87020e1c1bd89ba9003165437c47ff8ada411404e47a58b4e05b40ee47678b0e42ca39ac15d1f4a068406e80e107a9041e0d881070b0109366a28e79049a397a398c0f50dc30a0404e46ab8822072a33dd0bd1c35179687d9181064a38f22f1c5fd0c86017a005c00b0e69177e0058ab08bb3002c63f45d180161cc22bec00b193515e60058c8a8adb002c40544c580162572006c00b0019098e00582628987002c37042178016085a256c00b0d55) (ReplayFast.packedGroup 6 0xc0e3ba83ef083609d418191c8818b0314010421387e60fbc52042118422084c38d415382a61cfe39f80028ac7148c2b1488b8b12161453348878cb6195402f48838d762f0243dc6bb17ad07061fc81c090f30e048894877882248e238dc71b0fa921ce2c385b51e9e4502431c76716ad218635d8b2490b328d4526822914250a8e14f82a307d5215e35d8a068d330434010405d80ba1a623f4c05d0fd11a5e02e869690a701748fc400380ba000a38ec05d0e391c4e02e87128fab01743ea45c780ba171a38dc05d0e35213e16b8b429093163c62b42b39dda488c7d48561056520fe1c9867e907748f41078839907237322a2c54517b120e62288dc68bdf0e742f748378d762a9a419c6bb070245fa3b4c69b0ed120be179836a9057459411d806b2069209e06d80ac8fc71124942826e8f9b036c3d2c675019100fe2cb908d088a00fc21a87a50126200a3dad0ad18b91ece0098fa48f4f19d428490c48f33169c4614759873249e239ec6751e511c5620f83f122311bf628486751c651a463ef8de8868f10ac0d68ee91dca0d1c3c745ef88060bcc44c85248b5b0874855875e8b430bcc1cf88828afb0fd40904543a3d2150c8f245638256475a2a5c05d07f2110c3ce87470b1e3214641868d237618fc04791f90d31151636487dc8a87017434d80551e1e3c8c7e8881101fe046439281530d1a1c5439e45258ea6206446f91e909eb1acc0a2844888b7166426284731fd111660668e9880bb221c02e858909ea116c22c81ab20a913d602e88870b1206ac0f985430a8a13d429245458a8610c42a1805d110e16240d5845b08b246242a2854b10323a248618901095e23722a5c545110e116c22c805d23122064861854303e220cc853883e8a8b017444385891071150e02e888703ce2272292c6fd11b113d622d8459110e01748c487c903e207cc41b8ccb0bae12bc0a289130a9623ea266c1ef1155132e13a820f246e2062261c3f303ca0544487445d8a4a1a4222bc1e51f3511563218f5487db018c7be43dd882202fc0e643c98a2647c218fc56d1e9106560ca8e24862707248ab83cf079a02e40588798818f307c06085a1018e048c413424b80f6068a0cac5a90a3e04ac09e80e9013605bc010847d10ad03a62d4851f0b3a06c40ed8ef112ea05bc1ee901a819309d4102405d80ba21e444380c9032a0c4c18f80e9049643d4417424b863e307c07488c7107503a660f858708b6116412583c9035a03a43e2880703920fb420884070dd222ec328890c8793307c2be424b82be3a2474c824b07ae0f3442c431f863e1154023859d025604cc1e444558b3a317c095813d079320dc074882b077f16a43f281db0fc625d218fc58708b611647a6831f035a1f14403890522820f2462f83be879314bc7f883bfa49620ba189c1950626161c2a1831f8b0e115422c8f4d077e4b1404f80bf01720c7a1dfcf4d0b0e115422c92b3013e00fc05f831f8162130c42943138b0e150c0ca831303ea313444588e9214e1d9c47d43138b3a161c2a1819508b6116482a83bf08ba4b0c44585a906262434060886f12e90c4e328924b117506560ca89310b3a142462890e9118906562c38f95107e3d3432b8913081a07d43ac88ee8193017443c8887019225242b1883f10c21424712810f027e0c4c47740c98ac6221c43c80c9032a177c1e485a3080e115422b851f206e3d248c585c50b5a02c4010831f0a610f261e481eb10910f267a4809f08aa11647a688910b0a13320cac8790192134c45089290ac6213c44385850a8503262b1888710f20f24490884f03ea032449f85850a8903260fa841f0192043c09f812b027a23dc1f7866707161e6c3cf87a31e523ba43a087b9032a16dc0a2891b114216a43f281da819316840fa80c91f4e2344496850b0bdd0f262b1888710f21e9c1e49181083e115422d845909ea1ecc2c285af0fbe1f843e287b50996192432e852f195d1ece41d81f50b6e1fac42187270cce23aa27ac41f021e142441d81f5108623ac1c583ef0cce3ca43cd879f1dd23b943a0912b032a1acc0a284f523ca48bc4484545873215121e4c5630f4e043c4438879106e1ecc4868509108623a4189c3930b0a115422d84590b5e1f7c3f087c50efe1ed41df83c9099623cc18947b389821f323d3ce2510f1158e2b1888710f20174439813308aa116c22c8e25124230cc81b92c51142160c2d0809f035a24fc3e287b30f4d158e21d887910c604cc71285631a35218e443887900ba07b44318873888e2522431c847088e2282423c15f1d123a641eb83cd108e092c42cc4450172159c08687e4908f04bc09187e4863f14bc6fa865d08fa0c7a2efc5a90b7610c47a48e250bbe0772421c5a30a3e1ab409f85348fc702c40b7457d8b3a161c92581c7013e21622a1c45b08b206b40f590548a4f433c8a044d38b5215f21e2c52702d204a481840e98b0e150a02ec83901d2158c439805d0b0a21da074c84300ba158c8b98133105a111c7b581c922ae0f3c1e680b901621e6407483c5127e16144a943c58ac6161c2c5893481d3027c2b1845508b611640748953126a225c46481ad0ca21f143d984d281d3027c22d8459078a06b407485430f8a1ecc42340e98a7a24840f687e31212218c44081a101d221ea440c15702c215b243dc8d111ee03dc04390570c42))) (q (q (ReplayFast.packedGroup 6 0x7bc6f8466d819a0812293c8d314050d0620d841d1539026e04d8527068219b40fa81ed130119b633683410a4e026c3ea841d1062231448992a916f1231620e8f9b1dd21e6c3338683172a0fd43388baf18462d02418c9b113da23a47cd47d5952e4974562841b25511e566688ac3182a0e6420e873f8b0e241a336c34101361cfc3ca841d16ee19b47cd8ee90f36210c3338bac8f2b0d043acc46313611cfe1a0852715851bd61f8855e8a4f026c1a085270dea07cc0fa90a712d6272c09d89bf0ece27b239dc37f17a11bd62938341013616ac38587950ce23924456467187ea0fcc53645278682026c33881f303ea149c4b546718682149c04d89eb0cdb2ddc5358399083616241f98076878b0dfc1e241018a12142c5ef409b813619c437a86710cda026c853810103e214245f78a55177e04ec3b38b968a5b14b440c4671813619b492c85090c522d7a336c09b0cda19c437ac10103d6142455646718cda0d04556846316bd19b6336834113ae07c42938a548cdb0d045af84290a4e19d452a83bf8b123e2219ec40f067a1bd21a0c509013505be2848bec820314244eb409b813605bc1df810125862e12104c38b07de3ca2080c1010faa0efa080c101077e05bc04d89b10b0a082442189aa841716242c28a32820314f404d816f077e04043ac841d136220c44b0858524ae16d410587df0fc21fac77487470e4e074c77092710c7203fc02a8341005a028c39f4101877e05bc080809b0eb225e21dfcb6502df0efc04d87590202026c0b7858508c62ab20b7c09b02dd0efe1df81010136118c37e898084ff09f413f84be8c9b2f1c8a08b228b63275c7ce8bbe89ab1cec00142cb9ef60b2a131c9d713be21cc4d04107a512291a080c263020e026c08084d516f226c420f894689ab135464985b50b0e1c545a044d582de05c69258e488203098c083809b02021bf426a858519be1fac39385b107ea21cc4708b0d083e495c3338441086a05c43598959161516c6589841f07e223d226ac99b10e626da080c09b020e098c925853d0dfa04042c28cdf0fd61c9c26a8a39118a0fd420f92570cce110421a81710d66256451544d58b0a135466f41018b0a258441889b7035612dc719925719be19b433887df0fc21f143a38eed0d0a3b8491181010c9a16c24a3c3f511eb0e6495148c59472238451642638a4e098a3eac09b0eb11a0e20d91d084c7041c04d87d50d0626c45198589083e16d46ba87df0fd62d3c772872704c51a0e34191c2908b0fc420f8c768fab041c04d858519be1bf44da8a3709ab0e6426a46fd8b0a1bf21e2c3f323b9041e1e29259020d1e5609d88f48b631e543ea43c58b560f1404d85b116be29542c4816e8b631614083c09b0b621f7c77290a7020d0efe4d789d7013616140b7c429189d03b61f8880881370efc0f681f502de026c4c0897901da26249258c4d12ee25ec1c683ba81db25e420d90fb12ee0fc48e1882110861c9c797897a813705bc2d590a70a4e04ec40583b10e1639ac2d4851f01d2026c07080ed1125149e2d583c5928e025a0b7c3bf03ea07cc2d587f512d625842d490a702de25921ddc3f50a4d05be1c0841b0d761e9c8e180cd103620840ed87870e4e05141dd40e98b3a16a407480b912e904ee2d483c5027602e405887e502de076a09dc5a9078a04ec318816f0fca23121dfc3bf214e21140f58a93155a16144a4c429119319d436a8700908b275c4d788b312f904ee206813b03890efe2d589dd03e207ac1df8a55177e2ab44a3801f012e49621dfc5850daa041e4648844812f16a436e8e3d0b463d248c58097020e0efa4a3c70b0b4610548c585c5077d251635d89c89283430c4cf48c59de20f64462897480830894022804118592436685890d173d24fe18e8ebe927710b466d4939a20e2baa49ac57b07d51bc63788655215124c625984b10bf23eba497c5cd1e7d1aa63548532925b18947a949298a6614d4354c6a908ed248613e809c923b205c29786f88d43166c44386f90c8e018a0b5c16b0d41094e71a82531a3a0924723425384a6344a48dc3fb148505ee0bd8cfc922f172482641b5836a3dca48ac5870b0a27b205bc021016e0272489c5870b0a2de2486c3fb07f22972484c59b19a9241e1fa8076920b189430c84b284c70fcc48284dd225610d40b88262920b3a8c5aa49018b3e12b247ec4b70a1213f222ac41f00ed0a3622a828c91f7161c2c48a5c91ef15542a8816320450cd60af85a9066a3fca47ad0a70762202c6f248f391e623d42468a5891eb37dc24d8cfa91e7379c6f6849519f123be01e8047034523ae1d8880b20e523a6774869091cb1074912480b91d2202c47248e990160e641c689b891cb27241c98b8691b7236c62f48dd8ace419a46dd1091fe10c6e1ef831a91b30bcc1b848d7883e199a32fd0050cbd2116380867521862d4a255c845095633dc74048d1883e2326214928e918f2f0c8358530918b15a404e48c184fe0aba045c165011522ee3f58727244903160b188ba816f02dc06248bf87b246d403c42898d760a2245ec38521ed185e2d5861691770564010447d88fa12c2459c42701b61e9a457c50b0b5d0afe33a82bf23851a0e7c385b6820b0414842865d0b9a1a0a454cd590fbd217611c885c91430edc6ac489d87320e344e04897886e0d72448c3f31319) (ReplayFast.packedGroup 6 0x9ec22486730da30ab4343c585098d19ce30685c48893026c2248585055a109433986bf0fd919ce2c2814b1591112617182dd0b0a026c3688f49013e1124162816b15391126564894316862df40d6842b04ea4a548d192510b663e243598145028e052406787e10cde19cc224877517660fdc8e482930d0e0842368c5850b56199436882c50b663d3c4ae46d19686306c3288ca884f71b4413d86eb0f2a07c452d47958b0a16cc3ef8ee518aa2f142c285b30fc21d1c0d98a5b18ae30844e08b9d16622d9478885730bcd1bae37581f10f291bae375879593821de616e8a368dd716142d987e10e8e308416e82e313822c42368c09b17e2026c368809b03e229c2368ca7102f61f7c3f08ee50e8e470c610884f16f909ee04d858504f619c65f882c5156509ee2c2827b058a19c4366c1f1141119c613d8585058a1424171894c84f7026c338858505ba16cc3ef8ee514d23e248ae827a8ce307c40f58a048c871ae441f45fb8c5e38da0c2cc5503090a5613a82948b6331548d48a2c8ab7207c28490e68a4f1b243bc42c58856231213dc429153106168d48a9082d71ae494a4107884e231204dc09b020e27aa04dc09b0bae061413d810702d60e6416290fb0a4e0fc41f788431631149e29381f508821e6c7748ac303ea3e74156452788321074552416b8b56026c13d86eb058a43ec0c281f5020e2cfc1f883990bf62b0c0b5879a858b06140838a1310960b140fa8794858b061420f81f511e90616375810717d901de1f98589083a16cc03b8185053909ee04d81070dd609ec07281e10b56156c16c86d084f71bac2d5809b020e156c38785270b6209ec3eb88ea84f716c437585ab0e1e026c083855b0d9a09ec162879b0fbe16cc2c48a550fae293a162c09b0dd616ac083855b0d9a1c3c2d8843308563ba477281d503a6237c38080cd028a1acc33591fd130a0b14321427b886609ec16a86428b6310ac37585ab0e1e026c083855b1c9216cc3ef87eb0b623ba4772872703aa074c46f8701019a0514359866b23fa2604834837317da18e448e45b18fd61c9c3ef8ee90dd6041c2d8867117291b46368858914aa292c51083990f5f0fc481e46d18b661fac3939107177e22ac52545278a4e2ab22adc5d70ab5150e79188071dd2150a14ac20f0529098e28d87c4803b0e4c1fb801c820f041c2d485e70135041e083898704c607b408386eb13b9098e0838cd11426041c45087df1dca237c3f587270fc21d1c375809b0b56098c368816b0f5e2502368c9a7184225c2131c8a10fd61c9c2c282631b1e1b42450c58519a216d23d7cd8f12891b46215809b0b6a1ebc3f087eb1dda1c9c16c82630da226a242dca8d0ca22b3a37ac4331f61190e63c901d130107361f88a80820f190c0fa817b0c8607d43f58727039a041c04d86f5108a43ec54646f583ea161416c841f0dea07d49608a8e8c8707343758ab2827b04f409585df81be038c01041cd8b0a07ac2d981cd03d61f7c7748f9d055a041a0e6c5df039a07ac42d41cd820e073437581eb0c8605ea439c70f067b168c71e83250679190e04d85ab03d61f7c0b5cee51dd2105436e843303620b648f491e522ba237c38782db028a033433586b31c7a25a44c285fd046e0b14164866305f2190c2b6809d066605aa0e6c6eb03d6026c16c816f17f221cc598416b8b3a05ac2b681cd19220f3c45041078dd60f845098a01020e27fa500ca130dd628341f089ff82f60f843f0874713fe0e645004a4f883a199c50ccd8f1431283604d843314261bac1f085ab0e1e177c3ef87e10fd61d1c3938a2b05e60b6c5278a5b083a0ee48e883951419293e5278c210c722cc2527c3731ab128ae16d898094270b6404d410787c216142d987e10e8e11ec08383990b0a052c2d987e10fd61d1c393810709ba17ec1f88a1a94030f842c285b30fc21fac3a3872713fe107c220883113f30fc44fc4981876e37944a8c951071e3f92375c2dd0135171620392b30b8a15b22efc1eb02f51086210898103ce25aa210c1f103d6280a1c1c69b0dd5062e2109162813728044f5818b03e2026c5098a010706177c5354383831607c4509809b214e28042d58a6b02761c1c1c19292943f036c1024a13942628044f54a139402062c0f58ac2940327040c58a010135281e04f8c5c940326d40f881eb146e134c54e49f7991245024e0c585135714244a446fb8daa1bea263c509003d0e0e17283b2853330840548298869f0e0c1a74195885248fa0c5c18b16ee18a48e18463103e1ee42db85870b12131c5618a6b032a30524c6c0cd0f4d25667a8817a8317062c2d5895892bb2b3c8a08a8c92b31c1c706491b8802246a4a9c953097d255e4d3914113e925561c98cd6929b16142da87e10e8e2a346108a0883171424706809b1bfe25544a685b70fbe3ba417180fb01f211447a48ddf1aae062c8f48d4c92ab37fc4a3809a92a719141f5494d929a1f7c0bd494f82962d624a6cee5238626d24a3c0f30b75212e1f883f5168106160c2884a923b4b0c5364913808e247205bc079016d1e9e21487a6874f10941d344c38846130a0bdc58519bd05de0bb817a8637102c18d484d885a2132046c53d0119062e0c4818a921f07ac6f448e983ea235a11ac4330469238621090e2919f10744874001804a0002462c1eb198d20c60f988ce8fab)) (q (ReplayFast.packedGroup 6 0xeec64192230fee0794403880f14ea1e3c3bb83011a1a20d45db483b80f6008241ac09f22211ffe092813500411e561c084c28edb465c220841b153517961cb8ae284070804101878e8a7f2e041e08bf48a071a6c1fd82ce860714fc2814093860627cc47380928a030b744da4153821e1402049c30305c60c0c4f9809321721e644f589ef134e27d44da84290fd1024e18189f302a627ac2f2809313de261c3ff89f481270b7461b8049064a17f433185db0d8a19f44f78987255e26d435c867501b635bc6d0928b0126039a2f2c5e5189a27d43ca88071dca27bc89089868bcb101c84d80490e0a17947e285c30a2e03dc15d847f0ed91ffe21589a70fd3380488147958b1645047a3899c89f7194427d91408ed30e5c21f46eba362450227dcc7d101d0cae8ad8806860727ac4ee89f302a60c0c19585a7217229244b889b507e619d48e1881d10421c8c39384fb13de429c46689d089f713ec68f89e4865729243758986860727cc3ca830313ba42e44da89eb0dc6255c20d89eb134e19442c5880f0eee34343b492ae860727d485c89a7136a09d44ee841b07e227ac3f48971255e06ac2c691c30cea206441082050e8e1dd438c8727019a070c14982e901da077c0878303041a0dcc19589c48fd342e44d389b513ba06e41ae84350eca0bc23cac9eb0f2a27cc0a987e9134e261c4da89dd07ea10748a087ff10251fa6158858b13ba269c4c386eb068219443b4c76924462714407840d0eee3b34846479593ea054c4f98795136a261c3758f49134e03e44ee83f1083e1fa441087ff8e4e10fc1cb82db13311fa64ee841f22063fdc4f74795930e1f344d347038cea287a375c9dd03ca25c2283c2890e0513ee25b850709f50a2640e877b10361e1c14444dd935a1afc4d9418f8b2214d206ac40115a1028e2c6841f031e029c05184dd18ce1e6c7748ee52352035218acf17062913fe2c58cc085330fe47e5415393e613fc0a982e3186e19244f589a705ba26d413a86eb12e20ff414c46eb936a269c2bc8247130d054e27f815313ba107c4d389eb0dd63c7c4b846eb934e1bac4da871513b91bae4ee841f112e261c3ca8ee91dca47a488186ea8f2b107c91389a68e8727142d0899882a70b6417089b513ba2664625900c81ab47a48f288df01fe035435d81528df3145c47646f79c163c94704465b8826196c2fb86f88c3712d430d84b089ff27cc4f584ff05c627d44d389570952201c4b88ee91dca15e44c391e922421bae46f8145121627ba355c99f0452262a296c0ff0fd113fe27f89eb13ba27cc4fa841f0b16292466089a689ff1aac4f589f313ba107c4b889f50dd6261c21a90b9100626d406684b7238619d429684fe8deb051444d46ab8d5627744fa89f313a21bd44f786bf22f91bd64fa8971217226d48e1836d10311aae35589870dd727d44b884a908c6269c16c89b48d5727b44eb857d139519fe35e867e8ce3161c91142c587e21bda09fc235013619c416286ab0dd607d40f88be9177e29541bc8e25027e2e5a375c235013630345e885e1884a1afc2f0855d0fd91aae11a82c50d5607d40f881eb14aa0f8c55646ab858a19ce2d584608843026c60642c5846a0b142108743046a026c3ca4421813608d4162852718190b1637582c50ce608d421044678b361ab48f6442194d61bd427142c5858a08d456181eb20710b161628671081208d404d8abf03d643ec1728b3b15f60e6c626883b17510b1611a8421158629ac2c482c4884308d4210809b11162afc2338a668ce319c411a809b0d561d0c3cacc0d17a20de46268bac8d5708d433886ab07c61d0e0f88a6a8ce3026c11a87430b0e303c72486ab189a19c23a1c743046a2fb49618c148e8708d404d8c0d0b661bd63ef8ee523520b745bb46ab846a1aac2c38c148d5708d435586eb813608d460646ab858a2b0a211c4230d7a20d2338cbaf07c60de45e945e198aa053c33844f583ea234a233c42b220e25bc3f6829d179e13d45d443e38c1a1d0c06e83e311260ccc1e780b90ada05b4882441181d63d22156cd1514b9085e14086f482cf03942f3860d199615942b881670ffe085a13dc0bf082246cc35581c50c1a15ac0948079190108d613d81f50b0a178441f827b013608d40fa8585108607d42c2884503ea218423342358dd609ec0fa809b055a213c375827b01360bcc20681f5083e228445584330362400421d85ab10e607d42c285b30fc23bb423386b3083e1e5411a91d1083e07d45698b45072a241a3cac795161d22ae8e88b0e91431a0c5a142ad83ea16144508843083e07d42c284670b661acc3f08747055a08d445591d1144522ae26e8c21072a2b4a450c1f50df920fe41f827b03ea161404d85e121f607d44698a70909f1614421483f84f6026c41f858503ea1782421c7a30f7216ca41fc41f03ea234c960924b14e51bae13d81f50b0a026c37585e1107e16140fa88d3115a29041f890fb16351bae13d81f50b0a026c2f0841f03ea1bac41fc1f50b0a0fbc45646eba5822ed2368d0870cb919c635f91288893027c8a242ad961e308451a427b84f6026c2248671055a2fc41bc8c4d173919c6224827b013619c40b7860d13822d9466582d902ce2cc42b690e91e922fe2338c5850ce1112613d86d1089207ac13d86730dd51e568a08b7e8dd70b744e08a9c8893) (ReplayFast.packedGroup 6 0x35041288e5a89172cbc2458bea8d3b0024002817c8aaf2fd40f48acc8a0f349c69742b9808e11da04bc2b9012e2bba245cb6317ee09d43fb407d810601f4010444b97021db4566434d85c2199215cc38f072a2e6a012c02505c6009494d802505c6432c15c82e3004909fe13f8580862b0fbc18a866685732fd41a6841f057230445db884314e90c360b0830c8823055c448430d82ae0c321a6c02505c60d321f6ce0b1d4e3a5475b848b05750d36012929b01450d2674c90630fc90c061f385670aca07740ed83d701c21f94225810c857343ec0124293875639fa13cc1a104b7021c01d422d870208b2121c1e9048d08b635d811a83a31aec21281951032432208ed28b01960f5408e41af85f2049c882411b8e9618e2056c0cd0f49025e1c58ae2808313141f64025812e2fd4446802508222c145ed84250d7619d42834025911a009404b87af17e900965db8b47012e2fd4020817f111a2c1491683910aae02b45ed82eb004a2e0408d8acd1866332c1848c1682370bac21286bb07220fdc4a581ad11be3f2c40c881b04f209dc3bf878706220c3c1a6834b0d3a043c02c822d0602389453a402585d61aec1c883f704ea08a445e83490f0a1e240fc87750efe06543b9875b05260c3c0d581af04b61ce4012811a815b155c5db888d160a0e44916809717ea01042048b4707460b745c082750f662b340568b811a622e040e88db502ca305c35c8e2f0ab2090c71682b91c3d155e5db888d160a0e44916809717ea010420480ad1b8e0e8c5ed837708230b745c04041976e025c5fa89f307262234582804117b61aec21282eb05ba43c45c04041812e2fd416e8040815b166c8a44041812e2fd44f98bb7072622340208b47170209d4216922d0812155c22986f30cfa19d42088acd214e305c35c80ad1c8603341af90348823078c06d8a75082236122abc09717ea2d1c5c08275085a48b420484510cfa19d41028e2d019a036c8a48f8d159901065c0922d08120104379867d0cea372a020d22d160a2edc5a384510aae371c0208a74911b025c1728bf48c33206438c82e9111909be1ce82f324d218d4804861904dd228613a82989123021c78247359f4a0e8c077873490e71b248dc8e0a90e3144c63247af85e60e74233455788a221c20f0c2f3073a0b942334097968e0fc443981e117b6025c56685d7182e0b6c582828386fa217a04bc1e117b60e0404b8c11168e07845ed918114ea07943d741e190e6025c6088283095e03948c089f303c229d46468c16850721cc219841f168e0fc404b8c11159a22448c08a7503ca0a0c17983a11ab216843cd876916090a0e5668097182221cc5a38bb7071a460453a83f103ca3d149088f29119e305c3cd866b028a3ba477291e511be033435982830aad2246439843b21962b344f981e9112121ce5a38b8104ea0fc404b8c1111422b3443989f3230229d40f7871491432d1c5c0841b012e30448c08a7503ca489c04b8c11230229d40f28e6d1701224e3568f7c90e3045410788711b4922460bf843b106b1c3c51544ed986a0f2c27646a58112144c07e44eb81ca3e9441a44738d66022a1f6c4e909d611cc25d802085070a0c4c2823907da3fea22ec6a508b91df63be8fdc90f30a0c02f48719b16371a41ac38d138517961c685e48fab0e6449b45a38cb2240219ec2750d061e848f7409788761304051817f067a168c4ed8b4717b62b3438786bb0faa25a404b8e250d9221c473f45a3867a10ec26080a30b462b341f187d594ea163405487d48b4710ec387833d0982028c545841f07c628942c68d750fae2c7219ec43b0982028c0f4833d08f62f6a19ec5a3083a10ec26080a303d21c3c5a38bb707321c5420782f315be2e0453a84330362400419e45a3906a10ec26080a305fe1c3c0f4817f087628aa020c4150b46451c02048438b1a35d241ac3ef08761304051838b03d22e040e7876c866b0cd474c476d977a1db21b8c6b921a246a211fc23f06e11a5e3bf8696905f037404387d38ffe068234bc79d01d919b61fa837505664452051c0a318210cee3368fa48603214c2e3869705de0c42051cbf50146024c180833b183a2b342c586cf095e0b6460b8bdb23c21f4c62a433b8602028c3868093183a2b345c083f506760b84582882f196d0cee60e858b07ea107c33291e1168e338491183bb04ea201c3d9878f1dca2f6c19d8c551b82057c60b40b7817e1f94318815b016d0c06051830105b2478441a8b468603028c386809317020c049258a7503ca210a180cc1d23c20c045a348459102068241fc0b3061a031403d81a68147028c5fa453f810e0e9439a40a38126211429f8b05107e0e5c051483f85b214fa051d0fb14ea0fcc5828b8101462b3440486330f36305c47090a717b5028e4a581e5014514fe5828b470a7e111c41f8a7490bf107c918483f87e2107c42f8397226e079460b86cf159914fe223853f14e920be1b9837d07122f6c5db8435105d14fe5a38b8104ea0fc429f8873107d218637688ca908b024c42282db05c2218422390c1159a2e045a3827510e7107c3d9887917b521860f2844714e9211616d88450125213e2c68890908b0b8429f48439702005633e80148a7f111c5a3853f14e920fe0f28acc906b107460e858b07e2488c40987270ed20b6c5824301835a09d420d858b07e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c8e1881d0ef619d458f827505ca0cec572818b17210e3e27881410a723d341c745399486470c40f87b909c62712278c141002a2e72095c657183e03041e683e310de04ac0ec919301f911c63a6813e889713c42a443178b3233d428f86af08e2333418b8538828300540a0844b08620b9417183a90806114c2d587070a9704e435691e706621d7c8aa444d875240d406e80e101de1f4a105c20b1445112e2d5870f06d619f409a86c90783182c1dfc6b911050d162858a52840b1f7c3f08ee51dda31543268bbe828300540a08205189a0b941a282e30f5e19d48e1881d0ef6289c1df818b05e10efe1728a16868b10c420185ab0e0e114c1ce91c3103a1dec36b867505c610a42dd80cd1fba289a105c859249108161028c4d12cd081609f8ca714b505062c4820b0282179417291c3103e1ee440e877b10361f2c33a842905c616bc4cc89a70316492413a820513a2089c27990a706ce27bc0a29296841700540a089dd0cea470c410881d0ef610a421882e5080606ac2d587070cfa0b8c229839d1056398435583fd04ea3f743cb80cd0b761b2476e834513a105c6776874708021a348dd86e9013e043c3248854828307c4096c5890c51048e2d4854b0b76050409687e4802b082c5a8820b02e200541df8123088e290a1dfc01502e2082c0638a42802b10ec2d5870f03e600520b8c20b077e05c41c7c13f138905c61c791811485048e09186750782112c0b880b7147e2904284844c88972c6c58c86b90b0a173a1e0c41b04ea1d9419d8b9317161fa45c6438f88360f043a6838f03ea26743b283e313710e3e20d92c1071d0f064b18a4503ea4b02091c8471d32263451f40b7a1ea314443b81230ad202da1c7c7151641082e1e0838f089619c4180820b14660c041b584c7145919c6225838f027e31344b0444b871e112c1b581f30de5112e0f9809b027e112c4d9438f994e0e3c1b586fb145a10ec2d58671219628e2338d0c3103e1ee440c8eed0b0e396433886930c9221c44578a308df707cc1c7836b0de704d4372c6c910ae382a1c7c38f087617962d590ca871f329c2f2896103ea0e3a2f2c43b0b561c3c3eb81f311a64b0c4db459f98aa2d622a5c59f0a950f062f2843b0b561c3c1e0836b060204d436bc6c90cfa192c34cc67d0d9249945348edc8c971ae4305c6751db917960f983c106d604d436484ed1c15173e28486fa86d710d41798fa5074205741b5860d105d0f0621d85ab21960f02276c6b910f50f061e084ed027e31344b844ed83e64b0c27643c187821d341df8971077e0f043a6841b03ea4b0453b43c18b9e04fc1e045cf994e0efc4b88d0b03ea45321dfc1f3077d0f0620d809b078231344b5897312be1fa44b643c183e64b0c1e0455783e60caa2a5c6ad23ce147c1a887f889db04fc4fa43c193da0f044d444eb87e246ba1dfc41b0cea0efa251c70d00290c067849111017202c41804135869204d41a4815f091702040d1444b8b9e21921c7d2c314710e262d991350fbd0cae2c484a286171a6c36b87fb0ffa1f1c77691de85db109c88040d385d60fdc3ce80d30efe485a159d1570266211212ec599111d08ae2e881af09890366203923c81a71e6c3ce878f1dda476a057c081033e1a6204bc097176d028e7f584ec812f025c16e82b324120b940518f4d05c600944a58b47183a48b45c08b0514ea0fdc13a81ab0852470c87082051032206c40e825d01a603643ba80af23921dc43bd838f235e192c32782ef05da08ac052871a8567025c16e82e3168e2e043e68acc812f025c5fa40af87f61b9204bcbb7004a307404b82e10bca025c16c80ae812f025c15982db06160e2c2758b8e8617175c1f78c1710be2f6c25783e313e6309c53a42b3812e02bc1ba838b04bb2d1c5c089f317b6094613a87b2815f0fbc65b8b80812f028c04b82db04ba02bc159838b1f2a27ca057c3ef1e36110c3ce82b3061629d204bc0a304ba107c04b80af05b20aca04bc0a304ba0b9c20f83ef0146110c3cd879d0efe025c1288ee5245a2b3434d90c31f2a0c445ed83b705d210cc6ac4097883e0fbc04b80a284a3107c1f784430f363b94774879d246a12945668a75058647a446f915d00aa18442a540af87de028c1c4874d015d025e04b838904a202ba159c3ef08950976566855703ca27cc7ca8a7481d321bc07440af815e28549058442845708ac15e860b04b909467ca89968147094405182e51609028e5db80250146094415982d905b6478456a8b0715de2bf404b83f70e710ace012870d0146094458282e1069a478467082b307162cbc5f58b6317ee122c1fb914104ea10a419542b3804a47843798b3d18262fac4258b75083e44c413a82b30f391bce01286f317ee2e0c7f68cb68de700948f0874a84a3094437982e3168d1bce5db82450146025c12880250de60b648f08b49167a2cbc1fd87388de7091437982e68e970fec2c586e910261c9c8988bf48de7028c5fa874b0de630423a5c02518391bce2c5818d249629d2128c025050e19948f0825105ba1bcc5db8025050e4784332820f0e0e3902379c245043e3f3490486f284a3009414391e10cca0914051870d02fe025c73b83ad04a239041078bb917562e6c5cf87398b164a02128c2451b16427482b8daf1da6350c0c182511b820d6c72e46f3848a427482b90971da2) (ReplayFast.packedGroup 6 0x1c942ee45f797e6088c5e345f5948e088c52b45e183aa074c02a80ff023e1cdc38988f902a224422eec1d308973ba40d681d50406112a2afc41d1985129620f855e88a716cc3f081ad0802129422945a38b0e16245144331865a009c10bc2f32266085c3ff41a1921204e48f386ad03420cc434e9154842f06dc10b459f9996179c2b880e501021cc41f3455d8aba0b742f2455d85ba16ac68d452d883a0e22293c23911b105065238141164512ae04d859e837f06fc36487dd139901060208e0c8927186c25a86350bee17d463240ab8e6602aa05ac28101be12ec05a809c88e3144c7cf44678b92172c2d144239efa0c9c8ec43e18b1216144b54367a0b61f82197c4931d350cae28584aa837f14f4293414187fa16240df40418b561c3c17f82dd0081041e1408f2080cf04b41ef80150082019c1978c4d0282041c20185ab0e0e24ec1954347915e0aea197c06702823134083832b05e60e7417282e308cd0cae0f38da312c905060338986820f31341f0406783d604fc03381f11e9a2822033c1f503d616ac0a0823515590106020812d07be0054083839d085a100c2d591a7073a0bcc201853d0d5a479c197832d0c021f8c17180670cc60c94807429b8b0e16244b94107820e04b41ef8015189a261c4b88589084e0a740a889d0844731ac0a88ee90fbe16cc2ae8422830b100c49d4107825a01041ef8015207204fc20185ab020e10b41ce818510fe469a0c2c107073a10b409f84030a7a16ac8d38067873a0bcc216859908061b748f386ad23da194c197832d0fc6156412f83671f9e003c033828510fa2132083c5e1155101de3ef8ee50309010609683df002a088c2f2807713ba3134083841b00820cac4b9410788364b044c44077853611c41a3810700ee161c53b43478b9e16cc3f5872708363ad41958a0a853711c447d81071565088e09683df002a1794626822313ba106c68584430f363ba47cd89868447313411185870b12173c47d8a29084e499c9434223820e16cc3f58727249e2aca096c12d09720f7c00a822305c62b240f381eb084e06b420189ef07520a6c5a18c1b14e213bc0989111181a027c296429b959207ac0f389ef22ee1f34511422389720b8c1ef8015097204b45648427035a100c11185dd07520d1c5a18c1b04ea12a453881312222027c14d4347a2ee2d0c538827507fa30843a28747068e14945eb45dd898208d44f74223802a0f7c25c812d159217746068b431e9a109c5388589044616ca2eec01507be12e40968ac90bba13c47a68a708a5b09d414dd14107fe194414d412d897218a409642238fc21d1c3ef8ee907fa38ac0df809f044504b609684b90a5a026c7a6849e8a5b14b4096c4b90c5204b2326c081107518a61d485ab121204e47808707010224aa305d19d238504b625c83df002a026c7a6812d0bd31b344c3412d81363d340968a088537201c407878f0eee0ba47ec829a8bbb04fc4f4445388020ef4229829c8bab2ef434145cf8b0e1624505455f8abe155c4fc459f827e27ba2a5c50914d512e600a84b90a9607cc0f68c4d1411152e55981e70a93313452d4539827e276225cc4b90a5b118c1ef44f18b12329225cc0151592005425c8ab325862b3a25cc01507be242404d887f01362acc25c87a30f72224c2db850b157512e620d91d107720e644bb43df82962d421c7c9591841088e08783de82e3220413c414b829600541c78171153a079c8b98a3682e3052c1c7822305c645cc0b88a3684b7096c780417196220ea42c38fad0952161c776928d16ee1a4c1728170812302442d9438f829600541c784b903da07cc41689fa89732a4c0f38c4d145d0e3e00a814b04460e3c2c3817f105a238c5b28a37083a0fd43488ee91dbe0754229c44b0e8e1f846f4444b80aa14b40df438fa5862a4a111c14b002a0e3c2258453153e079c51c8131258a02e4111892a88a70b8c1d482e50a95112e22583a9080616ac383908905ca37945ad838515b9112e484826b0dc90f7e1d4840303a607540a280cd034209e403d808107be3c842f4438f82960054225838f03da079c5b39177145d0e3e5498a9f03e60e3a225c14b002a112c22985e516ce2dfc20e83890b0616247848a3888a7179454f444b82960054225845316ce107441685571471114e484814a8897242454f438fa2ee27ea0a5c14b16a105a636a9120829700540b489b5027e3d340a581e183d607c44fd414b827e3d3454e81e1071e10b4179839d0296112c51c438f9e9a0e3a0f0c13f05c63d340f0838f871e16244a7444b8b1222a42d9438f88f628b20a5c90f0fc2161c0a5840316b20bcc1ce8899146d05a600a81230b5605046538b65153a26d403b8a368283329c3fa40418b0e177200ac141002a01045a8836b060205a461983a9089a0b940a286c9146e162418b867d0d72167c56d8b5910360e1400f87cb089639e218bc67d0d922b645348b5710ae0e1473c416986d62d4c2d586bb026a1b242f2870b1d9d01060a0801516a20104091c13f136901065b28123136a329c21885ab0e0e0b8c51b840308a60e740d981f118f61b942d48317128e07748da859919ea05a425c86610081048e4da8ca705c628dc0f882e50806479c3eb81230dca0bcc1ce886082471b740d98122867717548f9418b963e2eb48a08bba828313c4171814109e2)) (q (ReplayFast.packedGroup 6 0xb745cc412181c20c4c03b82130241038674c80e101ba0f540aa41d1828a082a0aac15f11460e12014c0c702aa315440d8721040a06ac2c48029002a0bac0e8843106f63f1c89381450d2640d40ee80e101ba15bc2b283d50a69074600a8337098e0742014c20502aa031c03b8ccb028a0b742c48029098e2e5a102c155062601dc10f8313018e0554102801505ca136451b4205802a0cdc1028a54843f332c0a282dd1476082e1bd82eb074d0556063831300ee315440d878702aa087a102c5850409055604681f30d7e332c0a282330d0e28fa063c07702aa00540ad80c7086e082c1a28862841701dc0ad80c702aa0054105822b864246a2105c76716b1056e2cc8eff1f4a18340ae853f0ae2037411581af014600841ea80812431031e0aa8015018e082c18b8377086e056c53944378b52057c28f85531fe60e144968f7c878316240f9838886ef031c0aa801504160c5c29e85ab086e19f41e082e509b22f7218bc015018e2d6c51c858906f61aec861881b103e1c843dc88af16e202242358513096a18b436c420b84160c5a090c1f302410a369508014843f0d1c00a420b82aa005406385ab0cfa110c10f8429051a30cc53482e50e02206440e877b041606ac5eb819506ee2b4a146c70f051a0f0210fc44300ee055433e8015018e16ac29e86c90782102418282e5043e13645938aeb0d7219d41078e4289b3315440c84d9035606541bb8ad689b30ddc50b43c18d921c3c1e0444382aa19f400a80c70b5610ec3878443051a29a434c81f31c350a3636e859903660a32221c5ab08761c3c29e86d703e63d1218bc1550b5619f422184d909e230cc53486c910ae0b9476e8451062d13c636e859903662d84387828c89b301dc0aa84430a7a1b245b28409060a0b9410f8b5902aa005435f8b1115b6083c71d44738a162dba221c6dd002a16640d985ab08761c3c9508b7d051b16a4744815f0a3e154c7f98cf5079a1894146443780ee3fb420f91c310421c9c404844306ea07cc52843858a3e0cd21a3c3ef05350d168e183219be62062180c27507de0dd434b80ed110a1e7434987750da10ab674483d702be3a642c48c67021e45b40d180810fc90a6e1ba885e841b3e9485380cd17d21e9c5b041d1977e2cac0e88b5e840b16c440f88210f721c9c2d782050a122882102c50907ee28cc52a8a4b06ea20220d0c20f235d059e1bd867e82b706ac5ec88a1168905068e183f1083e0dd477e411da38628da03bc2ff0282019c16e8077189a050408e85890b0e179414d81f514b9050603b811d0b063c242c282ff02b639240b38015028234820b3c5831e123924484888b0b0a162416e8a551a42332c0a287aa82b70bfc0d0801500ee04742c18f090b12161c0ad8167028208342e741678b56059a0adc5ab087607b40ad41a180ee047416e81550b063c242c485870b56056c0f68167a19623ea0add0cb1415055605a85e702aa332a08ec11d040a04fc0d08987023a081417f8067014a01dc0ad816704bb04fc3f9415b989a16ac052870f023a026c03b87d704ba056a05ec1f10fdd020e05e8513010603f2102c11d00ee0294653820504bb07cc0fa8970840b296c0f889dc82b705bc2d7820517e1047615682ff002a332c2f3811d016a05560ad81550ade097208ec2ff055a00542f385730aca15bc0728ccb0b3e0c0421b81b30b5604e478085330a6a0c6419083eb05020f9c08e846f0a3203f2156cc4d05590cf609c8902855b01dc05281a104f328240f98ab284df1a749458efb0195052e1f88768814b0bfc05284030752052c1378617237909be0d083a905fe0b74096814b0dc6100c2d582e514fe14f438390890d721b2455483851cfd052e1d485ab029645dc1378707252509be0a5917703422b3a0a5c2ff04de068413c8acf05fe0b740a58275025a0ea40d08a0903560ff42148619235109e617f826f03422a32137c2dd00290686626826f00ee07b40f3842b0b56073c3b181a114ba0ffc3fa82ff04f2052c09691a90fd20b3c40f8d210d261ee42d78ceb068909e62d581cf00ee1d8c0f681e7034229743fa82791032207c77687b9055a36a4690869319d60d1a13cd0c32242237c523847314ad09be17f80a50342083617f85ab05ba04b429e83a90806073c383908922ce0f5c09c892b0d3a09e20d0c5e505fe02940e7814187521ab48f3826b0341029616e806680ef050417f855d002a01dc05285cf0c5101de020882d00ee162405282ff0aba0054504407785fe157400a80a5008209ac09680770b6505064168040814b010441686610282029417f855d029623ec2ea85a282830bfc02083a9080645cc05281390aba04b429e86610b0e162430082f3085a414c48182e504f2299401d8c3f22be09bc47940a5814a0bfc020882d09b2479c324826b0d5a103c2ae814b084e06b409c812d0a7a16242fa814104ea1a0c1f8833d0f361e3c106918c8283088c50d40a585fe010441684d904d615740a58427025a14f40bf83bd0b660a7406787df0fc21fac0a88ee90e8e1c9c2788683148e050471580a50bc113c6020882d04d613c450d44d985fe010413591e70d5a157400a83a90343425417284d90341198617f855d194a052a275c6830f4213aa278c2ff0aba13c40a5462985fe1574096816b02951806528822314e5177640388111dd2) (ReplayFast.packedGroup 6 0x3dac52d802f00060b6451b80b70b56128a017c0b7005e29ac00182d90dfa28da05bc0031ed6296c13c8201000602dc16c8a37138229aa100c0030e9a296c001874d040209e60f6827884031304001874d0401085e1d082168707127c2f44377813614e2151c1751b4d088e0028222823f0fbc08f4027804e0a8a1b5c1ef07890d9e6688092869704fc1f04321895e0daa18bc91501250c160bf804080cf0bfc033429985fe04b211ac4c1046904fe0bf813e84831b74378423388261a82111c00908b5080602c800300520b641fd85870d361b9c403811d9dca047202cc05903e62fb40aac1f3005e2fe202cca6b14ee00be94e800280530b6400a400380520164001802f08c60802048c5890121014623592990382043c04f8051192a17f40aa421f9f92150a100c2dd162100a6017802915190166017802900b2079c5464059805e000c8b98a2680a332548eb85210d6100be0018051034a00bc02c81e708c60b7410042138962334c25a41a581120b940d2405980b21b8c2d5870700a2000c8b9807701120b942d681a50cca290c5358a1721aa37120d2c51308d6124a02cc00322e629dc001805100b2000c017917314d622cc3bc405988120b94111405180a20b940014051805e016402881a515ee079c58484a915fe16642858212834b00bc02881e700b201dc2d581a5174a083c3838dcd186a0f2c7f58d8b21563da40fd41a5805e01440f380590b5618ec383862f1c2101460019173142e01dc2d68077000645cc521863b00a10166001802f00ee10242cd9149043e0ff40f38233034a079c2c48059021e24e42158389074609045814233843e18ec5d28ae503ce18bc702421fa2e6087c5214051a2e6014210fc63b22e6285c028c20f0bf6298a017c02904662b3c10f800322e62824028802f153908ce10f800322e600a403b84090b3601445048a9d035609d414c8aa907460b948a48a7f041e0e44714422381120c1423585130c3618d425a421f80ee00a455141a5841e0e4441c40a19b16415c0d4405983ce0d9c2d9405185ba000e0288b31000608cc099900b017201641a588da80b301dc014823300a20164001844701424964099900b0b661f847769141156a092c2fb41678c5e083c10f40a1a4b22e5c38f8bee80b301640509141101e1edc32880030266281c80540a180b201441198003005201dc05082bb02ce0d2c5f44167811201dc001823300a22e5c0b38bbf0266402c44081a28143081c5cb4059800608cc02880590b560c84332871100aa3b1a02cc44717dd01563288bf880a301640288233000601dc1908377034a161403b8fed03da088c3d187b90b6a143402a80a084470c5c0d2c077083a07b459086911dd204cc8058edf028a069458d8223162a1cfc0d783730ada01ec15943779632219c5a04055811204cc48181a306e601521a5c13318be0694805846f01620312190c44700050166028802904662a1c2c280771502000c2238059151d0c5e20e81ed24490a360b28f04834b04cc28f81c9201606940d183cf016201ec057405180a208cc001813318be402c02180b111b60314451411f883247ea028c003023e014496181332016111c2a2824b835e2204125856c80a300a41198003023e111c099900b00a201dc29685870b0a3d145d74051813e01dc92e8050823f000c119802900ee07b409984472016497404f8051851a014408f8abe80a3047c55086b900a10a3692e8acb225a207c3dc85af0a122b12131c4151c7a194c22742518eae227a119cf950005087e31d8dc8835f055c0d74213885616240d58f8b0b6a1d443ef87e109ee098c06a411f8ca21ed48a040a190ce2ce202ac145119d000e08f8213043e08cc2c485b30fc21d1c3ef8ee900ee2e7448c8b3103824a6408c811108563e243f691e923ca028402a800309ee46242a086850f2508ce08f8a5a843f047c10981e714b5084e014811f156508061c78b7683f72ff42548c0a823f07ec10f80770402047c2c48585147e084c2a585b6823f047c100c029046616242c28a0283f7087c03b8251083a047c2c38589144e290c53b855f0b6e14142858a63011211ac30d84b50c5a0e34912879f0e421b6c3498871255a1964411411f8b661fac39387e10e8e107414e81fb02fe363c100805500ee286445a8ee124e200b407f811f011e1352128c02904a216245044251843e08ce01484a4843f07b401482788427107445d417b82f62b0a102cee91dca247a100c3ef0fcd070e23785372156012a0aad02b1ec5048617583751f8d031e25b838280b3142466e4029818e03840148059024205545eb87350419055625782dd17810486063831301c20164014820100ee2f3c5c68b25149a107c1c681f315bd016601480c700b204840aa81c304033e94306815d01ba06bc1ea848b0041070e2c48bd113562d620aac4af05ba2f12090c05900520c4c09082f10e6a28741288a2e824312bc16e8a4680b300a4063841f07820c4c146841f199612bc0a28a4b22061eac2ad4029818e038418980770052222c2128a71035604840aa801505d60814109837b0d76430c14c820b1032206c40e881f028a1d1c3c387230f7240d41a580cd00b2070c3d38b0e838708041fc80a904ee070c42987b1115e185447e421383562cec4508b72840b06ac59688a116c1055666581450416))) (q (q (ReplayFast.packedGroup 6 0x29a4794430187be136c5b242d788c6000c4da42958182144c14a42ad8e9a04fa14ec3df135e25bc51742998eae207c881429588e212ec8ec846b0ac601f423e8332851f3d3402842798d7249920e3cfeb1b16071a12ec4312105087632b87f483b32a8c65e8b1e80d31204845806903b107de1f381da82d71a744774169935e26ec91f89a082af055c7fe4123a30204fa06cc121002a190c090801512de014406c8a7714b628dc20491c310320b943ba8a1707260dc43498f270e2e289c32483f7052903661c583ef03ea036439e8a368243000c04d8015138a041616c80768137026c0288657079a3d3429e800310de07640a281b907c6048204dc09b0fa2048c08282dd0136000c04889b48137014400181691e9a026a0b4c16b020a0fe40b4416f8e2a269a0b5c16b02dd05ee7a289de82df000c7a289dc82d704141fc812302d3000c4fa840900a2000c17282dd13320e444da91a906e2206434987751e4e1c5c4d386490529048e00187f2820b000c4b840a5800616ac3fa80a513f904068c0805081b3138c2c48f5118ad00be033802f03ce258a04dd1810e9a0f8c0804091885247da028c003013604fc4f78003027e024416e8067138a014400180d9027e0c5c28189f4814b019c16b80a481b3024416e8003095603640828051000604fc3ac410581b204fc001858502d626d206cc003013604fc4f7809105ca000c0338051027e127c87d8f49013e03644d889bf1326268c8d483f70995036600180510b0a04fc1b381688123024409f8003020a036402089bf01363d144f4410580060364020813f138a000c02883ef0b0a10ac09f83671f25036602881ed01230144001813f13ae16141bb850902d10146001813f130e03640918003012204fc028804112f625f404d8f451305024604880d98006014404d813f07c606fa048c00300a2010409f8091138a000c09f89dd00060b64082813f13d6000c1a5809b027e16cc3f0874718420362082c13f12e103667a289a480a304fc0018051087605bc0dc81f70eb61ea44c38003027e27ac001813f01360b8c03b810506ce0b9406c92b30b8a027c07c80eb01ea0a6471a903508ca11a403684890c760caa082c3670862101c0d882dd05ca0b8c36e8f491c4a0f8c07c810507d6412c2e585d30d960ecc31a8e6882df0144091c2dd0123000c1a582790245014602882d900ee05ec001809b027e16ac048813f02ab000c4c3409185b60b641f18ccb075a05e41b38145043a27140aa80911fce083c7188e3501f23d243864091932a26441a3898e80a3000c09f802f02f6261c001924b04ba0b9c09f85ab07c605bc0288091053a0ab4080841f0e1a0d3413a8651077613ec670828f0fed0ab64d08347133d0a764eb8347139504864f789dd02420bc214cc9f5099e269a13cc13f06ce2522048c13f012226c20b7c003249609741f1809b027e3d24712809f021e05bc4d989a5060227320b7c00307c6019c04d85ab02dd097609f89dc838327640f9896c82f7000c12e416f8e1e0ec440586b923d505564d289a10242267a080c9a913a6277c1f8829a8123026c09f89af136e266c26e92b72281014604d813f136627644d289f10842107c4e682750ca219b2017c067002a25ea014c6751539007e5ce822d1721000e00182d900060b8c017801f00520f7c0f384628053007c215802900a200bc2d5870f000610ac0f3858904f218dc0b78f8b00b319d45b24051805e0fe40f388e5071a04043cd879d119e1d1c0e04029803e00bc0f38090803f000c00f83df005212e42148050805300a45514051803e000c014802f07822aca00fc01f053200bc14e81f308361f445c2401f8532016400f8ab30b561c3c33e80511c3603845344051805e055479188071dca42440284155805e05545f98459074d01460708b60803f0a6402c802f03e648943ce874705fe007c2c4805102f5016601782ad1b2e0162156c3f90b1207cc3074299853219ca0bdc38d244a1e6c3d18ee50f7200bc3808a69055a05ea14cc02f03e60a6414ec42916c90a6601781f3000616ac387863702de16244648b6484f3118c46a821f16cd08361f385f28203107413c401f80060b6400182e3003e2d7401785890202079c1c4829903ce2f941f08ba48203007c080412d8cfa19ea080cabb07962f9200fc00305b2007a05bc59b0a6a244c298401f816e08340178589000605fc00f810100520f7c096842908a6155c5fc41018b1216cc3f587270fc23bb490880599e462fe200fc02f00060164014801f040e055200fc003005e016401481f3003e1a6c080918e841b000c2d5870f0c6e1b8c0178589003e01642d987df0fc23b943a3812d08560a741de9121053207041e28b9c83833b9446f915d0b1206ac1fc81c12532080c016811101ad04b62d987eb0e4e1f7c7728ab3242244b40968aa280b307cc0f38ab2803f00bc2c480030052007c2d991070fd61c9c908820d17d9007e01781b900b207cc00f820d978a00bc2c4850d0b5e1f7c3dd8fa5041a033423c84b709f90ff62318b7087c316241f9838d08a90f2e01781f3000600a41fc838d1e8a0ab42708f28878b16241f987e681af13dc06b80d10f8a1c742a086850a390e9e5b387a717dd0e3e9128f0b22dd09e61c6820183da494a00fc50d0b0a007a05bc2e3000500be00182e30006) (ReplayFast.packedGroup 6 0x4a5a088c5a51fdd04060f2841f0356163c9138ee91dca47a48f288df22ba150427b87c481ab404c0a98dbe812f12dc8e18819103a207c3e087230eae0442018c00301aa025c0808025176229bc60c838d1e46201c40987830e4e18e40768ac716f612bc6658bd5006248a2080c097023a439485c867d0201047604b80d5083e2ecc5388ac9071a18e43cd811d0c721e6c0f28adf045a046c5eb8ee923ca03348f4814507e23ca433586b3130a407c77491e5019a3034102851508bd04767728a6922b9025e001809702334a8408c90e50d9242e42ec85910cf2120408e4121a17217642c88679174a120433e8b5108f219d474f411f8d923a8208cc0d52542290c20f910310421c9c551841f03ca474204dc181013e189c04d41058f9e42d460540d581aa0366001809681ab036408280d482230bb433a80db060503563848bbb14862ecc2c7912d10324a442c890b7154615bc0f280d4820b0364082841f2542288c5a2858f1e62079454490e521662c92082c709252204441c68709083e1ae47a29103103616443908fdf0a2e1fc48a98ecf0db239d434d86c90c5e0e9458440d981b2041408c411d883e1ae488188210e4e3a8451e8b89169a0fcc4044119800600942ca841f14862ecc35c9103103e1d5c08c8aa308ae0b645a8411997661764872867909021b247508ba4820b04149508111959229c40f2846305b22df2082c00305b2009433e90e52542040653486c910f63b2206cc0d9163d03a62358c970dda14c206cd2a11685035e49f80d38d261f6418e8ec0817b141c05e8eaf09323a2a05ec49d24e902962d291588137404c29b856f09be16f203bd26d1a0a2bb2033c69b07f610fc78e856101a501468d886e680830fd442f4031800646e2017d08525050056175837b2215000e018801503e607b40fa8003005e01444ad896d0bae25846258031002a07cc02881f5000607b44ad802f12da01044b190a7023e2592028c03100a200bc001801503ea019c07489ee80cf00c4001801503ea07b44c3402f800600c400a81f503da04844c34015802a0b740334015805e01dc0018031002a07c4033809b01b1019e0018031017a0052017c003006200540f881b9005e019c37181e70b1225e464480d680ef000c018801503e206e4017806703ce0484115897880cf0054001803103e206e403380770bae048416e81c080ef00c40dc85ab05ba1fd2033c015000600c40f8807700ce029406cc2e3006207c44e8803103e204840dc802f0356430c1058819028a09744d9819513490296090809ba14e27ba033c031002a07c400180770242019c02881b9035616ac4ef89af0e1e070421491c30c6e429c40c8169139101de01881b90705005604d800300ee036416e8587006204040f58105002a0292082c1050202190c1a28a35214e1d9c5164105806204041a281e0820300c44b08345005d036652d8077851e040406c85d717e2041409f874d00ee2e7408280d906f20f8c5e241058202036400185d702422762080c28f01362d9433e85ab0dc61c3433a8eca81b3000c01889dd03d62aca055c78d0ff61ff4772877f227e1bfa04dc09b01560b740828101002a03641788a7103a20972082c101214e036453841018062000c1c140ab94b6026e147810117f10106001810500cd00c60188003008100c608e82dd015600c404d84f5173902ae00189c50137047416e80030136202c05540d79e8e262204dc11d05ba047401881ab0b120fe42d987df0fc21d1c94c81190222030462d87eb0e4e000c06b809b1856276444e883081af48444be40c19dca3ba421591e523d2457446f820301ad00c608e82dd0061018e031904e8063000c2d58031106a0472018c003006225c2055c5ab240500c6091803102aa0c1405580c10b0e2eea055c0ab006205541828b1e818303041f888ac81830a3c0188155060a2e72018c03102aa23a43d187b9023a04fc21d838b0b56048c386813d018237a4567413d87c6307c6f282db2329048e091815481830554018838b07de465c3cd8ee522561acc794866b023a107410080cd119e051421d83050b561c3c21d817f130237948fe83b080630a3c01840ab855a0552018c7d100620554182817f0b561c3c1d8880b1ce900c60aa817f046a04fc08e85ab0e1e2fe406080b5066e06e4158826312d238f4616860904721a4c297813d066601347498d6906c636540478031015607fa0aac10100060a3c0208155138e4b0c4dd4155851e0554001817b083e0e3c4fa417b851e014400189df13b20a5410389d482ab000c3e8817a823b0b5c08e820902aa00544b78a36823b0a3c16b8155002a0a74474879d0e8e316c180811d0f350a7618082d702fe082414e430185ae04fc0aa85ab0cfa0c048c0870d1c3603a4534430185ae04fc1048155002a0de48c08b650716107c39f83e316b50b5e00189b5041319f433a8e06825703a4095415580060b5c0aa83df12f208244b789fa84130b5c0aa800312f20f7c1478a9307de0e2c0148f2882ab0b5c0018067154608240aa842905ae00a438088191d0e2822104c00300ce0b5c551815505ae08241478ab2841319d4104415582aa0b5e23183df05ae25bc1808463146d0c0623182d707be01441478301062e0a5419588d70f461ee423985b686570a3c5b24317851e0f7c5b083ef0716)) (q (ReplayFast.packedGroup 6 0x47a082c2b105f227d453b9187031610ec0f582f11fbe054435e91170a2e04143c542f9856214f421d830b12e200c41ae8373072e0be450b435d887614f4018835d074214f409c89030352298c79d8e6486bb10ec29e8031035a0bc40a886bd0b2204e47ef85170a2a298c53590b50b1612dc3e492a50f821a4c560430b85620d740c5838d06ce07ac17881510d7a0c2a1b3c43b22f2024a1aed187194e024a158c209055a20b40a7c18b004a0d1420e8f952496082c89d8294808300e4020802506022b841a24041807201045248399029e389408787d519662a320a7c3990ec22b3c20f86b922a61a6c1b840418ec2282201cc3670082053c21a803906ba0de40a2841f220642c494b414f86ce0bc420f814f05621ae488188b91036298c3e590b485630dfc0bf86bd0a7a1b2421d8c4d076239ca020c367217201045c28a7724960f8c6268b4b06d60bc2020c43b0e120e641b3817f07060ac402082f0856342e433e83e30c960ac21c1c53d0d9210d401c848706be399c1f1837988f222e4531436782fe14f421d8209004a09743888c4d07c60d140c582f107621a6c1b34377804a0d121b8cc4d03150db620f908e86d705040c543678d7a39fc7bb8e7c866b0e4c0e54331804a1c1a17cc0871e010b1e2e18fd30b790a6674c83350ace03cc7df428fa19a3fda142cc330df1098e2c7856f0a6a1774897423f804a1994386834b1c29072e35c830a838b16442e04099836632042c082c70c8a02620dac2f30662446a0d8c299250d05c616e822a82db085c829410990b62b0a05cca2721aa29aa006c4d3021200340b69034801b003405880b905c63d342bc83e702da34442b290370206472c07c802505ba19f4001834b0cca1caa0b6c0eb001b10c420381c50396159468881dd01ba00340978178821315e4203860d021207140e585651a2203741f480d88213183416e82e5086202e42b680bf016205b408482f9050a176c2e986c5047d04262188407036205c468881dd021200341f5856b206d05c621884070aca15cc0da903682630bcc888813110d610340b8425d87320b5210dc0bb0435092e180820903ca0b52121c28f0486098c12e8795049502be0ce80ae86c73e6c11542b1946e32344da41d988661b0c293418b8562062c55181211776007c3cc8b9c83931c148a5401f82422eec21d801e82430ac40c58aa30392290c2bc8120839307245ce817b831605ea0e4c09b138a07246468bb283930ac48a586e30562062c55181c9148615e438441c98136271415881c903de239c5ce41c98372026c371818b15460ac48538b9103922e7469c86bb1c1624bc7eb854d0b2231620e4c09b138a0ac41b5836d0f39026e158818b1546169c04d90b683170ac40e48a430316078c0f289c5173a026c877418b83b2062c0ec8b9d03920ac41b189c5229600c21b1c2b106c6452c5d9436383b22e740e48c8d1485076617181d88007000c904402580060092049c00301250d36001887280b7000c02d434b800647821a3c003139d0d160018c1c8657000c287431d80062f2a18bc00318010c160018c1683f3000c0fc430380062ae2180c00315990b5e0018be285ab000c5fa42b180062eda156c00313e50a7600189e2852b000c5a3428f80062c02131c00314f909760018ae88497000c57742438006285211cc003160908d60018af48457000c5c0420b80063042104c00314e9081e0018bda8403000c60441ff8006301a0fac003124907ce0018bfa83e3000c5d141ed80062db20e8c003166907260018bb703a22e742cb8c51039207660e782dd16a219d40ec41d183a207c40f68bb283e3000c8a58bb683db000c0f88b51176e165c6288b1f07e207b44e284e5072a0b6c57241f180062edc2cb8c51163e07b412189c483db07240f68bb3011a07ac5c841ed80062edc2cb81f08393000c5db859703da27140e48bb303e3169404d85be839307b44e281c903d7455c099824a839307b44e281eb163e2e440e4841517761bac7ca8bac839307b40e489c483db000c0f58b1f176e165c0f48b9d21b610ac0f685c105ba16945a88bb301b619d40a6877d05d907b60018bb703d22e742158f4d175a436c0f58b1f0e0a2eec3f48ff7176507ae0018a49176d079e215836d10321d4c46f81d303c31acc37a409b813645cc0c541d18876062a04dc003176e164404d8aa30cf23efc1c290db00622e7204dc003176e290c0c5870521b62eec7fb891b0b1e2ecc16782e301350706223870883171c2400fcb9d083e0484551801f1766440c40f8757250e27142238030803f000c0908aa3173a2edc2d28ff70a3e145c0c589c5088e290c00f81e502ca30a444d90fd11221e6c31d8ffb09062b948d586388317000c5db85a5173a05fc1cc81e908c630a46ef8b510f360edc8cb82d507e22c7a090c003173a2edc85c8b5102422ecc85380e110160ec433e8d6a8243000c5db90b916a2107c29e9103024220844e28727073232340768a4324962c7a04dc0030d262edc38490db1fee2ecc35c809b100e3b9446f817b82f62a8a04dcb1f17760ffc0c58f4d1486163c623864901360b745a8409b80063d345218bb721b63fdc5d98591235220643a3809a82f7000c5db8169a1b622da0aac92f1e85054e09c813f8d5a14d209ec1ef03c62aca091ca5b03d2282208ec7550f96) (ReplayFast.packedGroup 6 0x18e20986551181017e031805e839739445e1829f075e14cc1a98357126901867df806081cf14541114009823e06a408580c305c2002472881ca80130b84171810b01860014000811f0352068c412863b00120aec05d83dd01ce1a741d0835b00623eac6b28d09233636aa0e4c2ab0cbd039e31d85a50a3e05941d78033081605841578917202e3dc46128cc9092a32d2004c00105c6209408f80010216030c05d8005000e0f7417082d905c6039c07e8515001207240e5cbc3059614cc34586048393068c0d4804b039214d41058f410395082e0b283ae83971a74018835b19e62bc20e4c51f0a521a7431d81c586be1bda004c005034606a400483a110a205f20b0c3e504fd000601280008217166c2c8800081870714085800181b20bfc08f82e105b20b8c0d481a3074218ec388805b0f2234fc7088dad0002394400d823880030a1c26080c3000235b2085c11f0352042c2b785350a66180c23b8515018636fc1ed85c28217447c0c8811f05c219a431d80f301f2447c0d181c507ba0b8c2bb857b0216148428f8921211600841f3816100d6072c20581c88397047c0d1810b0cd203e40798577124200840b081a905c20b8c1d741c9806606a41b98e5103920abc9308f8524da0aec6798af314f62bb457384c31421072640b891724da1b1415d8cf31c16327c57941c5823e0b8416c82e3004a18ec0d481a318c219f4494856f0aee042c290851f0cd2422c07c80f3124200840b0806b0d920ebc315888723cd047e03d8081011203ec07a80ef023e07142ca84130cd2059c630856f124202dc1ea86a8838b047c07d82e31fbd06c62b4903a82cf15a47e0415191ba3fd2095c3610f21047e06c808901020b84171812b0c76047a095c3210692081c1bb82d504720c141fa8282823f009404482c105c20b8c08f401986020ddc12582d5003208aa08fc71100b6092c708411d94b6031c538406983c601a408ccc4d041101a603481e903c6436c2a4406980d2078c62682091fee29c2034c1e903c6019c03483310a921c1408c8c4d08561fa41718a268233313453b406983d2078c6268a5b030a0b741788da3146d019e0348ac3023a30340338093207201a4561811900ce024c0f1811e80d30474606808d17da082c21890b905ca22e4034867d16ee2bfc5fe863b0cea11e43178ea4823b02345f6820b023a0a3c561411d823a2f440338093025611ea08ed0a715860474095c20b0b4a02345f680670126078c53590db114904760468bed0232047460a90a7158617bc08fcc4d14d5047610585a5011a230c5f6411980ce024c08c808d17da082c0a28d391586053408e4119811a2fb40c5811904161c1460a806701260e4c0e5811d91ce303208cc119158604740468bed0416436c2e085a5181a0b745bb825105d904762c8820a823302345f6820b0b4e436c0e2408d80ce024c105808d158642e45bb811914d6292459f91c307e21e9441080cd0e4e077c404803f0e750466105808d158642e45bb86750cfa019c04981ef1c0d0236105808d0a2e047460685a500ce024c0f4841f0a3e04646148a6b0f363134333818a823b2ff40338093029a4a1c23c811c811b082c2c88fbf158602344528a6b0233019c04981e9191a13347268c0c811b082c20f8067012616940d88c0c80cf082c033818b230e02340958119023d04ae095820b011a019c0c59187023d04ae033818b025609ac60a412b811a2fb410590e515861074033818b230e29ac371870904c5023610580670316461c535812b011a2f44872916b158617bc60a408d8256082c033818b230e29ac0468c0d1866072456181e7182904ae10580670316461c08c812a80cf019c561815104160a1414c415182ce10ec17f8c0d006206e4063406785fe059c0a8843b039e0cfc03384471829019e0b382b117a20dd417f81510876073c19f820b14922cfc20e806685630bfc0b381510876073c0f5833e82cf082c5f68167056229ac2cb90db1fe90ac61058bed02ce072460a8c331586169486d8ff50ace3c8c7e4842b100e2f44772816523ea1bfa0b3cbed02ce45cc535416784162fb41588bd122d63054872816715850ac660682eb05622b0c1bd82f88563082c8b98a6b21b643bc158870518290be610583091a71087e499821e8563082c7fb8167926630320a8c18b04160fbc0a88a6b0b2e292459f838d018e30344238ff51586145c5fe88cf028a427c5e88891038e059c57f41518876062c0dc803102a2105c20e8e89158505461c6820b0b4a10ec1fc843d0f36054414c92411585047e5f68bd1023e062c84f833f01c200c208fcbd1023e42945f6426382720bfc105859107e605fc94887d7216e2b0c1318c14823f2f441058591067e3efc28b85d9026a2ff4240811f181904ae5e8820b21b61aec1d4833d1fee3c045fe8c0d0d923cec750411984164394561833f05ba0b8c5bb87cd167d04160398d3e818f010406382ad05f2024c28a9181025604144c340c78232031c10483130601031e08c843b05620c4c2238f95249631348ab8acf1fbe2b0c546818b013e141406342b1823214f450490e50bb222e41788481023e298a08cc0410a7a10ec0e7810505621654223811904d604e40a991e70d5a15bc29b866902a2447c2ff88170d3a068a17cc04112e1054628b82c68073323401c411f8d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x118c4c34027a12629fa00dc4911a6500666cd82571b0d005e24e832e8023009c196400185b20b8c00880250002000c33e870d1c35000600880d9081600041718017043a024c16a81e90601005e008800105c6006400b82ac80330044171802505b2000c33e870d19ca06cc06c840b00020b841438ca72366314405f90f5025204ec13d86310aca093c45f83470256464c8e58e7b1cc203f46a38ead064e0c8c28c8edb1c8a12242f8824900a5005e16a81ef04110046008801b05c60b6452480c3002e0064014805907320ee43cd8ee9250e3fdc534401185c60b641708a490186004400b801901f603e428a85170c7642f44798f6f00ce19046798073054e33e467484c91a01006e17182d905c2000452480c3002e006406e80f31006016421a83b50732377a00cd0d703de016200bc0c3003216942d3801705c62924031401980320b6433e80111d1d006600c80fb0189006600b82d90cfa030c52482e105c6006400d8489092e126431d8d3c8037347c00d401985b219f4759801705b219f40618a4905c20b8c28b80190037298c0f78be4803318ec69b849b1d79005e16c867d1c0d00461718017058e006402380170166030c524800105c20b6417185730aea169433e801b00e20dcc30387db002201e4703802914d210ac4148ee90f360ee402c4079837601e403e40118002004412783570d0101f669b81871b6e092412b8db91b7617e4804407180360b6433e85a50032005c05980c314920b8c03e80711c0e00a4534814d1b6101f602380010022093c7f1852f01fa102c17982a5065901c60388079805207a402c407180e239ba00dc0bb003501c60c48dbc80370064297848501ea005c0b380ef124216940598c530aca030c524800105c20b8c7ef8413122601f417a83b700c618f200cc0170166030c524800105c20b64171801b01de025c5e180bb076e254424286690b4a01c431080790376006203cc0e700c701e403141058ace4172073c67d003209541ca80591c1d025e00b82e3012d006e171801701860b84000801b012f1644334856f027e3f7a00dc3b702ed00666ee8ddb09e635da00bc5150a2e3dec07c80fb0166030c524800105c20b8c00d8019008e426429584770b22172c2fc80970b7200cc0b082af07a6102c2c08143002e12fa04bc5911c1a06ec3f880970209006e28a85171ef603e407d80b30186292400082e105b20b8c073881708ee16442e485f90c063e4408585bf229615bc008801b0a6a316418d840b038a0cb2085c4770c06164440b8f7b0b7200cc08581770b220edc93e8708821714ac7f181610d8d039e023868902ee3bbc8a583b70e120f6c8f340b3800206cc2d380dd01f203cc28a85171006076c7bd80b3086a205c2c8800702f2147c8a58241202d03762d380c585c60b1a061c001012602ee28a82e318c23f7a059c3cd20b1025e0b981ba8037006c0dd407983de0472031c13d14b5018609e812280b707bc427402b8c76016c708401982ea0a8c67e81831b610026301880080030b8c000813901b2002463091788013000409b812702720364004819b005604cc16c82e3003200c4025c06714b62d945598bf10356163404b402b8fca3e8200cc0010012066c09c80d90b220b8416c82e31fee452c2d2851f21fa155428b8625075e00cc360835506b2058433e8709046615fc0154009800204e406c85910266049c09b811f05c20b6417181a7001200c47fb851f107e057c062816302ca145428b827d047618ec4638d0500962bdc297863b027249b47b880190675012e85082af0826019c0c58b09068223fa004c11f000204e406c81a705c20b64171800921ca22e414c8791077e1b245788b65127a2f12004c0010272036417182d905c2047c0d3800917f231842c8801917ca145c476804b0cb6402431a890515e219f45f886b900b20932025c4b3096a121c017c52f01ad006620986dd0b22049c09b8139091218ec489926d211601b40628165068601e40db86a3005d002606c86e31fbe145c079863b104a2f940c58af116ca2acc7d5839101b63622000c11f0346012c2c882e300c216742b482d90002248406e80188003012c2c8859d0002002416c82e30175018602585910b3a0004004811f05b20b8c05980bb0345012e0008009023e0b8416c82e307ba012c15480b3054206a40d183e7061a006468f856f0ae615d429a843907d60c641d7404b8002002408f82d905c6012c45c85171a3e06a40d18ff701fa15d4106901104fa23c41ab802b1fbd012e025800107920f74004811f05b20b8c06c833d03460e84031806124fe14d429180bb001e248406e817c81770f9c00c4061804a0b8c06c871105b20cf41d082e10f22102c08f86a720f2018410683e701fa090c253801a80c3003c00b827d02fa0abc3f2891700c1018e06c8001067a0e8408f81a308160094025846d0792002416c82e3026a147c0628535036e09f483c8319055e10e40e440618bc60272025c3dd230a14cc2b785770002347c1718009023e0b6402580f3124207dc00c404b842603f2004c11f05b2001c00280bb08de086c06c85910a2e0182000c11f05c20b64171810b0186001405d80010352068c07380090dba104c31d867d0396012c23a8063041608ec1d789090d92479c24082f70c56221a105c35b02ca0d7c240862b00bd) (ReplayFast.packedGroup 6 0x96416f863b01a502363f4911f17f900b66058079057600e43838abb001a00b203cc079011a1c1487282bb0122026c1718b3881370aec04d82e31509026e0068a630bde249c10f809a812300340fd8a62811b01e40f9800d14c600040e88025040212a415d8c33062e45044038ee523520b740f6407980f2023485382bb060603740fa800d14c617bc10f81f0811b01e418b800d14c6023415d815d004a080416e844d03da02440f8408d80f20374046830302ba1134000815a811b003453185ef126607c203cc3a30b261c1428a90e51fea0b746018a9505761ae48818e0b103202d47a1855900f20ff455e40799dda00345318f03217a46946f1400d803e01e415d800d17c901e600f8be5000600345248abb166e091c8ba404188f614945e6403f85922612016c1e714c5007e00f803f1575007e00f8003005a10ec85c90a7217a19f45e6838513ca0dfc6f183b1207a04ec1f98a62803f000c00f8515005a00fc55d80410126439401c40418082300a01fc003003e145400e808c803f000c01f8c0b003e27948a88041991a010200fc0030b2a3fd4601802d00723d14135801e807f000c21d86e31fbd00b600182bb007e00b453183f308760a640188c03027218cc89e8af6807f0314016c2bb000600b420a803f179a3134073402d857600b41f18bcc805b036435d8381066e0aec21d870b005a0a740f78a63189a0ec403c9220805b00b421d80e1062600c2016c43b0e161aec1c0833701c200b436482930469036606c82ba81cf00945248897174a2cdc0a08b6e81870bf4384401d803a023e0008b36803b023c073879d0856073c15d802504024504254880d14c61e0400e91d105ad00762ce8025189a40dc8b982e503e201e4087829d003a08d2047c0e70f3a1d4c40c81cf0576030c5318c210e9e204c8a081cf057647a40a2842b22421bfc359889b180a023c5f0868302962dac16d8af2811f073c15d8f9b011d030e07380c281cb169492040c3839e0aec3a991e9028a20642158c4d01ca03b432887e907fe450406186ff101e1acc3bb889b17c20b7484d844916d503b63ce8753039e0aec5d392111f3601c2073c4c1039e0aec3a38eed1842298c8a080e71dd21e6c0768c4d088e024c4de903917ca00940e782bb08c6023a076c2010eea073c15d8c4d174e0fdc9088be700e2426c04f82e503422be2073ceed2282302c0e782bb0e8e308453180e5839e0aec8f48145004a3134223818b13ca0e4c1fb82211806169444d88c30d660db45f240dd804a0802047c2dd0e0a452c5b5407196e20b745f3402d872e091421d841f01ba301418b892307ea0394220879b1dca16440738ab7005a430c5318071179a292462681eb1742071c1db8f3c805b0fd420f84410f363b948ae8ee9190e233c3ce8eed0e8e46ec2c78c471e063cc434685ed0d2a00b408d844b0292051c04786b70c7e1c6a073c3172172470c5b540e581ba30141fa8317083e0e5c15d90b922262daa06ec39701ba210410040dd883e440c410872701b20aec80640d988762092062ca6303de2792061c41d09fd02fe2b885be81772abc0f18a56815f452c01c407194be29245994063857600e63648bc91c1500ae85c8003815e062c01c82ad00c6000c16a81ef0231000e015820705ca08e416e800321860a24115406388c200e4156802b040e0e1c015820700c60c1403883010b76175c1729165045608e4114869f1b9d01c601c82ad005611ec1034063805614f41a6403981b200ac103803907520b5420c837700c6082420083732219018e0578370807301c40b880390056081c031830518aa2064776807106ee109413a83ff0dd6019c7a6820903563c0c38c81950d260ba40c5840321d501c61bb8063060a00ac10386bf084a0b541fa912b10322074410877b0e4e01c41158001052a0a6c13a86eb01da062c04684ef041206ac38c8003240d01c6000802500c60c1401582070d7e0b5489588191dda0ddc05d8209188e1c3414a834b02020c046658071211607fc16d847904720df473340bb8056081c35f912b10323bb416c80c30529018e015820700c608ac05d82d5017e0b6414a90af01870ddc8a08f95011902fe16a86cf060200ac103822d041102ee0b8806380c6033474c80db0601018e3d2803980020a52015c02500c600ac01c82d501760c0412581e9055a04c40a740bb85aa00ac8538305018e06e40f782ad064200ac16a8031214e092a015c0d9007202ec1048131005502ee05d82d506ee0bcc01c80c50602107406180bf23d2237c0a286b30f5a0f3444c8874818b0c84015c02b055902fe1bb88191dca02fa015c0250055030e1bb87531dd202fe44c922708160a5205dc2dd0456100c1798377007202ec180800d0c16082205dc001052a0ddc2f7852504123bb47a6914100cd00e605d80c3055a02fc01c82d4817f02fc15680c38742036205fc0bb05aa009418081e90056036205dc39d01b100ae1a2806305aa0fd4388825d1bca0e7c0158039060213948cb83050f36108c774823f05b20d8a01cd0a700720c12057c2ff01b1006e03d80ae802f388400b801b1a5502d62e692ca81671654012409780ce2b5c3288b0880fb01f43de40838c2608ba03ec343008e3bba03cc1f10d360802039c6bb063901c605a80e51996020c1f3406381b21c1c0c24053936a)) (q (ReplayFast.packedGroup 6 0x436c02f8001007e029c13a87031fee2b2201fc05f00023d3402d80a704ea0b7433e845105ca00fc33a809b1cdd029e4d38a8d144e078c231409b930e0e6c53f408b856a0adc15f407996862a346d18b2680d34a2c07e405f85ba000c02d8705170a000458883ff21b63fdc5be8069153a10ac3f480671e9a017a034c1690005017e51b858f1fee2df435c8a9d00be237c167864910321a4c3a3807880bf2df454e8a37257a448202dd0ef000500fe35c8826804b30fc82082191ead008e01f82dd05b6000c0008067004a2d2c5988a2707e6008a012c03f00ce000c179843305ba00ac16d800100b60fc40118acf14ee07947de879b004a042c4fa40259dd2079420e882901ca306a011c51505e600ac23380690046285c08e8a0912e20e540f488cf004a0db2011c02300bd01a620786dd0b26145417983a1015e085c0599081187e139c27486ed0361017e23382f31332261c1cb913703ca046c4f788cf004b0094794402383de00b41dc879b1dd23b940114025828a1acc335885d08ba21e2011c1ef08ce1b7417991e70c92194c02f8a7f191a008c56485a50a3e0d44012405fa3d2237c0a286b310ba017a02dc003007e019c28a82dd00562fe452d8ab304d627740f190391fee2fc201fc2f305ba00ac16d80010982029c02d8bf915e2296c55986dd081e00fc03480930742085c12d403f8856103c36e82f318421d147748ee503a6075446f912122ba051406686b317e219ac01f405b80020b6c01582dd014e107c02d8acf14ee079478f405b881e1b7420f83f109820bcc16e802b05b6016c50b811d1412052c1cb879b1dca237c8ae86b30cd6022c04981e90586233c0668145007f076401f83e50afe008c32486470135016e26080a900b609ac04940a795ae2cc45468a27035a10740f2858d07e6213c7de8397014e1e6c4678c6701fe0302085c3a11ab103c620083ff144d00d640a823d1bc1006e001801b08a20da200dc01b0112000c0cf80fb020a03c401e401b8036022431d401b806a022400d8f3b020338146fa80c51bd503760858a16807b00f42c881908037006c06e8089020200d4055811f800218ec08a90571c6e2cc4578820f031504665f8818b1566187c5e24115823a042e08581e501cd040607d808900060204078819f020a0402086c6c9077e0fb4085c0bd15e100d60ce8089000603ec2d28105006a054205fc569017d04062c8925a81ef177c37040f1800601ec0ce819f223e15bc28a8fdf01da131492f8ffd075d03b628a85c3223e15bc2c981810dda14d2073c0bd14fd006e001819f0b2e11141e7862301ee02c4082801a81bb000c0ce819f0b4e07741eb8fa1010203c43f2810502190366244832a801b126c00640d5892a0032069c48f00190316246800c817b18bc00640b3874205b2057c3a1036902ae21d80308107166c0a9405780ae020a04dc0b309590266059927c812307f4108408f94e246ec60d408d80020b9a03cc10501a901ce4a9858080e320f404940639d7a1a3c74d4051835205dc0494049801a15447a1926c808319f402c83bf1d9100e605e84b5001900b61cd839915e100961a186ed0785002640b800908ed007e23c800c802f12cc00b800c803b49b400640118cba1a4c1c986b90155003600f8be503fe00b400e82bb086206cc012800d14c6169c69c8c450f32051485c8033180627946058b6f0d720cd48d4817b1032206c2c8840305ca3bb43c387cb15ee3c0c2a3834f0d26146c5e682f3073a004404c402d91ce0074012829d0576175c0f690a7086216a47d98145179a01cc861881b05ca1e1c1a78234803b000c473801d00720034531802d003a46ec012811513c90076001801d0f32302a01cc003003a003453190b90072048460190bd1f2e0bcc1ce840323390076020801d00061c1428a85c2803b2aec16e801d011e091c5b44041809200b40068a630082212462b858d17fe0e4c08a8abb0006007c03884271162490c602404180822aec0018ba705ba2d3406d800d14c6437c35c81e71741010655d8041030a003453185ef00061c14031805117fd018e0018705005a00345318c2100022ce2028c0030e0a00944f3903911623012020cabb005a000c012800d14c62f34028810f2376018c382804080c702bc001405180722aec5e68003004a00345318eef0d5a079c020c47b13cd00b616e802d00061c14096402d80a2018c55d8049005a1d14774874700060034531822103ce01045d0406380a201240168747174e010455e405180a2000c7fb80030e8a3b9460191a921722dba028d0db0005012601289e4805b000c3a4874100a200b403180490d261c843a28ee5004a1e6403c808d22422782046c05100061d243a0802d00c6009439080490d261e6403c87451dd20884601407992fe1e3455b4063800600940068a6313ce30144aa8145029a34e455e40518e9e204c001800d14c601443828f23181501468a58002805b1d3c409800d1e46298a012c1ff004a452c0ff8025001a298c0168063085a0e8c84490e522d6101415d8de5072201441728af880a30bfc34d83071c3a42ac302825f05f500b60128051057600b45d2406380c601460ff8025252100b60c28038804b00b43828024805b302c0168c33180601e45e6800d14c610042c780030b4e10948fb8051011a2cdc5d283a90862) (ReplayFast.packedGroup 6 0x1f2013c5a50346155449782b8804b3aec74e80d51a69006e00980030002199407d800d003218ec02f801b003e01b461f808501ba1c2402e401f80320004013401b8036159c052401b8b4a14ec1b2861c801b001c049801900260004017804501f60124006866500361f0c0128055003e017e3848e0c804b18ec00c80131d76045468080d51bf1006e00080450cca012407d801900260ebc31d806d012e015400f810100de422c6838cf2801b024c003802f0092000c02280fb06e60064009800100be01a4012805b0c761b2400d800d04f2079489b883680d30ebc207816b0011009600080130126001c017804501f6012402f8068801b00947538d2d001a3a12034c019002618ec36483bf0036009408a8ea680bf422c23f81a3064a017c1d74049875602ac16d8013008101160008045010e09b400b848100ea01a2017c007012600bc0018517008b000c0828013075e020c7ef402f800e0dcc04983ab015600640098118800f024c0038087008a0b6c0178f01002602ac020402f8126001c043802e802b2fc45598bc516ca00540c540418d920102022c093000e021c16d8003000216940d3805102c601c42ca8ff50a2e0114816892f05720122022cf5b1eea3dc413885c9064a01148bd8099044901c6001914b04d2001a036cd351d1a003475d406b80b620cc178406580e2285a005c3d11e720b4a003c093000e002c032801301f63f7c0014065811218ec009808d00f6020407d80f501de000c00c85951e9204140b386e10902193401e810d0156049492d403d87aa00f202ec665012e3b4a005c093000e0174364800a80bb024c017c13300a1002e00181a700320144081817d00d601b4032800104de03f428b800a804f015400fc01f0211002e31d80510002009c00580a10652035a013c02f00a1002e31d801300ee3c0405540078006024c00c801300021694046808b014200ac28b80fb01f203cc31d81a702c605640058007050203dc2bb80bf097a0d9402e8d0505a60f34217908d001201240138a168017058c0058050809324bc2a6854f009100ae009802a8117004c049808d0006418c78080ef01ea03ec32681670dc1009e31d802700f32bc4038c1e514fd017616888f7046219da015c8ed0005007e0f280b88033000c00f90a700e20064015801300ce163403c80931fee22e48a5851f01e619f438481df016e1ab40c5805d031a016203cc0e1003f000c45c80030b4e00ac009807901e63e84778908b086a13b4364808b003e2fc2045c0790006169c0798ef1086a13b43648fa1211601c4033802b0cfa03e400c81b90002016c04580a91aa235bc27c8d5e81172d0c4448b2680f322dc0014071914e000a00fc67d00b2007c75540538026023200cc00100a60064513405380e2000c0158013003228dc52d842907e20474853829905e2014c1c3843f0f36435c3944019800600647ff40719172000a02fc327013101761d8880b1cdd0156009800116620154033405b87e60fc4513403f802600fc029c093000625c48c089dd0a2a164c38480c7227227ba01fc03f0002269a01fc9dd007e07944c3802b136a000c2d383f30356107c13a91c30cea1e9440c881d1042033438c877b0e4e3bc415e8809086a0ce44e8403f80a600fc4ee802b136a00040b740538002269c02e898700b600fc4ee800300a6017c3cd8ee91dca47a40f0912a80bf00fc4ee841d029648443a1405d93a2261c01f89dd012608b42be8971230227d202dc9ef007e2774001809300b6144489688190e8e347c0de80c680b727bc00f805b0d7237f486e8e0a80b727bc01f89dd130e10740498f45225a014c0df8709031620842d0887f0e4e26640a589a6807f016c01f89ef0006024c2d38fef0d72382c69c9015100a007c6fd8675005626d202dc987007e27bc35c919f0a0100fe00185a501261dac00185a50126164c01f8987036634e4853811113a200cc35d8e0b02aa153480a810109ae16f201fc00300e225c438281e713e900d602e81170e39009e7058ddf0da6381200dc01b19f233fc0628cfa804b3b040628e908037006c6f680d31bed006e06a800d1bcd006600185970b4e03e4079897480270004009801b00322d2a00dc0130032009400d8ace804b000c02f80ad1889006e3e6805e8033000c38290ee80270064009806713ee017a00cc05f0002000c214801300ce162c86d85911fee2d0c88188191dda3d1c0c58c4d01e21b9c3498fbf020a063c09c80a6802700fc001859321b63fd402f82e505ba19f400c80130c76036c33a8ac901ce1ae400f8ed521ba3a92009c03f05ba0b9400c8027019a000c2c990db00263fd40bf84c100be10ec0008d7301121a942288167034e174401280790f2200d4129827501b21efc3ae870303f1006601f80030b26436c0098ff500be0b9416e800100b6026c00c801b0112069c35285d10115006e31d867d017a19d46cc40198b26006c22883a9036235cc67680a30c76006204dc0ef05ca000c2c990db00263fd40d2863b00ea005a045c7a500f100fe001859321b63efa009c00300be000401f8c45019a004c3d289a68027000416e82e500be000c62280cd09a2016c33e845101de06cc86d801304e609d404591c3057e0e6c1448227195621b4593884d248d004e02f80030026311202dcad70c82032201fcf4d0006))) (q (q (ReplayFast.packedGroup 5 0x9b40d3814500161744020400b8026000c02c85150032000407e80cd001646440eb400b9526032454140098c76001e00185150b86004c003808701de03d403d808d020e0f540768708800f000c2c985151fea3e540558013002e3fec8458075034e001c046801f075d001e00b908b034e006400982db074a0052002c019002600040018093000e006c01381eb004200a428b80fb01e6023400780ab000a00240058ffb003d002e00e881700490026009808d0032000c02a8009046e0b34037801d08ee180c05a86f7022a018a004c433003e007423b800b0011007e86e903321162612002c0050902007461a88ef008e01441ad8d0915e1003e0b281a3001e0014023801d1ff63dc481186c31309003e0b281a31b1610cc017801d1ff605940d380330b4a16448a5851f06861cbc36183550e123dc4377800f00e600dc00f8c6e805f059421984770b96452c9588fb51ff61c2416983d1001100a60018ff7005207ac000802101ea00e402180cb012a005c94580eb00a610cc821901f05a500a6009808d0006059c082802103d60064009802901fa1b84044807b007a00ac0558481023e0402014c02101de00e400b80e301be03bc00180011fee06bc1ea87c30386177a010c1eb00520084000928b01ea03ac0098003011a10cc31d802f11da3d82017c63b094217e4021893104ca331406540218026000c014808d0c76022407e80df01c623b401781af004100be0098029011a18ec04480fd01c611bc7b04029a146000a013c01b000e024c013807b01f603d40778003000204140b380290c9a1ffc0ab402987420bcc04e86e107b20f4401d819920a1009e049800707423c0200dc0070036024c04383a51e01006e049800700360e940438003002601fc208828d00a200c418f856d025e423401083d11fbe03cc04e8709017d006e04383a5051a0b6c00c80130566012a006c05b226d001e0498007001a03e48ab400d8126001c00185c300260702003c00d000e225400140078006003400380190026000400d85951fea42ec07d80f901e6009c12282db04ce098433e80291c72364c69b8d67009e1cb428f8f79008a0854761402991a20164014804900ba015c0178dd280bb35ec6a58d830a3e07940228a270522364202bc0570ede00bc1b7804f1aad01260178cfc808b1bb4850402f83ca01aa013c00d0126006c003801312120eba00fc06500f2283a00dc00d0056000c006800706e6024c00c8013000203ec332801b04da0eac486802700aa042405c801f083a10f43cd879d1dd21d1c022810f005e068a022c86900cd00be0a281d2804f01b4012851f004e058c7b885c90676) (ReplayFast.packedGroup 4 0xc3a00dc00d000e306a00bcc4d002a0034003800502fe006400980011e92389404f80b100120ccc0268b431592062c1f881e906da0b0c00b88cf1e521ad435b8b03028e0b6c5be84eb019e19bc0484017848a083c1db8d54802b001c006801317e10046006800700322b22007c0bb03d207bc502400d8056000c28a806701f2001400c8013001e018400585a50002147c00683b90f36355c6148d4c801b001400c8013001e01840068a5a801f000c2d280130b2e229406185be801b004c0008b3118421d1400c8ab30a3e000c2d28c28801700141cc800700262fc4001800b01f63fda005c00b05b600141cc80130cfa016469b81931c0d002e0028013005900261cc8004800f001c00280190026000400483990019002655980612071001e0028007029a00241b8839307ee002c7a48e25013e043c21591030dbe004440c881b0c921dd43a087cb052e065c2f59296801700241b88005000e0b140a68013066a2fe2004c007189a0014009800100121d8458b4009800e0014009800107262cc41f784e4800f313400280190002001c1cc92a1039a44da003c01900262aca002c03f000a001c00185150b86041400980830e11001e0098003000a14540038167020a170c2c980e91fbd001e00185150b263fd40098f950156001c796800905b6)) (q (ReplayFast.packedGroup 3 0x10f43cd879d1dd21d1c5388ac9035647a40a380031836023c2c781130181000e3718003001600640028007001a004c004800f002a107c0088a7115be019c28a800100b610f43cd8ee9159247a40a291e5019a3e745eb8ee502fe046c8ae86b30cd629a44c282db0046081427c901f076e398a008c007000200345a14009801a001c0008b43002a001400c800d000e00240f48ac8801300540048c4d0316005420f8011035a00541dc879d0efe1e6c7728ee90002313400b8fed000a0db416191e922ba080c0a381490c22006c621863f0c9e00743c782ef0b8e034434d80910e3a045c18a401d878e09dc1458311006a) (ReplayFast.packedGroup 0 0x400a800900b600640028007001a004c007841f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28094 : (runProg 6 (evenMask 217) (s28094,get4 s28094 0) p28094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h106 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5063,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),Z5774,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),(R Z7462 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4195,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1082 93),Z5209,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),Z6358,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7733,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4491,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1309,Z5403,Z1309,Z1309⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6788 u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z566,Z4928,Z566,Z566⟩,⟨(R u60 Z1420 60),(R (R Z5577 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2328 109),(R (R Z7081 u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z5093,Z932,Z932⟩,⟨(R u29 Z1564 29),Z5978,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,Z4247,Z255,Z255⟩,⟨(R u88 Z1124 88),Z5238,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1847,Z6436,Z1847,Z1847⟩,⟨(R Z2971 u42 42),(R (R Z7780 u44 44) u108 108),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),Z4547,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1346,Z5441,Z1346,Z1346⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6833,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3333⟩,⟨⟨(R Z612 u80 80),Z4955,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5611,Z1442,Z1442⟩,⟨(R u109 Z2364 109),Z7168,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5121,Z986,Z986⟩,⟨(R Z1629 u64 64),(R Z6110 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2708 113),(R Z7560 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4335,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1172 u24 24),Z5280,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R Z6600 u64 64),Z1924,Z1924⟩,⟨Z3041,(R (R Z7821 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u106 Z505 106),Z4616,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1370,Z5479,Z1370,Z1370⟩,⟨Z2205,Z6874,Z2205,Z2205⟩,Z3434⟩,⟨⟨Z695,Z4985,Z695,Z695⟩,⟨(R u29 Z1473 29),Z5657,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2485 u80 80),(R Z7391 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1020 88),Z5152,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6294 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2782 u120 120),(R Z7629 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4404,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5341,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1967,(R Z6685 u64 64),Z1967,Z1967⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z546,Z4907,Z546,Z546⟩,⟨Z1400,Z5536,Z1400,Z1400⟩,⟨(R u45 Z2301 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3489⟩,⟨⟨Z776,Z5015,Z776,Z776⟩,⟨(R u93 Z1494 93),Z5711,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z7438 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5069 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),Z5781,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2575,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z185 72),Z4210,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1101,Z5216,Z1101,Z1101⟩,⟨Z1818,(R (R Z6374 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u113 Z2921 113),Z7742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4507,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R (R Z5413 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u39 Z2032 39),(R (R Z6799 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z571,Z4935,Z571,Z571⟩,⟨Z1424,Z5588,Z1424,Z1424⟩,⟨(R u45 Z2333 45),Z7122,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,Z5100,Z941,Z941⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6006,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2617 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z4294,Z267,Z267⟩,⟨(R u88 Z1135 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,Z6516,Z1857,Z1857⟩,⟨(R u106 Z2989 106),Z7787,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z491,(R (R Z4574 u56 56) u120 120),Z491,Z491⟩,⟨Z1353,Z5454,Z1353,Z1353⟩,⟨(R u106 Z2170 106),Z6848,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3341⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4964,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1451,Z5619,Z1451,Z1451⟩,⟨(R u109 Z2421 109),(R (R Z7241 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4107 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z5128,Z992,Z992⟩,⟨(R u88 Z1637 88),Z6146,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2734,Z7582,Z2734,Z2734⟩⟩,⟨⟨Z293,Z4351,Z293,Z293⟩,⟨(R u88 Z1179 88),(R (R Z5299 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,(R (R Z6630 u44 44) u108 108),Z1943,Z1943⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7828 u44 44) u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z517,Z4687,Z517,Z517⟩,⟨Z1381,Z5501,Z1381,Z1381⟩,⟨(R (R Z2214 u44 44) u47 47),Z6893,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3454⟩,⟨⟨(R Z720 u80 80),Z4991,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1478 29),Z5666,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2506 113),(R Z7405 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1027 88),Z5160,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1736 u42 42),(R Z6312 u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2786 u120 120),(R (R Z7705 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4427,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1254,Z5358,Z1254,Z1254⟩,⟨Z1973,(R Z6716 u80 80),Z1973,Z1973⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z551,Z4911,Z551,Z551⟩,⟨Z1408,Z5542,Z1408,Z1408⟩,⟨(R u109 Z2315 109),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩,⟨⟨Z783,Z5023,Z783,Z783⟩,⟨(R u93 Z1498 93),Z5719,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R Z7445 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z5078,Z900,Z900⟩,⟨(R u93 Z1534 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),(R (R Z7478 u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4219,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,Z5223,Z1114,Z1114⟩,⟨Z1824,Z6406,Z1824,Z1824⟩,⟨Z2942,(R (R Z7752 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z465,Z4529,Z465,Z465⟩,⟨Z1329,(R (R Z5427 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2067,Z6807,Z2067,Z2067⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z579,Z4941,Z579,Z579⟩,⟨(R u60 Z1428 60),(R (R Z5594 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7153 u44 44) u108 108),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,Z5105,Z960,Z960⟩,⟨(R u93 Z1582 93),Z6032,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2651 u56 56),(R Z7521 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4314,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨(R Z1866 u108 108),(R (R Z6542 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2994 u124 124),(R (R Z7798 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z497,Z4599,Z497,Z497⟩,⟨Z1357,(R (R Z5460 u56 56) u120 120),Z1357,Z1357⟩,⟨(R (R u106 Z2183 106) u108 108),Z6857,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4970,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u124 124),Z5638,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2457 u44 44) u47 47),(R (R (R Z7300 u44 44) u80 80) u108 108),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z5136,Z999,Z999⟩,⟨(R u88 Z1650 88),(R Z6234 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2754,(R (R Z7612 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u39 Z315 39),Z4363,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u88 Z1183 88),Z5314,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1948,(R (R Z6644 u44 44) u108 108),Z1948,Z1948⟩,⟨(R u60 Z3056 60),Z7833,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z531,(R (R Z4696 u56 56) u120 120),Z531,Z531⟩,⟨Z1385,(R (R Z5517 u56 56) u120 120),Z1385,Z1385⟩,⟨(R Z2236 u108 108),Z6899,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3460⟩,⟨⟨Z729,(R (R Z4998 u56 56) u120 120),Z729,Z729⟩,⟨(R u93 Z1486 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z7415 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3724⟩⟩,⟨⟨⟨Z141,Z4170,Z141,Z141⟩,⟨Z1039,(R (R Z5179 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u106 Z1755 106),(R Z6326 u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7715 u44 44) u108 108),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u72 Z386 72),Z4452,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1273 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u39 Z1983 39),(R (R Z6772 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3198⟩,⟨⟨Z557,(R (R Z4917 u56 56) u120 120),Z557,Z557⟩,⟨Z1412,Z5549,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z7033 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3510⟩,⟨⟨Z790,Z5045,Z790,Z790⟩,⟨(R u29 Z1502 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,Z5089,Z908,Z908⟩,⟨(R u29 Z1554 29),Z5855,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),(R Z7484 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1119 u24 24),Z5229,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1831,(R (R Z6422 u44 44) u108 108),Z1831,Z1831⟩,⟨Z2953,Z7770,Z2953,Z2953⟩⟩,⟨⟨Z476,(R (R Z4537 u56 56) u120 120),Z476,Z476⟩,⟨Z1337,Z5434,Z1337,Z1337⟩,⟨(R (R Z2077 u103 103) u120 120),Z6813,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3323⟩,⟨⟨Z593,(R (R Z4948 u56 56) u120 120),Z593,Z593⟩,⟨(R u60 Z1432 60),Z5602,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7159,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z5113,Z980,Z980⟩,⟨(R Z1604 u127 127),Z6086,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2678 u124 124),(R (R Z7548 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4326,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1167,Z5272,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z6578,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7808,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4606 u56 56) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1362,Z5471,Z1362,Z1362⟩,⟨(R u106 Z2187 106),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3413⟩,⟨⟨Z671,Z4979,Z671,Z671⟩,⟨(R u29 Z1468 29),Z5645,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2469,(R (R Z7325 u44 44) u108 108),Z2469,Z2469⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1009,Z5143,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6268 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2777,(R Z7622 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u39 Z319 39),Z4379,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5334,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1956,Z6658,Z1956,Z1956⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7845 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4716 u56 56) u120 120),Z542,Z542⟩,⟨Z1393,(R (R Z5528 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R Z6940 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3467⟩,⟨⟨(R Z771 u80 80),Z5006,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5696,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩⟩,⟨⟨⟨Z165,(R (R Z4175 u56 56) u120 120),Z165,Z165⟩,⟨(R u29 Z1051 29),Z5197,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 Z1770 39),(R (R Z6346 u64 64) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7728,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4469,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1292 93),Z5380,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),(R Z6783 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3209⟩,⟨⟨Z562,Z4923,Z562,Z562⟩,⟨Z1416,Z5557,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R Z7074 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3536⟩,⟨⟨(R Z802 u8 8),Z5058,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1506 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),(R Z7456 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5064,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R Z7464 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4198,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1083 93),Z5211,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z6360,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2902 49),(R (R Z7734 u44 44) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z5404 u56 56) u120 120),Z1315,Z1315⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6789 u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z567,Z4931,Z567,Z567⟩,⟨Z1421,Z5579,Z1421,Z1421⟩,⟨Z2329,(R (R Z7088 u44 44) u108 108),Z2329,Z2329⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R (R Z3959 u56 56) u120 120),Z35,Z35⟩,⟨Z933,Z5096,Z933,Z933⟩,⟨(R u29 Z1565 29),Z5996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),Z7495,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z4254,Z256,Z256⟩,⟨(R u88 Z1132 88),(R (R Z5243 u56 56) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,(R (R Z6506 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u106 Z2978 106),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z486,Z4565,Z486,Z486⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6835,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3335⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4957,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1445,Z5612,Z1445,Z1445⟩,⟨(R u109 Z2365 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5123 u56 56) u120 120),Z988,Z988⟩,⟨(R (R Z1630 u24 24) u64 64),Z6114,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2713 113),Z7562,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4346,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1173 u24 24),(R (R Z5281 u56 56) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R (R Z6604 u44 44) u108 108),Z1936,Z1936⟩,⟨Z3045,(R (R Z7823 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z506,(R (R Z4677 u56 56) u120 120),Z506,Z506⟩,⟨Z1374,(R (R Z5495 u56 56) u120 120),Z1374,Z1374⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6877 u64 64),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3439⟩,⟨⟨Z696,Z4986,Z696,Z696⟩,⟨(R u29 Z1474 29),Z5658,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7394 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1021 88),(R (R Z5153 u56 56) u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6298 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2783 u120 120),Z7697,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4405 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5347,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1969,Z6693,Z1969,Z1969⟩,Z3158⟩,⟨⟨Z547,Z4908,Z547,Z547⟩,⟨Z1403,Z5537,Z1403,Z1403⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z7012,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3491⟩,⟨⟨Z778,Z5016,Z778,Z778⟩,⟨(R u93 Z1495 93),Z5712,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R Z7440 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5071,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z186 72),Z4211,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1102,Z5217,Z1102,Z1102⟩,⟨Z1819,(R (R Z6376 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2927 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4518,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5418,Z1323,Z1323⟩,⟨(R u39 Z2035 39),Z6800,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z573,Z4937,Z573,Z573⟩,⟨Z1425,Z5589,Z1425,Z1425⟩,⟨(R u45 Z2337 45),(R Z7127 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5102,Z943,Z943⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6016,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2626,Z7516,Z2626,Z2626⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4298 u56 56) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1136 88),Z5258,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,Z6520,Z1860,Z1860⟩,⟨Z2990,Z7792,Z2990,Z2990⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4576 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨(R u106 Z2171 106),(R (R Z6849 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3351⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4966,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,Z5620,Z1453,Z1453⟩,⟨Z2435,(R (R Z7272 u44 44) u108 108),Z2435,Z2435⟩,Z3639⟩⟩,⟨⟨⟨Z87,(R (R Z4108 u56 56) u120 120),Z87,Z87⟩,⟨Z993,Z5129,Z993,Z993⟩,⟨(R u88 Z1641 88),(R Z6168 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2743,Z7584,Z2743,Z2743⟩⟩,⟨⟨Z298,Z4352,Z298,Z298⟩,⟨(R u88 Z1180 88),Z5301,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1945,(R (R Z6632 u44 44) u108 108),Z1945,Z1945⟩,⟨(R Z3049 u124 124),(R (R (R Z7829 u44 44) u64 64) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z518,(R (R Z4693 u56 56) u120 120),Z518,Z518⟩,⟨Z1382,(R (R Z5504 u56 56) u120 120),Z1382,Z1382⟩,⟨(R Z2215 u47 47),(R (R Z6894 u44 44) u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3455⟩,⟨⟨(R Z721 u80 80),Z4993,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5667,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),(R Z7407 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1028 88),(R (R Z5161 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 Z1749 106),(R Z6314 u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2787,(R Z7711 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4435,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u29 Z1255 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z6725,Z1974,Z1974⟩,(R Z3183 u61 61)⟩,⟨⟨Z554,Z4912,Z554,Z554⟩,⟨Z1409,Z5545,Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z7022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩,⟨⟨Z784,(R (R Z5025 u56 56) u120 120),Z784,Z784⟩,⟨(R u93 Z1499 93),Z5720,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z5082,Z901,Z901⟩,⟨(R u93 Z1535 93),Z5809,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2588 49),(R Z7479 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4230,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z5224,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,⟨Z2946,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z470,Z4531,Z470,Z470⟩,⟨Z1330,Z5429,Z1330,Z1330⟩,⟨(R u72 Z2069 72),Z6810,(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3317⟩,⟨⟨Z582,Z4943,Z582,Z582⟩,⟨(R u60 Z1429 60),Z5596,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2357 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4075,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z5106,Z962,Z962⟩,⟨(R u93 Z1590 93),(R Z6042 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7532 u44 44) u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4315,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1160,(R (R Z5264 u56 56) u120 120),Z1160,Z1160⟩,⟨(R Z1869 u108 108),(R (R Z6544 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2999,(R (R Z7799 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z498 106),Z4602,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6863 u44 44) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4973,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1463 u124 124),(R (R Z5639 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z7303 u80 80),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z5138,Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z6242,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2768,(R (R Z7615 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u39 Z316 39),Z4364,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨Z1949,(R (R Z6648 u44 44) u108 108),Z1949,Z1949⟩,⟨(R u60 Z3061 60),(R Z7836 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z536,Z4703,Z536,Z536⟩,⟨Z1389,Z5521,Z1389,Z1389⟩,⟨(R Z2237 u108 108),(R Z6900 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3462⟩,⟨⟨(R Z747 u47 47),Z5000,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u93 Z1487 93),Z5678,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩⟩,⟨⟨⟨Z161,Z4171,Z161,Z161⟩,⟨Z1042,Z5181,Z1042,Z1042⟩,⟨(R u106 Z1756 106),(R Z6333 u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2805 63),(R (R Z7716 u44 44) u108 108),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4454 u56 56) u120 120),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1281 93),Z5376,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),(R Z6779 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3206⟩,⟨⟨Z559,Z4919,Z559,Z559⟩,⟨Z1413,Z5553,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z7068 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3512⟩,⟨⟨Z793,(R (R Z5047 u56 56) u120 120),Z793,Z793⟩,⟨(R u29 Z1503 29),Z5741,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R Z7453 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z5090,Z926,Z926⟩,⟨(R u29 Z1555 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4238 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,Z5230,Z1120,Z1120⟩,⟨Z1834,(R (R Z6424 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u60 Z2959 60),(R (R Z7776 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4538 u56 56) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨Z2083,(R Z6817 u64 64),Z2083,Z2083⟩,Z3325⟩,⟨⟨Z594,Z4952,Z594,Z594⟩,⟨(R u60 Z1433 60),Z5603,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7162 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4087,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,Z5116,Z983,Z983⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7550 u44 44) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4327,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1169 u24 24),(R (R Z5273 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),Z6580,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7818 u44 44) u108 108),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z502,(R (R Z4607 u56 56) u120 120),Z502,Z502⟩,⟨Z1363,Z5475,Z1363,Z1363⟩,⟨(R (R u106 Z2188 106) u108 108),Z6869,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3417⟩,⟨⟨Z682,Z4980,Z682,Z682⟩,⟨(R u29 Z1469 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2475,(R (R Z7377 u44 44) u108 108),Z2475,Z2475⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1010 u24 24),(R (R Z5144 u56 56) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6270,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2778,Z7623,Z2778,Z2778⟩⟩,⟨⟨(R u39 Z320 39),Z4387,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5336 u56 56) u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1960,Z6668,Z1960,Z1960⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7850 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z543,Z4904,Z543,Z543⟩,⟨Z1394,Z5530,Z1394,Z1394⟩,⟨Z2241,(R Z6942 u80 80),Z2241,Z2241⟩,Z3470⟩,⟨⟨(R Z772 u80 80),Z5007,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R Z7435 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4176 u56 56) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1070 93),Z5198,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,(R (R Z6348 u64 64) u80 80),Z1789,Z1789⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7729 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4471,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1293 93),Z5384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6784 u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z563,Z4924,Z563,Z563⟩,⟨(R u60 Z1417 60),Z5572,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3540⟩,⟨⟨Z830,Z5059,Z830,Z830⟩,⟨(R u29 Z1507 29),Z5756,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),(R Z7457 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5777,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z4202,Z182,Z182⟩,⟨Z1091,Z5212,Z1091,Z1091⟩,⟨Z1815,Z6366,Z1815,Z1815⟩,⟨(R u49 Z2907 49),Z7739,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4498 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R (R Z5408 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,Z3306⟩,⟨⟨Z568,Z4932,Z568,Z568⟩,⟨(R u60 Z1422 60),(R (R Z5582 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2331 45),Z7091,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4050,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5097,Z934,Z934⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6002 u44 44) u108 108),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2615 113),Z7496,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z264,Z4270,Z264,Z264⟩,⟨(R u88 Z1133 88),Z5249,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,(R (R Z6508 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2979,Z7783,Z2979,Z2979⟩⟩,⟨⟨Z488,Z4569,Z488,Z488⟩,⟨Z1348,Z5448,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6840,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3337⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4960,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1447,(R (R Z5613 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2409 109),(R Z7191 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5125,Z989,Z989⟩,⟨(R (R Z1631 u24 24) u64 64),Z6118,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2726 113),(R Z7563 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z290,Z4347,Z290,Z290⟩,⟨(R u88 Z1175 88),Z5283,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,Z6606,Z1937,Z1937⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7825 u44 44) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4679 u56 56) u120 120),Z512,Z512⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R (R Z2211 u44 44) u47 47),Z6879,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3451⟩,⟨⟨(R Z718 u80 80),(R (R Z4987 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7398 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1022 88),Z5155,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1712,(R Z6306 u80 80),Z1712,Z1712⟩,⟨(R Z2784 u120 120),(R (R Z7698 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4406 u56 56) u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5348 u56 56) u120 120),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1971,(R Z6700 u64 64),Z1971,Z1971⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z548,Z4909,Z548,Z548⟩,⟨Z1406,(R (R Z5538 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R (R Z7016 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3493⟩,⟨⟨Z780,(R (R Z5017 u56 56) u120 120),Z780,Z780⟩,⟨(R u93 Z1496 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z5073,Z883,Z883⟩,⟨(R u93 Z1532 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z4212,Z191,Z191⟩,⟨Z1112,(R (R Z5218 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1821,Z6378,Z1821,Z1821⟩,⟨(R u113 Z2928 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4519,Z455,Z455⟩,⟨Z1327,Z5419,Z1327,Z1327⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z576,Z4939,Z576,Z576⟩,⟨(R u60 Z1426 60),Z5592,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2338 45),Z7147,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,Z5103,Z945,Z945⟩,⟨(R u93 Z1580 93),(R Z6028 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,Z7518,Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4300 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z1863,(R Z6532 u64 64),Z1863,Z1863⟩,⟨(R u106 Z2991 106),(R Z7793 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4583,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨(R u106 Z2179 106),Z6854,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3352⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4967,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1460,(R (R Z5621 u56 56) u120 120),Z1460,Z1460⟩,⟨Z2450,(R Z7282 u64 64),Z2450,Z2450⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,⟨Z997,Z5132,Z997,Z997⟩,⟨(R u88 Z1643 88),(R Z6174 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2751,Z7586,Z2751,Z2751⟩⟩,⟨⟨Z300,(R (R Z4354 u56 56) u120 120),Z300,Z300⟩,⟨(R u88 Z1181 88),(R (R Z5303 u56 56) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1946,(R (R Z6634 u44 44) u108 108),Z1946,Z1946⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7830 u44 44) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4694 u56 56) u120 120),Z519,Z519⟩,⟨Z1383,Z5511,Z1383,Z1383⟩,⟨Z2231,Z6895,Z2231,Z2231⟩,Z3456⟩,⟨⟨Z722,Z4996,Z722,Z722⟩,⟨(R u93 Z1484 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1033 88),Z5163,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u106 Z1752 106),(R Z6318 u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7712 u44 44) u108 108),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u72 Z383 72),Z4446,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1260 29),Z5363,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1975,(R Z6747 u64 64),Z1975,Z1975⟩,Z3195⟩,⟨⟨Z555,Z4915,Z555,Z555⟩,⟨Z1410,Z5546,Z1410,Z1410⟩,⟨(R u109 Z2317 109),(R Z7026 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩,⟨⟨Z787,Z5027,Z787,Z787⟩,⟨Z1500,(R (R Z5721 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R Z7447 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,Z5083,Z906,Z906⟩,⟨(R u93 Z1536 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2591 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4234,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z5225,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,⟨(R u60 Z2947 60),Z7757,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z471,Z4534,Z471,Z471⟩,⟨Z1333,Z5431,Z1333,Z1333⟩,⟨(R u72 Z2071 72),(R (R Z6811 u44 44) u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3319⟩,⟨⟨(R Z588 u44 44),Z4946,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1430,Z5598,Z1430,Z1430⟩,⟨(R u109 Z2358 109),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z5109,Z967,Z967⟩,⟨(R u93 Z1591 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7539 u44 44) u108 108),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4317,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨(R Z1870 u108 108),(R (R Z6574 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7801 u44 44) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z499,Z4603,Z499,Z499⟩,⟨Z1359,Z5468,Z1359,Z1359⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6864 u44 44) u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3376⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4975 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1464 u124 124),Z5641,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2459 u47 47) u64 64),Z7309,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,Z5139,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6254,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2769,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z317,Z4377,Z317,Z317⟩,⟨(R u88 Z1228 88),Z5322,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1950,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1950,Z1950⟩,⟨(R u60 Z3067 60),Z7838,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z539,(R (R Z4714 u56 56) u120 120),Z539,Z539⟩,⟨Z1390,Z5523,Z1390,Z1390⟩,⟨(R Z2238 u108 108),(R Z6935 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3463⟩,⟨⟨(R Z748 u47 47),Z5002,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u93 Z1488 93),Z5693,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R Z7417 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4172,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u29 Z1044 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z1758 106),(R Z6334 u80 80),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4455 u56 56) u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1286 93),Z5377,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),(R Z6780 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3207⟩,⟨⟨Z560,Z4921,Z560,Z560⟩,⟨Z1414,Z5554,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z7069 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨Z796,(R (R Z5052 u56 56) u120 120),Z796,Z796⟩,⟨(R u29 Z1504 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z5091,Z930,Z930⟩,⟨(R u29 Z1556 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2605 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,(R (R Z4239 u56 56) u120 120),Z244,Z244⟩,⟨(R Z1121 u24 24),(R (R Z5231 u56 56) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z6426,Z1837,Z1837⟩,⟨(R u60 Z2961 60),(R (R Z7777 u44 44) u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4539 u56 56) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1343,Z5438,Z1343,Z1343⟩,⟨(R Z2107 u42 42),Z6831,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3327⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨Z1440,(R (R Z5604 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7163,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,Z5117,Z984,Z984⟩,⟨(R Z1627 u24 24),(R Z6100 u64 64),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7552,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4331,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1170 u24 24),Z5275,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1917 109),Z6584,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z3009 60),(R (R Z7819 u44 44) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4608 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨Z2189,Z6870,Z2189,Z2189⟩,Z3424⟩,⟨⟨Z692,Z4981,Z692,Z692⟩,⟨(R u29 Z1470 29),Z5653,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7379 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1011 u24 24),Z5146,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6278,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2780,(R Z7626 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z328 72),Z4399,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5338,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1962,(R Z6672 u64 64),Z1962,Z1962⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7851 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z544,Z4905,Z544,Z544⟩,⟨Z1395,Z5532,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6963,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3472⟩,⟨⟨(R Z773 u80 80),(R (R Z5008 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z7436 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4182,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1076 93),Z5203,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z6350,Z1800,Z1800⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7731 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4479,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1304,Z5385,Z1304,Z1304⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R (R Z6786 u44 44) u80 80) u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z564,Z4926,Z564,Z564⟩,⟨Z1418,(R (R Z5573 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u109 Z2325 109),(R Z7076 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4203,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1095,Z5213,Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z6368,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2908 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4499 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5410,Z1321,Z1321⟩,⟨(R u39 Z2031 39),Z6795,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z570,(R (R Z4933 u56 56) u120 120),Z570,Z570⟩,⟨(R u60 Z1423 60),Z5587,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2332 45),(R Z7094 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4051,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5098 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),(R Z7500 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z265,Z4290,Z265,Z265⟩,⟨(R u88 Z1134 88),Z5252,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,Z6512,Z1856,Z1856⟩,⟨(R u106 Z2982 106),Z7785,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4573 u56 56) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1349,(R (R Z5450 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3339⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4962 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1450,Z5615,Z1450,Z1450⟩,⟨(R u109 Z2412 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4106 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,Z5127,Z991,Z991⟩,⟨(R (R Z1632 u24 24) u64 64),Z6134,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2731,Z7580,Z2731,Z2731⟩⟩,⟨⟨Z291,Z4350,Z291,Z291⟩,⟨(R u88 Z1177 88),Z5298,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,Z6612,Z1940,Z1940⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7826 u44 44) u64 64) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z513,Z4686,Z513,Z513⟩,⟨Z1376,(R (R Z5499 u56 56) u120 120),Z1376,Z1376⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6880 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3452⟩,⟨⟨(R Z719 u80 80),Z4989,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5661,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R Z7400 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1026 88),Z5159,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1735,(R Z6310 u80 80),Z1735,Z1735⟩,⟨Z2785,(R Z7704 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4407 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5353,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1972,(R Z6712 u64 64),Z1972,Z1972⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z550,Z4910,Z550,Z550⟩,⟨Z1407,Z5540,Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R (R Z7018 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨Z781,Z5019,Z781,Z781⟩,⟨(R u93 Z1497 93),Z5715,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z7444 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,Z5077,Z894,Z894⟩,⟨(R u93 Z1533 93),Z5805,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),(R Z7475 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4215,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨Z1822,Z6388,Z1822,Z1822⟩,⟨(R u113 Z2933 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1328,Z5425,Z1328,Z1328⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6805 u64 64),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z577,Z4940,Z577,Z577⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R u45 Z2339 45),(R (R Z7152 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z959,Z5104,Z959,Z959⟩,⟨(R u93 Z1581 93),Z6030,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2648 60),Z7520,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z273 u8 8),Z4307,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1146,Z5262,Z1146,Z1146⟩,⟨(R Z1865 u108 108),(R (R Z6541 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u106 Z2992 106),(R (R Z7797 u44 44) u108 108),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z496,Z4598,Z496,Z496⟩,⟨Z1356,Z5459,Z1356,Z1356⟩,⟨(R u106 Z2182 106),(R (R Z6856 u44 44) u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3357⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4968,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1461 u124 124),Z5623,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z7286 u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4115,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,(R (R Z5134 u56 56) u120 120),Z998,Z998⟩,⟨(R u88 Z1647 88),(R (R Z6208 u44 44) u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2752,Z7607,Z2752,Z2752⟩⟩,⟨⟨Z314,(R (R Z4356 u56 56) u120 120),Z314,Z314⟩,⟨(R u88 Z1182 88),(R (R Z5308 u56 56) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1947,(R (R Z6636 u44 44) u108 108),Z1947,Z1947⟩,⟨(R u60 Z3054 60),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z522,(R (R Z4695 u56 56) u120 120),Z522,Z522⟩,⟨Z1384,Z5512,Z1384,Z1384⟩,⟨Z2235,Z6897,Z2235,Z2235⟩,Z3458⟩,⟨⟨Z724,Z4997,Z724,Z724⟩,⟨(R u93 Z1485 93),Z5674,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z7412 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1034 88),Z5178,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u106 Z1753 106),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2802 63),(R (R Z7714 u44 44) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4447,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u29 Z1261 29),Z5368,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,(R (R Z6757 u44 44) u108 108),Z1976,Z1976⟩,Z3197⟩,⟨⟨Z556,Z4916,Z556,Z556⟩,⟨Z1411,(R (R Z5547 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7032,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩,⟨⟨Z789,(R (R Z5043 u56 56) u120 120),Z789,Z789⟩,⟨(R u29 Z1501 29),Z5723,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R Z7449 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R (R Z5084 u56 56) u120 120),Z907,Z907⟩,⟨Z1553,(R (R Z5853 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R Z7483 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4235,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1118 u24 24),Z5226,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,Z6418,Z1830,Z1830⟩,⟨(R u60 Z2950 60),(R (R Z7769 u44 44) u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z473,Z4536,Z473,Z473⟩,⟨Z1336,Z5432,Z1336,Z1336⟩,⟨(R u72 Z2074 72),Z6812,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3320⟩,⟨⟨(R Z589 u44 44),Z4947,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1431 60),Z5599,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2359 109),Z7158,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5111 u56 56) u120 120),Z979,Z979⟩,⟨(R u93 Z1593 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2677 u120 120),(R (R Z7546 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z281,Z4318,Z281,Z281⟩,⟨Z1164,Z5271,Z1164,Z1164⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6576 u44 44) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7806,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4604,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1360,(R (R Z5469 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6865 u44 44) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3412⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4977,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1465 u124 124),(R (R Z5643 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7313 u44 44) u108 108),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z5142,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6258,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2770,Z7618,Z2770,Z2770⟩⟩,⟨⟨(R u39 Z318 39),Z4378,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u88 Z1229 88),(R (R Z5323 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7840,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4715 u56 56) u120 120),Z541,Z541⟩,⟨Z1392,Z5526,Z1392,Z1392⟩,⟨(R Z2239 u108 108),(R (R (R Z6939 u44 44) u80 80) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3465⟩,⟨⟨(R Z750 u47 47),Z5003,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1489 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R Z7419 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3738⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4174 u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1050 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1761,(R Z6338 u80 80),Z1761,Z1761⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7726 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z392 72),Z4463,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1287 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),(R Z6782 u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3208⟩,⟨⟨Z561,Z4922,Z561,Z561⟩,⟨Z1415,(R (R Z5555 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R Z7071 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3531⟩,⟨⟨(R Z798 u8 8),Z5057,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1505 29),Z5745,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R Z7455 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z5092,Z931,Z931⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5974,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2612 113),Z7490,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨(R u88 Z1122 88),Z5233,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1845,Z6428,Z1845,Z1845⟩,⟨Z2964,(R (R Z7778 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4540 u56 56) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1345,(R (R Z5439 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6832 u44 44) u108 108),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3331⟩,⟨⟨Z605,Z4954,Z605,Z605⟩,⟨Z1441,Z5606,Z1441,Z1441⟩,⟨(R u109 Z2363 109),(R Z7166 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z5118,Z985,Z985⟩,⟨(R (R Z1628 u24 24) u64 64),Z6106,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2682 49),(R Z7556 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4334,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1171 u24 24),Z5279,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1920 u103 103),Z6586,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z3018 63),(R (R Z7820 u44 44) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4615,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1369,(R (R Z5477 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2204,(R Z6873 u64 64),Z2204,Z2204⟩,Z3427⟩,⟨⟨Z694,Z4982,Z694,Z694⟩,⟨(R u29 Z1471 29),Z5654,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7381 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1016 88),Z5151,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6290 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2781 u120 120),Z7628,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4402,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 Z1238 88),Z5340,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1963,Z6676,Z1963,Z1963⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z545,Z4906,Z545,Z545⟩,⟨Z1396,Z5533,Z1396,Z1396⟩,⟨(R u45 Z2299 45),Z7007,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3488⟩,⟨⟨(R Z774 u80 80),Z5010,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5708,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩⟩,⟨⟨⟨Z175,Z4190,Z175,Z175⟩,⟨(R u93 Z1077 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z6352,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7732 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4490,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5386 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6787 u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z565,Z4927,Z565,Z565⟩,⟨Z1419,Z5575,Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R Z7078 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5759,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28094 ok28094)
