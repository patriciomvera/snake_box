import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8707754996888236507156) (lf 57349)) (node (lf 56628540203047) (lf 1008913531129298998) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523358271) (lf 1135001675372658732) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 828752501791981604) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3473751) (lf 1153052357631524902) (lf 1006739467)) (node (lf 130304007577765) (lf 963849490866077712) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 9371954890327439704108) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 1130517868027969592) (lf 8389501029) (lf 8389501029))) (node (node (lf 114910844559501) (lf 819744752043212816) (lf 8781713142954398154832) (lf 114910844559501)) (node (lf 3557187603) (lf 6715389545532692463640) (lf 3557187603) (lf 3557187603)) (node (lf 663625) (lf 137999849668616) (lf 663625) (lf 663625)) (node (lf 16980549845) (lf 1099008061853302892) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759301641) (lf 123158389325852) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405158271937331224) (lf 963864884028997660) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1745049) (lf 1044920335231418382) (lf 1745049) (lf 1745049)) (node (lf 1720444884832075838) (lf 936857579513495560) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1204363) (lf 3457327) (lf 8560081966206000955414) (lf 1204363)) (node (lf 8486322024707362447522) (lf 112163272884296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806208975238779568176) (lf 100066833006646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 140754334023716) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 1153051258790969392) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 7822194185559232315408) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 7896026217641687826484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 1130517868833275972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 107212584484888) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 7084360455804573614104) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 138004682096648) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 666609712007053320) (lf 16577781943) (lf 16577781943))) (node (node (lf 516111) (lf 117659019796566) (lf 516111) (lf 516111)) (node (lf 12416622745) (lf 98960878764060) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1130504671472320532) (lf 1728715) (lf 1728715)) (node (lf 17249050817) (lf 140753863868424) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 8707908120375079010326) (lf 4630814725)) (node (lf 1044931881915957412) (lf 1144031961552699459) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 680003) (lf 963886879764824148) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1098969578946330662) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154255887) (lf 3277175) (lf 8781541999571487998020) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 918813493921644560) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 1008911876090298432) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630382) (lf 1130531063107223622) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117110136316053) (lf 963859940656201752) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 1008889885857742872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 792718755963994124) (lf 14295916741) (lf 14295916741)) (node (lf 2007273) (lf 882787994900283400) (lf 2007273) (lf 2007273))) (node (node (lf 6510092317) (lf 1008900885470511148) (lf 6510092317) (lf 6510092317)) (node (lf 1548443) (lf 954868679756480540) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 140747891441684) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 1153018271159943182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 8560226089090658467876) (lf 4765048839)) (node (lf 24741897609229) (lf 684626313029550096) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 9371756731943835041836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1130531061630828592) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3441023) (lf 8560226107782356140102) (lf 26939175854093)) (node (lf 106114751783085) (lf 954846689523630104) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436399631) (lf 9372081019704308629600) (lf 5436399631) (lf 5436399631)) (node (lf 111830139851395719213236274) (lf 1098992668690514000) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84023517546404981246148614) (lf 100060054863900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 100066832859164) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 140747891376140) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 1071953475719790600) (lf 2072701) (lf 2072701))) (node (node (lf 10773348923200854310916) (lf 1144009973803499566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389140541) (lf 1135023662652096540) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1130531059885998102) (lf 843877) (lf 843877)) (node (lf 3326231) (lf 1153003977911222292) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 8781587009179482718228) (lf 548875)) (node (lf 10847144912192639614982) (lf 105564055601216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516143) (lf 95668786495534) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 891802896575283236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3440987) (lf 7305793455477668479024) (lf 13624254603)) (node (lf 130304812884133) (lf 774711504548495376) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 7527091332868290822190) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 1130533261190987832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845489248256140) (lf 89619861930000) (lf 1153052360450097232) (lf 936845489248256140)) (node (lf 16308936883) (lf 8264916047727113371672) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 138001057775624) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 1130538762238869612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825410057) (lf 139648916504604) (lf 3825410057) (lf 3825410057)) (node (lf 12416639157) (lf 810743593928343580) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 1130534357884059662) (lf 680011) (lf 680011)) (node (lf 9445881521099734106334) (lf 1044949469739221000) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3424565) (lf 7305739397988488773654) (lf 1597587)) (node (lf 97318121824421) (lf 138546787188803) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728441) (lf 1008906383364194358) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3342697) (lf 7674728341350577111096) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 783705504831881232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140365) (lf 7822338320538517733428) (lf 51132727140365) (lf 51132727140365)) (node (lf 1040495) (lf 1130533261996294212) (lf 1040495) (lf 1040495))) (node (node (lf 46732801122323) (lf 783715955561054232) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 138005219033096) (lf 14430134419) (lf 14430134419)) (node (lf 17249001717) (lf 828743699054886920) (lf 17249001717) (lf 17249001717))) (node (node (lf 532509) (lf 139649252352126) (lf 532509) (lf 532509)) (node (lf 12416524441) (lf 1008905279020367900) (lf 12416524441) (lf 12416524441)) (node (lf 1663131) (lf 1130512368053829652) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 7674584201973245181964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 7674593222366639472676) (lf 11074183301)) (node (lf 1400875) (lf 1144037461594194016) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 1144031964371599446) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 140748629696550) (lf 6912794663) (lf 6912794663))) (node (node (lf 385039) (lf 3187075) (lf 8781587035567761784900) (lf 385039)) (node (lf 8781505959783715618958) (lf 8265096187314162008080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 9298167925027583557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976881) (lf 1130534361642156102) (lf 7449976881) (lf 7449976881))) (node (node (lf 7822230218758660702340) (lf 1134990677303123992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 9298077831044803428376) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 1130511268005314572) (lf 16443416773) (lf 16443416773)) (node (lf 17248886969) (lf 1062931982679457800) (lf 17248886969) (lf 17248886969))) (node (node (lf 10625756967207180632080) (lf 1135014320024813612) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1564827) (lf 1144019866924613660) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1130494776001740822) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 8781587005880947834894) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 9076734923155465437220) (lf 11208417415)) (node (lf 33538124849165) (lf 8264825971336519286800) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528711) (lf 8265006130714777223212) (lf 4899528711) (lf 4899528711)) (node (lf 15638257833) (lf 1130534360165761072) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140957193) (lf 734170311808974864) (lf 1153035867104346182) (lf 1140957193)) (node (lf 106114751783057) (lf 1143997876691763224) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449698319) (lf 135250333098102) (lf 7449698319) (lf 7449698319)) (node (lf 9224480056519836713138) (lf 140754334384208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819738705199775878) (lf 107215269134364) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 116559507521564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 738675560569667598) (lf 16577650839) (lf 16577650839)) (node (lf 14020088513050138345532) (lf 936849882931986440) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 1144031961552699420) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1130534358420930582) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 1153018271562596372) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1153052356423565332) (lf 1138821)) (node (lf 127005338443943) (lf 1008911880586788928) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 1135002774884286510) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1044925283906158628) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 3318163) (lf 8560181059691454447664) (lf 15944059559947)) (node (lf 8707655931444491223180) (lf 918826692624613392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532530700077023300) (lf 8265006131814288850990) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139104127590605) (lf 1130537659237564472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 1008895936393117712) (lf 1153052362060709992) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 6715398552731947221016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 138001997414408) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 1130537662861443182) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416393365) (lf 95668787241006) (lf 12416393365) (lf 12416393365)) (node (lf 101717107875993) (lf 918829986595848220) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 698140415546802196) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 140751447654408) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 128104984289447) (lf 1008918477656555596) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 1008911880922333248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3457393) (lf 8560226100085774745656) (lf 112711552835717)) (node (lf 97318524510375) (lf 9297942718657935556624) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 9371954894725486215220) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960495) (lf 1130537660042870852) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 819738699561877528) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 9297978751853001097240) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 1130481581190922252) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001705) (lf 1044916484389896200) (lf 17249001705) (lf 17249001705))) (node (node (lf 794649) (lf 819749701120606252) (lf 794649) (lf 794649)) (node (lf 499755) (lf 100060390408220) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 1130531059751780372) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 8707800028486463782924) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3162439) (lf 8560081973902582349860) (lf 1105927)) (node (lf 11611234443) (lf 1144052852273938499) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 6715398563727063498796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1130504673351368752) (lf 15638257831) (lf 15638257831))) (node (node (lf 79174434898054) (lf 3416479) (lf 8781695121958818873412) (lf 79174434898054)) (node (lf 26941189365777) (lf 92369177509912) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 1144037459110920264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 1130538759688732742) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677910035) (lf 13087604764) (lf 1677910035) (lf 1677910035)) (node (lf 65424633159703) (lf 8265105198911463276568) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1130531059214909452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 936838887815544840) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 864786796906020910) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 138546787188764) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130504671606538262) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 9076861011850404134926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 1153051257985663012) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 774698303697944592) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 7822338316140471222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1130538758212337712) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 107212047613968) (lf 9076861042636729712710) (lf 5435957261)) (node (lf 106114751733905) (lf 819747501359153176) (lf 106114751733905) (lf 106114751733905)) (node (lf 1504262754050588686) (lf 137998238859272) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 68727329169461) (lf 1130534363923857512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386017198214) (lf 112163272884252) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 139649252048924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 1130500273023090702) (lf 15101255893) (lf 15101255893)) (node (lf 9445872513900345131228) (lf 1098979471933243400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499013) (lf 1135006070465912884) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 783720904437121068) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 8707691946493453205524) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 1153011674626949142) (lf 1138823)) (node (lf 100617059360903) (lf 1135012667535679552) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 98967321378868) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1098968479434702884) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3514795) (lf 8781587024572645507120) (lf 42333143965709)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 614411) (lf 9298167915131978907694) (lf 614411) (lf 614411)) (node (lf 1135037413930598604) (lf 891820488761327684) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013707411) (lf 1135014318145765392) (lf 1153056760375722092) (lf 12013707411)) (node (lf 29140480991253) (lf 8264925054926368129048) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027423888) (lf 138004279394312) (lf 14027423888) (lf 14027423888)) (node (lf 16577880247) (lf 140754334629998) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329101) (lf 100066833752118) (lf 1946329101) (lf 1946329101)) (node (lf 106115288703129) (lf 1135002771930857500) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 747682760227078164) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 140753058463752) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 8560181045397803286550) (lf 2483134469)) (node (lf 128105521160357) (lf 1008922875703066708) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620096901296) (lf 139649252048968) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891648401546) (lf 3195253) (lf 1153051259327840312) (lf 918828891648401546)) (node (lf 105015240155279) (lf 7822230214356251344912) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 9371864823832450269238) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 140754334285892) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516071190675) (lf 89620398800920) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7896071238244798824472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 1130485979237498892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023609) (lf 1107966880112607240) (lf 2023609) (lf 2023609))) (node (node (lf 1946361873) (lf 107213927022636) (lf 1946361873) (lf 1946361873)) (node (lf 11585104751533025017898) (lf 1135007169977434140) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820701) (lf 1130534358286712852) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9076861010750892507148) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 7674728330355460833316) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 6420151563962208682000) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276964839618) (lf 7527082324569524437036) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 1130512369932877872) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 3539325) (lf 9076861041537218084932) (lf 95667109314694)) (node (lf 4362477613) (lf 819738698689249304) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 9298167936022699835476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260282928) (lf 1130531063778312272) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3691175955) (lf 95668450738204) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957927) (lf 9372080980121890029592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949585891398) (lf 1098963530625744908) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2072827) (lf 882802288551657480) (lf 2072827) (lf 2072827))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 1008918473160097820) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 1130512368188047382) (lf 15101321425) (lf 15101321425)) (node (lf 3277077) (lf 7305586274501646270484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 8707800042780114944038) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 864770297587531792) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 8265096202707324796972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1130511270958104632) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 878296495001272336) (lf 8707908152260916215888) (lf 44533509398537)) (node (lf 864788446912512144) (lf 1008898685709058072) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223437) (lf 137998775795720) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 1130538761970434152) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 117653516083228) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 864785690750451740) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255833) (lf 1130511268139532302) (lf 15101255833) (lf 15101255833)) (node (lf 9335178535360133824700) (lf 1062957271447273480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 107214598111286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 918828893258481708) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887)) (node (lf 3277089) (lf 7674728321559367811092) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1153030366190682132) (lf 155653)) (node (lf 10846928735012479320070) (lf 1135007172595253302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 810743601713020974) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130504672546062372) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3490135) (lf 8707691961886615994416) (lf 2885804043)) (node (lf 103915728511117) (lf 1008885487810871312) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 9372080991117006307372) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501005) (lf 1044936279022436408) (lf 8389501005) (lf 8389501005))) (node (node (lf 96766755192972) (lf 864780748316999696) (lf 9003074071839315427408) (lf 96766755192972)) (node (lf 7717953587) (lf 7084324427007554584600) (lf 7717953587) (lf 7717953587)) (node (lf 5436416017) (lf 96767425511432) (lf 5436416017) (lf 5436416017)) (node (lf 16980549813) (lf 1130537662727225452) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677893641) (lf 138549404860444) (lf 1677893641) (lf 1677893641)) (node (lf 1405158271937314840) (lf 1008900880973791260) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843353) (lf 1130531059349127182) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902529086) (lf 1062958370958917640) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3506479) (lf 8707655918795945803798) (lf 1335435)) (node (lf 8486285992611741450374) (lf 116559171977288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691389105) (lf 918834390816620598) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 9003083061446384140336) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 8264916043329066860560) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 7822284277342989189172) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 1044942876092203076) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 15944596496403) (lf 92369916723224) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 810731500642664472) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 134150821412872) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 666610811518697480) (lf 16577650871) (lf 16577650871))) (node (node (lf 157234323701774) (lf 123156577935456) (lf 157234323701774) (lf 157234323701774)) (node (lf 106115288604825) (lf 918833285130780700) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 882790749048438804) (lf 2056403) (lf 2056403)) (node (lf 141304224555201) (lf 7231790286609372577804) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 9076861016248450646038) (lf 10000375941)) (node (lf 1044936279962468516) (lf 1135030262339436640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1614019) (lf 1008922876038611028) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 139279) (lf 3309943) (lf 1153030369411907652) (lf 139279)) (node (lf 8781505959783715651750) (lf 1008885487811231760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 8265060184905422045248) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 1062958374113345606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 810731505810817156) (lf 1008889885857701912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 7822338305145354944536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416787) (lf 1130500272888872972) (lf 16443416787) (lf 16443416787)) (node (lf 16443580601) (lf 891795194289242120) (lf 16443580601) (lf 16443580601))) (node (node (lf 4362280977) (lf 1008900880973979692) (lf 4362280977) (lf 4362280977)) (node (lf 2056381) (lf 963875879145439260) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 140754333892628) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 7674737325460087685134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 8707800041680603316260) (lf 10134610055)) (node (lf 26941055082509) (lf 7526956208386795044880) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 1062946279485440048) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140973577) (lf 3473791) (lf 8707800060372300988486) (lf 1140973577)) (node (lf 97318524526737) (lf 963853888912588824) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449747471) (lf 85221547401228) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 1130537660848177232) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 107214597963804) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 105564391079964) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038151) (lf 698139315632504846) (lf 14967038151) (lf 14967038151)) (node (lf 14020088513050675347548) (lf 140749299908616) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348927598900822020) (lf 1144021519413788718) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 1144030862041055260) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1062934734277804054) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 6493992585651732906004) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 8707908119275567382548) (lf 548883)) (node (lf 88859811120685952352403462) (lf 105557948653632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 954858789789138990) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3473755) (lf 8560172052492199690288) (lf 13624270987)) (node (lf 130303739076749) (lf 783718703803252752) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 1071957876786708536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114361021636750) (lf 107212047974416) (lf 1153055658985029712) (lf 114361021636750)) (node (lf 12282388627) (lf 9297933715856727310360) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 107762541953032) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 140753327317100) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094462613) (lf 139646432993308) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 819750793317302300) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007691) (lf 1107970730014720014) (lf 1007691) (lf 1007691)) (node (lf 9445881521099734106302) (lf 1062963868517138440) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7674674279463350894614) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 139646433034307) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728433) (lf 1135007172930797622) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3285391) (lf 8560172056890246201400) (lf 95117487743109)) (node (lf 91277957880799342247591950) (lf 7527055287578597376016) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162573) (lf 7896161325630509187124) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 1071964473856475204) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004497941) (lf 810737553325326360) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 9297969744653746339864) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 17181138952) (lf 16309182611) (lf 16309182611)) (node (lf 16577896681) (lf 882786895388639240) (lf 16577896681) (lf 16577896681))) (node (node (lf 794653) (lf 783720904101576748) (lf 794653) (lf 794653)) (node (lf 7084382990303170461848) (lf 1135006070465789980) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9224371956932425629850) (lf 936833944576983060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 7231916400593078714404) (lf 13221666949)) (node (lf 3154485291) (lf 1144037459110920259) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1135030262674980960) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 140754334040102) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 3219847) (lf 9076734940747651481668) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 8265105194513416765456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 9371954901322555981888) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 1098987171132375110) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087049461892) (lf 1144003925751349272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 9371864807339775852568) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 891797947766325260) (lf 14295802005) (lf 14295802005)) (node (lf 2105529) (lf 1071939182068416520) (lf 2105529) (lf 2105529))) (node (node (lf 303139) (lf 1144008874291871788) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 112155286896668) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 792718756635082774) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 1153035863346249742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 1153035864822644772) (lf 13355901063)) (node (lf 59926403915789) (lf 9297843639466133225488) (lf 59926403915789) (lf 59926403915789)) (node (lf 47833655336967) (lf 918828887084433452) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241449) (lf 1098975076504469552) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175837705) (lf 878285499884830736) (lf 8707908146763358076998) (lf 26939175837705)) (node (lf 106114751766697) (lf 774711505085366296) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449665551) (lf 85221546491912) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 1062977065811017832) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 10939334684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 117659019165724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 747682759824424974) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 1044936275599491080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517145063557) (lf 1008905279020490804) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 1135030259721961500) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1098963531296833558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1153055654958497812) (lf 1204357)) (node (lf 100616656707719) (lf 1008911876090257472) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114341567) (lf 1144009974139043886) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 1130531060825522212) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888523) (lf 3375457) (lf 1153030368069730352) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 1008898685172187152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101424440460528091144) (lf 1008901980485648430) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104127590573) (lf 1130538758749208632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 1008885487811190800) (lf 9076870070726705397868) (lf 5570207763)) (node (lf 1482805) (lf 7084333434206809341976) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 114359611817992) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386390070) (lf 1108016360619688046) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101165338640532) (lf 98967321215011) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639145) (lf 954858784151683100) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 1130485979774369812) (lf 1810635) (lf 1810635)) (node (lf 17249067261) (lf 1062977062656868360) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 128105521160359) (lf 1008918479804039244) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 112161460944968) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3482023) (lf 8707800052675719594040) (lf 774698310208405636)) (node (lf 105015240155303) (lf 9371729694952907980816) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 8265006136212335362102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 1107993270875504708) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840616371656237074) (lf 864780748853870616) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702591025317) (lf 864774696171208728) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 698139315498287116) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105591) (lf 1062930883167813640) (lf 2105591) (lf 2105591))) (node (node (lf 532497) (lf 864785697394393132) (lf 532497) (lf 532497)) (node (lf 516139) (lf 918834384642424860) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1062934734143586324) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 8781587004781436207116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 8707655926492527198244) (lf 1006706695)) (node (lf 15772000427) (lf 684626310076760080) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 882802294390292528) (lf 16577847527) (lf 16577847527))) (node (node (lf 783705509597364358) (lf 3441021) (lf 9076843027138708570180) (lf 783705509597364358)) (node (lf 3288719405) (lf 774702701744455704) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 9298167931624653324364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 140750777180230) (lf 7315726385) (lf 7315726385))) (node (node (lf 3691192343) (lf 94568939094044) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 9298122867041077215256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 140748494503944) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 95668450951214) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 139646433034268) (lf 1400987) (lf 1400987)) (node (lf 139653010940118) (lf 882790749182656534) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260685) (lf 1153051256509267982) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 6789194543922755797030) (lf 9739988966106397196292)) (node (lf 90673421238059478307651596) (lf 783705503086903312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200121538) (lf 8265060173910305767468) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040960235) (lf 140749300785200) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 92369916657680) (lf 1153051260267364422) (lf 44533509398541)) (node (lf 864788446912544936) (lf 864783497632940056) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1504262754050555918) (lf 85222083428360) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13724904574675183108148) (lf 1099005862830047336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963870385950048390) (lf 116559171977244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 783720896249823260) (lf 1515577) (lf 1515577)) (node (lf 1761493) (lf 828747553117241358) (lf 1761493) (lf 1761493)) (node (lf 9445872513900345131196) (lf 140749836845064) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980123837) (lf 810742502201393196) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 140747891458070) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 9002839851673342902292) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 6494001593950499291158) (lf 1204359)) (node (lf 127005875364007) (lf 1144019869408149568) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 954862088324022324) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1130537657895387172) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3162467) (lf 1153049059767681072) (lf 42334217707533)) (node (lf 26941189316623) (lf 7084324422609508073488) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 891820486613844036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161191059) (lf 1144003925214478352) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 9297942723055982067736) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734800) (lf 129752774836232) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783975) (lf 1130538762775740532) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 105564391891008) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526453) (lf 1144009971319816220) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 1130494775867523092) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 1108015258624950280) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 1153030366324899862) (lf 4630618117)) (node (lf 128105521225897) (lf 1008922871206674499) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 963882481718313036) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3228021) (lf 1153052358839484472) (lf 918828891447050372)) (node (lf 131403519221903) (lf 8264952072126085890064) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 9298122883533751631926) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 936857584546742342) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235091) (lf 918841536568459288) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 8265006119719660945432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 738675560435449868) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248985321) (lf 140747420631048) (lf 17248985321) (lf 17248985321))) (node (node (lf 4362313753) (lf 918828892922937388) (lf 4362313753) (lf 4362313753)) (node (lf 1564861) (lf 1144014369366392860) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1098963531162615828) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1153051256375050252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 1153029267752779812) (lf 2617368583)) (node (lf 1417261) (lf 6641512492847125954576) (lf 1417261) (lf 1417261)) (node (lf 954875284410613892) (lf 7896017206044386557996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781927) (lf 936845489918836784) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3359103) (lf 1153051260133146692) (lf 1187857)) (node (lf 3288702993) (lf 864774695634042904) (lf 3288702993) (lf 3288702993)) (node (lf 5436432455) (lf 9371954912317672259668) (lf 5436432455) (lf 5436432455)) (node (lf 1657385142991847472) (lf 1062963871671484496) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5838659603) (lf 107214061027356) (lf 5838659603) (lf 5838659603)) (node (lf 105015777091751) (lf 94569274638364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1540278906820018198) (lf 1130537656284774412) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2089211) (lf 891809487940616200) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1008901980485607470) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 1135019264605519900) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 936833944711200790) (lf 15101305041) (lf 15101305041)) (node (lf 3326229) (lf 7674521155976508391444) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143287027277830) (lf 3359063) (lf 8707908129171172032550) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 79169669267472) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575395639430) (lf 9371900847131911159852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 891813891691561016) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 783715955024183312) (lf 8781695128555888640080) (lf 97316511015053)) (node (lf 864788446778294416) (lf 1134999475275661336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 663629) (lf 90170355646472) (lf 663629) (lf 663629)) (node (lf 139104664576213) (lf 140754334580840) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301653) (lf 117660831105052) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511056563710617616408) (lf 94562832187420) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1761433) (lf 891797947900542990) (lf 1761433) (lf 1761433)) (node (lf 2089087) (lf 1071964470836232200) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 963877534855512118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 954857690277511212) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1130494776941264932) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 8560226080294565445652) (lf 90119)) (node (lf 10847144912193109418018) (lf 1144014371850010678) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 516151) (lf 819750800967778350) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3359067) (lf 9076626843361478115376) (lf 9597722763)) (node (lf 130304007577741) (lf 1134986279256293392) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453641) (lf 7822230230848925761582) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389500973) (lf 1130531062167699512) (lf 8389500973) (lf 8389500973))) (node (node (lf 114358941237388) (lf 864770297789153296) (lf 9076861048134287851600) (lf 114358941237388)) (node (lf 12282405043) (lf 7527046284777389129752) (lf 12282405043) (lf 12282405043)) (node (lf 794705) (lf 138000520839176) (lf 794705) (lf 794705)) (node (lf 16443547829) (lf 1108015261108060268) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 138546787147804) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 1135001672419213340) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665344664) (lf 1062934733740933134) (lf 123159665344664) (lf 123159665344664)) (node (lf 141304358953199) (lf 1071965570347876360) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3522863) (lf 9076590800270807924758) (lf 1597579)) (node (lf 8486322021408760414342) (lf 117653516124227) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744817) (lf 954863187835650102) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136398098436) (lf 3211625) (lf 1153052358302613552) (lf 81000834017453136398098436)) (node (lf 61026049777679) (lf 6715398548333900709904) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 8265006135112823734324) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1130531062973005892) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 107213659242520) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 7527082313574408159256) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 138005084798984) (lf 7718232147) (lf 7718232147)) (node (lf 140204310421687) (lf 675621309442588680) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 237593) (lf 123158389915744) (lf 237593) (lf 237593)) (node (lf 12953526441) (lf 954862082686615580) (lf 12953526441) (lf 12953526441)) (node (lf 1728667) (lf 1130511268542185492) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 7305577262904345001996) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 1153051257046138902) (lf 11074117765)) (node (lf 1044936280432255142) (lf 1135030259721961539) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1630403) (lf 1008923975550238806) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1107976778201088038) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154255887) (lf 3342711) (lf 8560226106682844512324) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 1143993478645612560) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 8265096213702441074752) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 1130533262130511942) (lf 7449976937) (lf 7449976937))) (node (node (lf 954846693886673028) (lf 1008913529116033048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 7896125281440327368728) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 1130504670935449612) (lf 14832804037) (lf 14832804037)) (node (lf 2007225) (lf 936831191234035720) (lf 2007225) (lf 2007225))) (node (node (lf 6509764625) (lf 1008913530458210348) (lf 6509764625) (lf 6509764625)) (node (lf 1564851) (lf 1008911876090232860) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 1153030365788028942) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 8781587017975575740452) (lf 11208351879)) (node (lf 59926672416805) (lf 7822104113566684741648) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839069255) (lf 8264961094718503436332) (lf 5839069255) (lf 5839069255)) (node (lf 7047258185) (lf 1130533260654116912) (lf 7047258185) (lf 7047258185))) (node (node (lf 26939175854089) (lf 3506559) (lf 8781587036667273412678) (lf 26939175854089)) (node (lf 106114751783081) (lf 1008889885857382424) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449698375) (lf 129752774959212) (lf 7449698375) (lf 7449698375)) (node (lf 16443662547) (lf 1107999867945271376) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 105564055535644) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 11274879004) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 1130484879860072462) (lf 16577650887) (lf 16577650887)) (node (lf 14020088513050675347516) (lf 882806686598234120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 864790088998453300) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 1008923970718318620) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 1130533258909286422) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 7674584206371291693076) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 9076861015148939018260) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 107215269199936) (lf 100617059377319) (lf 100617059377319)) (node (lf 1040447) (lf 963865989043896366) (lf 1040447) (lf 1040447)) (node (lf 7315726437) (lf 936838892849070116) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1153029268558086192) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 819747500822282256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114361021636748) (lf 918841536031588368) (lf 9076861061328427384936) (lf 114361021636748)) (node (lf 16308953267) (lf 9371720692151699734552) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 138001863180296) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 140754334613612) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 139651063988252) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 864786790262095900) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558312547454173258) (lf 140747891392526) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9445881521099733975230) (lf 1071971067906097160) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8781478923887937257494) (lf 1089541)) (node (lf 128104447402149) (lf 139651063988296) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695665) (lf 1144014372185554998) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3375473) (lf 1153029269094957112) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 7822203192758487072784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 9298113875234985246772) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 1130534361507938372) (lf 909359) (lf 909359))) (node (node (lf 46731190542357) (lf 810731500307120152) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 7084369463003828371480) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 17181925384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023669) (lf 891794094777597960) (lf 2023669) (lf 2023669))) (node (node (lf 204817) (lf 878297596391964716) (lf 204817) (lf 204817)) (node (lf 516157) (lf 1144013269854748700) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130517865612050452) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8707655913298387664908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 7305703376888051138596) (lf 13221798021)) (node (lf 3154468875) (lf 1144037463741677664) (lf 3154468875) (lf 3154468875)) (node (lf 46734412161093) (lf 1144037461929738336) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 828759098861748272) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 3375485) (lf 1153035866970128452) (lf 96216999387271)) (node (lf 1450033) (lf 9298167898639304491024) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1008918473160097864) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944113) (lf 1130537660177088582) (lf 7449944113) (lf 7449944113))) (node (node (lf 954862087250813060) (lf 1143997876692082712) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424767508503) (lf 7896161310237346398232) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416725) (lf 936833944040112140) (lf 16443416725) (lf 16443416725)) (node (lf 1908921) (lf 140747554865160) (lf 1908921) (lf 1908921))) (node (node (lf 319523) (lf 810743601377476654) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 116553870278684) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1130500273559961622) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 8707908115977032499214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 8707908128071660404772) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 9371630615761105649680) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6912925767) (lf 954857684640268332) (lf 6912925767) (lf 6912925767)) (node (lf 128108541542568) (lf 1130537658700693552) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44531361882121) (lf 89619861569552) (lf 8781695123058330501190) (lf 44531361882121)) (node (lf 97318390276241) (lf 783718704340123672) (lf 97318390276241) (lf 97318390276241)) (node (lf 1504262754050588742) (lf 137998104625160) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 68727329415253) (lf 1130533264412213352) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 963870386017198226) (lf 4832387100) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076626847213796245654) (lf 123156577386524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 1062950674377408520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229469349) (lf 1008913530995081268) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107741) (lf 1144037459110920220) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 7305739396888977145876) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 6493992586751244533782) (lf 1335429)) (node (lf 127005875314855) (lf 1008913531800387648) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 819754099502661684) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1062939682415673380) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932939) (lf 3408225) (lf 8560226095687728234544) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 6420241635954756255760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 1144009971320029230) (lf 630859) (lf 630859)) (node (lf 130307497500845) (lf 140749837656120) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10109185075051545919507) (lf 1008913528579162128) (lf 1153052362329145452) (lf 10109185075051545919507)) (node (lf 31339638579237) (lf 7822203197156533583896) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 138002668584968) (lf 123709085556881) (lf 123709085556881)) (node (lf 13798700558169410289718) (lf 1130538762373087342) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269907) (lf 98967322124340) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 963865983540641820) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 738675560972320788) (lf 2056413) (lf 2056413)) (node (lf 141304359002337) (lf 1071984262045827080) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8560172038198548529174) (lf 4630585349)) (node (lf 101716705222821) (lf 1135019269370642508) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231151792) (lf 117659019165768) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3424627) (lf 1153035866164822072) (lf 918813498284261508)) (node (lf 97318524477583) (lf 6715425569931664982032) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 963870381587365942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1130538759554515012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 864774695835664408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 7527136356769936703512) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045589) (lf 1130484879725854732) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023657) (lf 1071938082556772360) (lf 2023657) (lf 2023657))) (node (node (lf 794641) (lf 878307491996762156) (lf 794641) (lf 794641)) (node (lf 417835) (lf 954863182198259740) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130533258775068692) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1153035863212032012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1153018272636338212) (lf 1543577607)) (node (lf 11745452171) (lf 756688309945827344) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 6715425585324827770924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1130511270421233712) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667176464522) (lf 3473789) (lf 1153049061109858372) (lf 95667176464522)) (node (lf 4362477615) (lf 783709901133414424) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 9372081008709192351820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047094321) (lf 140754334302278) (lf 7047094321) (lf 7047094321))) (node (node (lf 5838675991) (lf 94562496643100) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 9298167903037351002136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1130533258238197772) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 891803990382395400) (lf 1040507) (lf 1040507))) (node (node (lf 1368227) (lf 107214061240366) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 954875276826345500) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297)) (node (lf 3522835) (lf 1153052356020912142) (lf 3522835) (lf 3522835)))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 9076590809066900946982) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 810727101253779472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117661100425350) (lf 9298077842039919706156) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726091) (lf 140754334122032) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473609) (lf 774708755769425936) (lf 1153052359779008582) (lf 3288473609)) (node (lf 797232803100295312) (lf 92369177870360) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 137998641561608) (lf 1712209) (lf 1712209)) (node (lf 16980549875) (lf 1130537662458789992) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 116553870237724) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 810742494416699420) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150809) (lf 1130504671069667342) (lf 14430150809) (lf 14430150809)) (node (lf 9445872513900345000124) (lf 891820483057057800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6641602578041397330052) (lf 864791188510081078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 819749701456150572) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 140747555692566) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 1153022669609173012) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 7305658333195195957270) (lf 1335431)) (node (lf 127005875298439) (lf 1144019866924638272) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575929) (lf 963869287578779700) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 1130538757407031332) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3195235) (lf 8781713125362212110384) (lf 42334217805837)) (node (lf 61026184060967) (lf 774698305577123856) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 7084369478396991160372) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 1130512371275055172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 89620398440472) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 9371729699350954491928) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034097808) (lf 138004547862536) (lf 15034097808) (lf 15034097808)) (node (lf 17114783959) (lf 140754334679156) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164998020038557708) (lf 112163273637964) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 101716973658265) (lf 819754091852234780) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 792718756500865044) (lf 2056415) (lf 2056415)) (node (lf 141304358772929) (lf 140753326931976) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 8560226081394077073430) (lf 2483200005)) (node (lf 828759099802173604) (lf 1008922877850550356) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 581699) (lf 1008918477992099916) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3342709) (lf 7674737355146901635140) (lf 918828891648401540)) (node (lf 131403384938639) (lf 8264961079325340647440) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9298167919530025418806) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 1130517868967493702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 9298023787849274884120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 747682759690207244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105589) (lf 747680004065902600) (lf 2105589) (lf 2105589))) (node (node (lf 6509797401) (lf 918841537910636588) (lf 6509797401) (lf 6509797401)) (node (lf 1548467) (lf 105557948629020) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1130537656821645332) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 7674584203072756809742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 7674737337554715590692) (lf 2617434119)) (node (lf 26941055131685) (lf 6715299469142098378768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878448541828) (lf 8264952087519248678956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 1130517867491098672) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3383707) (lf 1153052359644790852) (lf 9346855575561)) (node (lf 11215908654132681342992) (lf 83567715778584) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436432399) (lf 9298167937122211463254) (lf 5436432399) (lf 5436432399)) (node (lf 1657384043480219696) (lf 1071971070926241872) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 47832446984211) (lf 98966985670684) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 95668786282524) (lf 105015777091735) (lf 105015777091735)) (node (lf 1540295949585891350) (lf 1107970729880502284) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056435) (lf 1044931877552914440) (lf 2056435) (lf 2056435))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 1144026463994478620) (lf 4362575925) (lf 4362575925)) (node (lf 17248821457) (lf 1130517865746268182) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 8707538824106122330132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205143287027277828) (lf 3408215) (lf 9076861025044543668262) (lf 9740205143287027277828)) (node (lf 103915728511141) (lf 918813493921284112) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059469) (lf 878297594512916496) (lf 9076843033735778336848) (lf 114908697059469)) (node (lf 1466419) (lf 1144006674530418712) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 137999715434504) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910025) (lf 123156241842204) (lf 1677910025) (lf 1677910025)) (node (lf 1405158271937331252) (lf 918828887084204060) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843413) (lf 936833944174329870) (lf 1843413) (lf 1843413)) (node (lf 1720444884832141422) (lf 1107993268392067080) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 963864889532268588) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 792723704772952100) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 8707800032884510294036) (lf 155659)) (node (lf 10847144907794593103878) (lf 1144014369366499382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341879) (lf 864786797241565230) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1130511269615927332) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3391835) (lf 1153022671488221232) (lf 11476770955)) (node (lf 103915460010125) (lf 1143993478645252112) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 819750794525327406) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 1062950677531951160) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256140) (lf 878307490117713936) (lf 1153051260938453072) (lf 936845489248256140)) (node (lf 12148170899) (lf 7895981166252251250712) (lf 12148170899) (lf 12148170899)) (node (lf 663569) (lf 101165472088072) (lf 663569) (lf 663569)) (node (lf 16443416757) (lf 1108015258960576620) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759285257) (lf 138551552344092) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 1144008871808172060) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 1071941932995690510) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 140750776483848) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1153018271696814102) (lf 1335443)) (node (lf 8486322024707295297670) (lf 117660831105096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557171377) (lf 963870387090407478) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3309929) (lf 1153055656837546032) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 7084333429808762830864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 918833285130944564) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1062957274601717828) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190509587) (lf 774708756306296856) (lf 46731190509587) (lf 46731190509587)) (node (lf 93089501971846011145191444) (lf 7896017195049270280216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 135250333057032) (lf 16309199059) (lf 16309199059)) (node (lf 9372058511608756486326) (lf 738671705165299720) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237585) (lf 138549740724348) (lf 237585) (lf 237585)) (node (lf 12953526425) (lf 963869282075574300) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 891797948303196180) (lf 2056395) (lf 2056395)) (node (lf 1157564759124213952) (lf 6493992581253686394892) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 1153055655092715542) (lf 13221601413)) (node (lf 1044936280432255140) (lf 1135030264486920288) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1663171) (lf 1135024765116842070) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154239499) (lf 3449251) (lf 8707800059272789360708) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 8265060158517142978576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 8265105220901695832128) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 1071965573368102982) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087250813074) (lf 1134996726496591896) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 8265060162915189489688) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 882790748511567884) (lf 16443482325) (lf 16443482325)) (node (lf 2105577) (lf 1044917583901540360) (lf 2105577) (lf 2105577))) (node (node (lf 6510092313) (lf 1135001675037114412) (lf 6510092313) (lf 6510092313)) (node (lf 1564843) (lf 1135012667535654940) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8707800029585975410702) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 9002947946860493013028) (lf 13355835527)) (node (lf 59926672416781) (lf 7895891089861657165840) (lf 59926672416781) (lf 59926672416781)) (node (lf 6912811079) (lf 7527136367765052981292) (lf 6912811079) (lf 6912811079)) (node (lf 1621353597059760200) (lf 1071953478740197424) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898505) (lf 3539327) (lf 9076734941847163109446) (lf 44531361898505)) (node (lf 97318524493969) (lf 1134990677302804504) (lf 97318524493969) (lf 97318524493969)) (node (lf 5033746447) (lf 130852286586990) (lf 5033746447) (lf 5033746447)) (node (lf 16577880275) (lf 1130538760359821392) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 105557613084700) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 112161460944924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 698140415144149006) (lf 14430036119) (lf 14430036119)) (node (lf 14020088513050675216444) (lf 891813885987192840) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95119098552453) (lf 954862087988478004) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107765) (lf 1135024762163740700) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 1071941933532561430) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 8707655917696434176020) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1153051256911921172) (lf 1106053)) (node (lf 96218610196615) (lf 918839888039215168) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 1008901985317683246) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1130517866685792292) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3539291) (lf 7674737344151785357360) (lf 1155085)) (node (lf 8707709976289488486564) (lf 92368640999440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 9371765740242601426990) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 1098979474550980664) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 963877532305375248) (lf 1153051262549065832) (lf 1204243)) (node (lf 16308920467) (lf 6641611576436974796824) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 108862053597192) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 1099009161364930670) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12416393367) (lf 94569275613228) (lf 12416393367) (lf 12416393367)) (node (lf 12953526455) (lf 95662343831580) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 140754333843470) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 1107999865461932040) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3178809) (lf 1153022669743390742) (lf 872488965)) (node (lf 101716705222823) (lf 963882481382768716) (lf 101716705222823) (lf 101716705222823)) (node (lf 869299194305118384) (lf 954868685393788992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3408241) (lf 1153030368606601272) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 8264925050528321617936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 9298167918430513791028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735147) (lf 1098986071620747332) (lf 8523735147) (lf 8523735147))) (node (node (lf 46732801155093) (lf 819744752580083736) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 8264961083723387158552) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 698136016963354636) (lf 1744981) (lf 1744981)) (node (lf 16577896633) (lf 936830091722391560) (lf 16577896633) (lf 16577896633))) (node (node (lf 532505) (lf 810742501865848876) (lf 532505) (lf 532505)) (node (lf 499763) (lf 864791188308672540) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1044920335634071572) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 1153030365653811212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882795696851353733) (lf 3342661) (lf 7674638258362913259556) (lf 882795696851353733)) (node (lf 11745468587) (lf 1144052854756982908) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 6641611587432091074604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 828759096714264624) (lf 15638257863) (lf 15638257863))) (node (node (lf 783705509597364358) (lf 3391869) (lf 8707908145663846449220) (lf 783705509597364358)) (node (lf 35737416622125) (lf 9371954874934276915216) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 1135030259721961544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 1107994370387132486) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 11275624476) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9298113859841822457880) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 1044920335097200652) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913526968) (lf 792723697592205320) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 352291) (lf 819750800632234030) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 123151745351708) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 828747553654112278) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 8781713106670514438158) (lf 3195149) (lf 3195149)))) (node (node (node (lf 891803995751956615) (lf 3490127) (lf 9076861023945032040484) (lf 891803995751956615)) (node (lf 90673421238059478307651620) (lf 92368640638992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839052807) (lf 1008900880974020652) (lf 5839052807) (lf 5839052807)) (node (lf 1925227) (lf 1107982275759226928) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 79169333723152) (lf 1153049061244076102) (lf 3288473613)) (node (lf 106114751766673) (lf 810740302104395800) (lf 106114751766673) (lf 106114751766673)) (node (lf 1504246260973486094) (lf 85221680726024) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 68727329415221) (lf 1071984265065775208) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026202252887867526) (lf 13086818332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 138549740404764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 792718756098211854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 1071957873766367240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905424130181) (lf 1135006073083625524) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559221) (lf 1144052852273938460) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1107970730551590934) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 7674674278363839266836) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7674584207470803320854) (lf 1597573)) (node (lf 127004935774343) (lf 1135012670153392192) (lf 127004935774343) (lf 127004935774343)) (node (lf 17114325175) (lf 864790095776448564) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1071946881670430756) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3490145) (lf 8707800048277673082928) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 6641602564839673528336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876619) (lf 8265105211006091182126) (lf 876619) (lf 876619)) (node (lf 139104127393965) (lf 140754334187576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 9076897092324469669996) (lf 10134659219)) (node (lf 64325255864371) (lf 7895990173451506008088) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034097868) (lf 127553751547912) (lf 15034097868) (lf 15034097868)) (node (lf 17114783987) (lf 140753461534830) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269899) (lf 100066832859171) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 1008901980485435420) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 1130493676355878932) (lf 1810587) (lf 1810587)) (node (lf 141304359002305) (lf 1108013059601661960) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 8707745990788493377558) (lf 1409392645)) (node (lf 128104984289445) (lf 963886879429279828) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620231119024) (lf 123156577386568) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 9076861034940148318264) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 7527082309176361648144) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 1144014369366540342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 140750642962500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237060) (lf 878307490654584856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 7822284261949826400280) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 1098959680723648520) (lf 16577798329) (lf 16577798329))) (node (node (lf 794689) (lf 94568939323436) (lf 794689) (lf 794689)) (node (lf 1007659) (lf 1008906378532012060) (lf 1007659) (lf 1007659)) (node (lf 8389369941) (lf 1071941933398343700) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 8707908114877520871436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 7674674287159932289060) (lf 2617319431)) (node (lf 15772016811) (lf 6346364587667236257808) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 810742495758942252) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 891809493645049904) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667176464518) (lf 3506557) (lf 9003074065242245660740) (lf 95667176464518)) (node (lf 3288719377) (lf 810731499300290584) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 9371909876321398472788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 1044949473161969744) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47832447000599) (lf 107213926793244) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 9371954879332323426328) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1071941932861472780) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 828759092217905160) (lf 1007731) (lf 1007731))) (node (node (lf 1400995) (lf 918841538044854318) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 963882476215304220) (lf 2056347) (lf 2056347)) (node (lf 193520556802128) (lf 891797948437413910) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195157) (lf 6789077440436839301140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 7674737338654227218470) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 819734300642738192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 126457193447558) (lf 9371864818334892130348) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 882806692436803640) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957257) (lf 774698305241579536) (lf 1153055658313941062) (lf 5435957257)) (node (lf 864788446912544912) (lf 918826693161484312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448841) (lf 85222217662472) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 1108013062084804712) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910037) (lf 116561319460892) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 819749693805658140) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843415) (lf 882790748645785614) (lf 1843415) (lf 1843415)) (node (lf 9445872513899808129212) (lf 936856480001851400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113757855906) (lf 100066497462326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 94569274867756) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 140754333909014) (lf 1925351) (lf 1925351)) (node (lf 3178785) (lf 7305793440084505690132) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 6789194535126662774806) (lf 1597575)) (node (lf 6715398561535624495238) (lf 112155286896675) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362543153) (lf 1008905283852566580) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 140748495478820) (lf 6778560549) (lf 6778560549))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 9076861030542101807152) (lf 80999653353768227677749252)) (node (lf 61026184060943) (lf 7527046280379342618640) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 7822239241346715402292) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930401964) (lf 936856485035114564) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 83567380234264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 6715425574329711493144) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734800) (lf 130852286480392) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783927) (lf 140754334695542) (lf 17114783927) (lf 17114783927))) (node (node (lf 188431) (lf 116559508168788) (lf 188431) (lf 188431)) (node (lf 12416622761) (lf 864790088797028380) (lf 12416622761) (lf 12416622761)) (node (lf 1826971) (lf 1130500273425743892) (lf 1826971) (lf 1826971)) (node (lf 17249050849) (lf 140753461166088) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 8707800033984021921814) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 1135024762163740739) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 614467) (lf 1135019267558703180) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3252619) (lf 8707755023276515573828) (lf 1171471)) (node (lf 131404458745999) (lf 8265006115321614434320) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 1044943975603830854) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117108257235077) (lf 954846689523949592) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 9371810764144247308312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 1130494775330652172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985273) (lf 828744798566531080) (lf 17248985273) (lf 17248985273))) (node (node (lf 6509797393) (lf 963864889196724268) (lf 6509797393) (lf 6509797393)) (node (lf 1548459) (lf 918839882200645660) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1130538756333289492) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 8781442890692871716878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 1153030367264423972) (lf 4764917767)) (node (lf 26941055131661) (lf 7084234350616960499728) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276495052932) (lf 9297969755648862617644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 1044931880975925296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973581) (lf 3408255) (lf 1153055658179723332) (lf 1140973581)) (node (lf 97318524526761) (lf 918817891967795224) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449747527) (lf 9371954913417183887446) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 1130534362313244752) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 100066497314844) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 98967321215004) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 1130538755796418572) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 1062946276330831880) (lf 2056427) (lf 2056427))) (node (node (lf 10773132750418740527108) (lf 1135002774548742190) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575917) (lf 1008922871206674460) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 1044920335768289302) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277079) (lf 9002686729286012026900) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138699) (lf 3424599) (lf 1153051258119880742) (lf 1138699)) (node (lf 97318390243469) (lf 954842291477118992) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 9298167914032467279916) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 936849887965347896) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559503) (lf 810737552788455440) (lf 1153049061915164752) (lf 114910844559503)) (node (lf 3691421747) (lf 6420241640352802766872) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 91269867290632) (lf 6510223433) (lf 6510223433)) (node (lf 16980549861) (lf 1130534364192292972) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 123151745310748) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423445291032) (lf 954857684640038940) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101239449) (lf 1130517865209397262) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884832141374) (lf 140750642249736) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1368103) (lf 1008906378532118582) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 1008900885806055468) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1130500274499485732) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8560181044298291658772) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x383407a80e3209e3ef4042802b03b2075c14183d905724262141c28324a14a1e14e8206a50b48bc7de528380da468a371c6e30c5e182244dc44311354a0602a8161000601e293fc35124d949f6019802f1f5149ee322855708e149e692c8059114e49de03c836f91221f2a1b6c36d078a0dba417c1cb105d49b60e6926ca4eb0a6406b52738026003c0b45271801e05aa937c1cd040e484c03c526d8c7a0174104526b888a11ca934c1cd022205ec1a4820924cf0584406926591561f7a931c06708ed0d0e38e871f02d90cfe1a183bd067d45fe036917ea4c3159423941718b2a163c20b878c82db05c400d816ca3971c7c8e5525f83a601140fa46a3822e050a34fc6a30bde1a7a92ec3c307761e543c7525b91aa205e45988169037211440d52598c76199a92bc24b0559495631981fca4a71aa43dbc50705b61eda467c2ad119e234440f5251810a02ca927c41506cd493640380c5040d492e43088d110d549263ad80d6a26f0ab43aa9136a48f026c5ec4815a48e20520f0c1cb007209ac0f05099810a033a84bc085016d425684b90990d8a4252902c3b9240a2332923c8d111bd491632d8226a4870e9421b523f836a48fa473c8e7107b0ee4422883ca4832384416c8c7105948fe0d6923d834e2b9291dc3a5085d48e63c3923788221aea91ac1b3035a069c56d5233810a02d2918c1970169149e29386e89173232c45c522f810a0342916c7850d7148ae1a58208a4531044217522785321af2912c01d0c11488e221845d00221282910c43d00c211c290fc30507b148761e083d30519486e0258144a433075432b8608a42f07340be835100e6485610492138d7e1f0a2b0c11d0ac214b2908c0770ffb1ff445fc8cb0f89209e45f8826a41f1afc451520d891e120c688520b9d220c7c6de520991a621de4638876a26b1d4c89a52078c121d7437385aaa40b237441a520387c21d92900c5b10ec547fe21d8450a3fb232442851fb8b2e16a426851f9869630828fbc1cb03c147d65de81af15b91d963a98764a3e7066453751f1830605f40c48fd694bf06a452f51ef85821af23b1c7530ec52976533815f14b947b610786bca3d736bc0c18d169b23364467b817719e536460c1817d1b211b963ae86e4a3d310ec308848908a11b9637285aa905f0c7c309803d03c502f61bf8807119220ba05cc0b9002202f28f3c4130eb61c5c3cd878ca3c30fac3448768896f173c8f044b38966161c25b51e58eb217243808778a3c716ec3419134a3c31d6c3ce87ef88261e3a3bbc7b90fdd10e62e58776829b1d643ba87770dc618a43044147828e004c0a6443788720eec21b51df8096116a3d7c021003603423d6c00d0f5e1eb28eec679094111ee035847aa3b71d6c38b878d0b321ba28ecd12d112515b6170915a88f711142b6865908f5475e20c8790a3ab189422c51d38c4e08b433651d183aa0d7c1198224a39f184c0f051cd888a1f6a8e5c4170f1547262b28478a38f075432882310445471638a85e30ccd470e18683d8a3830c141b451bf8096052219ac62f009a09f419a81fc906346bc41851bd804205aa8ddc8c9114546e612d82f6a36f045c0b747918eb61e42419c8ab106546b622291aca36b110c0e9804d00551f5e46587d6a36736246c385aaa36318cc026845c909b224442651af91961ff28d6c56708e9201632791a68fb7159c23c47b58f6a2012159c7b50fb502360cb808c85630acc15883d8a357022c06851a9888a11d28d3c44508ed469632e82c2a34711148cd51a1804205ca8cfc4ef22731eec3f8486da27221b28cec6730d71466e32e8476a33307541135197822e05a2434c86911ba224a09fc13b027e00aa8cac44508f5464e1d183f105d610ba8c8c445231f197423d518d83aa1974113518b90961f4645f87d0a3130fcc21a518791ba21a23ecc8ab0fb146162e184d0a3071d643bb5181919621228bfc65d044921ee46e887a8f771eec436488391a2205243fc89911051ee63dc887ea2fb21344488802a2f7172c26b517987e2454a3c5c75b0f1545de33391759092232c4525173832e03428b8d16522df19cc34d515985ca456246dc8db0db145b641488c711a545ae32986b8a2d3093c16151678bf217fc35c51658bda17bc35c51638d52457436d88db91b623744565161a27e1a1446a86d911631eec458513f87d244fa8afd12d119945763aa86a90ef9456e1f8842ea2b30e8c2175157873244828aac1d703b20f628a9c24f052545463ac83f90d2e1de289dc75322751f8e46887e2a29f07941fa828ca29b111c22485aaa297242c484802aa293148c29e51478a4615728a2c32b224d44ce89986dca28701ac23b51418d0a09ca89fc5bf0d0a1da289ec305224f093c1fa83d88f8344c442147b78ea60fac34286d9115a22bc3e087b710d2233c893513b8b7e1d9a44dc62f08bd1b063fd86bf9192201a06bc6bf0bee1b0206ac0d50032035a412c84108411efe3df88248f031d543c047ab8f56226c2f55137a26e1e0289cc8b311c544de47188219166208240ec8dd103944d636c8769226722bc898c8d1119d1fae46e87eaa25f23943f9c8990fe544b646e88daa2570ef41b4512991b6238c3e087bb119a21b4893c769224b161c2785123872e44861f7842ea23f0fd414747bd8f7a1f9a88ec49b099d446e33e83d30b55) (ReplayFast.packedGroup 6 0x1f2c41f88911152203c10382992132418c35690650ca64aca113cf5100b2418431d843d25b2485496b802d24fa036c40488cb109202dc0619284843f415c7a8805920c218ec21e821f0aa611c442b88511122232445387c3044e41a492c88c32559089e830863b087a3d4402c821f0aa611c442a88ab0fbe214446487c310a6232c42481d5044e415c2b4865b202e0604940800100f20d14016927d016e089210fc22720ae3d442a6904f186a405c03492c120d24bfc0ea90610c7622a4462925124b2088c10f85e30cae0d149438712986b089c82b8f5103024a74834855718694a760ea82271ea2016421e854d209e196c979883f0f9a000403c802d006a00c493e90591fca152c94e88a51196212405b925104454bce32d81d520c218ec4549251044601947de84eb20ca42649599062a55b405c03492f2844f4184330824320ae3d441138069255a4bfe41f87cd25e7062414152d381ba01da141c05905054b069289244a55b4184454930320d54a1e3549064a48b01a40ea83652489089e83086610486415c7a88059087a405c0c09287000201e40168035006249f482c8fe525e6089c834927b1c1a4a72113c1d5087a1534827865b25824a7445288cb109202dc1139251856a0adc95640b781b615348278f5120c2006492880b725314b0606d820d018603547de529d8886418431d92592132182c9609062a50f3d4480b906100b210f43e6883f10b222a493d906924b2183c3969066a38b22a446291c4a42f1f343f09280a2ff07548bf428380020a0c03c454d857215328cdc1cd250d15362a6844525fe3d4482b92170aca159c2bd9069202e06041a68af123364b4a90bd0571ea206242a68f51242e3f949808445253a01ac23c5301a602418294ec03120ae1114830901700aa4a74246905925fa4c1a94ec44520c201e43e58891101e1b3498490650caa11e290bc54d25fe3d4490b929ca61f014402b930da31e412294ec44520c22bd424690590a96012c22f85ed08e5485e2a684451ea216040c6901700aa485c94e802d006a019c82c84790bda117a985c06b08e9485e22280f500e61f2c448880f261211e431a86590cba41a490b9048a6134184036806720922a3c7de530788f24c0632a86cd20c94bf6830806d252241249499066a5ef015c97b81d520914bde02b80552092405c8bfc35f22fd2a3e31e92a48a9b3d44830905d090e0164547874520ce4c0c45388910f964bec02c843d0e7241a483084870e8a419c98188a31192214493d90170c7611c42a988a711221f2c9808807022e153497b9059009605241c492fd02de412403192a51f7941ae833873d20d52a3e7a8905703122a3a2a6c05920c2121c2a5854d20b24bdc92c52f581d601da547cf5125fe417482b92f5202e2a3c830848715e94c1644a85d6951f41847a8905d090e18ec97f82cd02ea4c040c687cd1fca20fc01880f5115249e454790990c16184408690630996416297ac05920c2121c21e818125ea49ec834872d20ce183c92c88a711221f2c96f53038c1e49621b0c65b06c14c060ba9061090e4b7a916c67324594bfe83082cd0cc20ae412352fda0c218e421e848700b211c493d8553202e01a40b7811725f73f9401892f9830601e297bc035114e22443e580f500ed466e036919aa5eb4184243885111921f0c96f52f3a0c2121c21e852f0a96153482c803508a622fc03c52f18c4a19b2977d21300e54bb640885eb107e2282964c06b2591450e8a19016a5d7019c917526980ba49a295ec0570c8e4af223bc44500da11da974c18706464b9e1a580bd00f9499e02c81790222499a972c02101b1499e1a8855724ce4aa2971c62525554b8640886f3107e22f2955c54b255520d646e883507714a960e692a4a5bf03d400052d983024b6296ec62100f54b6e2ff86bca5b301e490992d786924aa296ac1d522fd4af603e86df0e2a4af440852d38e460db2968c44308bd4b3e2f786bc8fbb23243ee52cd86920822960c4cd08c1132e22184ca918717942f185e10aae49ec1a6885711861c522a6c54b0a9a4b0482c407d839a01f2965c11102c14b2632791cca38f0ad48e352c78bf617f401552c58532034a945c43d06a249ec954928b10ad4b0e22286210997011c266845c897f132c25f85aaa393111432691c8a583186c83352bf8e2e182295ec83f11892276465889d0bd5230e44888c2a577075411252b983063f9295bc08501f6034a915c1cd00ae01f6323922a80f719cc34e400180f6000403e436186c2089295ac43b006a114a959c6730d79062e0c591b6a563023c08652af883e0e02955c443255522fe45f8848a54f07343238351041141869539060a55b41942758fbca557012c22f52a9839a192410451d18ca24742953c74720d548560e681810692485403d52a58536081a951c29901b14a8615b91c6a53f0adc1115299a5323d4294ed0172537067c7de5299a0c6036c07180f51f7a413c3629065252f0aec06a524d839a493294ac8a70ccd4a4e1a48323017a49b2948c00f003e18bc947c54908bd4a362a58144a517224440752898b36133a05bc285016e128c2669059006a1142928c00f003218348318611050a416426680b6a13318343334e0f8ca61c9c2ff86c29c1b47f445142b98e9641aa141c0db00623f9408b803520b2110c93e802d1c1e)) (q (ReplayFast.packedGroup 6 0x10da835c64f2329031e06387aca0d31d4c894421fa29a087a112c22f0449237602b926e91a3121c93c48cb8ea6478a464c75322c1114621d845088e718f423948c780ae4b9a460c75f223522d61f5914090eb110c43a48b380a62a3a455c34b2579228602b92e8913f015c95246e388861b8a44cc0612515225e21e927a9123018496b488f8396473a446c75323c11dae3a9876a83bf072c0ef41e38396078a227c43b089d115621d8454841707341054203839a080a238c43d08e1081e0e68206840b073410247838eaa1e0a3bfc7550efd1df63aa877c908b1d4c89f47678ea61d9a3b4c7530ed1045642281148feb21143fa47e9908a1fa241bc899106d21be44c889690cb2264437483f913221923e6c83f0f991ece44887b290af224442b48639166218a42ec8b310b91b8646386e09053231c41447d591a21f523d8c8d10f61218646888609073237441c482b91ba20aa445c8ab11811fe645587f88f9f232c3e747a991921ea2370c8b50dc117ae45085ea9113227c2f5458d911e1632443c8890b192216445858c907322142c64837911a16323eac8870b190ee641c83b88f6320dc1dc41158faa0452006c7b100191ea63d4800c8f671ecc00650678bfe1a6a832c65524d5418e03092a8a0c31114931456183a64952293c75d0a4d078630c81e0889311242b0505d8b9e497282cc44723b910e63ac8438a0af110c8ef456d882215b23f7c75b0fdd0cd60e98334a09f01ac8d650498886475280bc06b23993f9632891d2823f065408f46e98eba1ba212cc1d704b11e263ad87888f1b1d6c3c6478f8eb61e3a111c1d5044508860ea82208943111c25041fd83a607f20fdc1d303f507de0e981f683f3074c0fc445b8886116a230c44308c119f63af867c8eeb1d643ba47738eb21dca3b8c7590ee10c460ec83108a5b112429641f583a607d23bcc7590ef13ef61f6913a88bb110c22e4459888611627d4c06923a13d4603291c6986b01b48c648c5888646c2454c5cb22a121d6263845c90ab0f341e3836888bf00ac2fd8222852f083406a42098c7a073422f820885230a441df8296902316341dc8811111911d6222855308e9214e01080b290a319548d348498ce61a623e5c63b0f9646ec92c44cb8c56132a41dc41522791f9e3f383b91023226441d480784b6027a3efc6570d711f6e41f88108f97073421e880710a2082423883450bc7154c0b744518076026c228454d8ba2475a23cc6530ce61822239c07d08bf483c33343598e6610da112c1d5044a088c1ac82b086c307541b040b79ea2418405b848d090e416482e844308be014402b80552092405c32e87da88bf3d4483080b7091a4164221848720ba153482784790bc6152c025845f0bea17b4315862f20c6419c23985530aca159c83490170c721f2c36f8715118222ac406926d20921b14117806d253e41922f1cf5120c202dc2469059090e41742f1856708864c2a2f1cf511fca00c423c9061016e121c82e854d209e405c08881790bc6154c2b290690f9605843ef88ab101a49b494190488bc741847a880b7090e41742469059109241a4429806700da3ef482485e324fd214e8308f51016e121c82e848d20b2110c23a484988861f8632c92608bc7201c46487c300e64a6406e862b09963ea223ccf5120c202dc24690590886121c82e85e30a96012c22f85ed22863d4483080b7091a416422185e30a96012c22f862f20ce17b4243905d20ae11e42a9856520d20d3495e8477209111e67a89061016e123482c84430bc6152c025845f0bda121c82e847900ce4a6a2f1c0b71ea241842469059090e417422185e30ace4c2a2f1d0571ea23f940c380b720c2121c82e90170222178c2a9856520d218e41a681610fc220fc46287150dbe41aa2f1c0b720c23d44243905d20ae3f940c3848d20b2405c97e84430cc211e432c865d20d20db4121834d03262bc21b1c8d110e9089e0359190843f1b942d5811d0a5902de2a6904f1ea2418405b821f0aa615942b39069202e0d8c82b87cb044e20fc3e687e10bc51f2e1a28351209208bc96a45e382fa4a021b1c34d0302089c41f9216844f18e48e2421f816e15348278f510bc6087c02b92f7045e412210fc5e3016e3d448308855202e1f2c10f90690c724bec035906103160d141af9049039a089c104421f8f9602dc42a901700d6178c7a88363043e21223e5c0b710aa405c03585e3031e111483087cd0f96214c41f8891209222a440781cd0c7a08241a2816f0026199c305860f0c22419c9479058918714dc229c43b08a5089e408883f1152199c307822690ab3d4442a817d109121562f190610f9622444078853209249fc39c906890a702dc15cc4450571178e05b84451ea24c3c82b85e31ea20624424c0b7088a3d44830800100f200d4018927d20b23f942a591df099a4a622f1c0b7088a3d4498780b7088a1f2c448880f0bc601ac23d906900fa4c32389c1cd0411178e3e58891101e02dc2229061202e0a0c82482b980da463a141c1cd0c7a4b3205bd05d057202da113c74520cd087e0c592b8816f087c82490571ea2016405b87cb0bc62244834880f00f902de82b8f510312415c10f9049044e405c7a8805920c218ec1418001016e018c4238fbd1192493205bcf5100b210f4141800100f2003c05b927c8bc70734830863b0f9a) (ReplayFast.packedGroup 6 0x121c92c41c3838a10b48218f9b261a3e6c0e18fb90a8a229c1b7929e838b444c2a29299221a18dc837861303894be615a932aa5a700bc02992d28c6f15148899299221a18dc97c836f114e4c548f490d8a62b444c94c910d25f20dbc45385450c6e18cc02692d10a92475c88b517f845645fa97cc42d20863e6c97c930d80ae016483e822721e14bfe2b39190a5f315147cd81c31f724a7e017880181d201da216c5451f36070c7dc802f00aa20048899299221a10b494f52cd846a0ccc0fd442da532443488986cd085a427a911c54922ef0134968442d8f861afc7cd80550a8a070c7dc911322ee3f44275931d21e241f421691a2a2ef03fc97f480182fa01e22a2d299221a2004821917720de184c2a251779f362004821805503863ee494c910d091e441424390f1091a436498a802f1e123c1431988c5009a12e426192d10ac6152c806817900e646a43e186bf0859200694c910d1f36121c986454583863ee47cd9315005e01542a2817d00e515167cd9299221a123486c848721e2123c88281c31f7200bc7848f050f8a1f0c8d786bf03c610b440085450ac612e48d385ed0bee488a2a2c4c30a8a116482b862f201a0c9488b442da5324434889806d00ce10b2400cf9b2532443424391a921e110b683e842d1fa1158e2b1855f0b55070e94c910d1f36070c2478487091a441487890d9008e131c43a88c508b6182c2f6862f20de14bc2a59017222e00cc8069043064a05e408882599002078a0e1d299221a444c9668f9b0386014c7e8805720fa014415a92b68387070c94c910d22ee41bc3098259222618dc7cd8079252b0dbc94a42278ace089a975c0f5213d03de07b91048387070c8788f9b02fa413c82152d783063e6a8bbd113253244348bb8fd125ae03f494f52d7838643c48bb92eb1fa145de96b9177213d4b5e889929925ad45de7cd805304b245dc919c0e300ed45de7cd8053008a4a6488691130f860dbc35f88a722ee41f4216c2a5235909668899299221a3e6c01a90d9006641bc3198875253d070e88981c309d6137c7e880fd2209070e0e1802d008e011402190d920de096480642fb82f201e212ccf9b00b209641b792f884b34a64886911322321b3484f8611101e200c983888f216e096c21682fb05ee08bc14c91ad20f9070e88981c304b145de8899299221a18dc13f822903f2182c33341c39f364c5c882934722263e6c02c9299221a18dc0e184e508e24c5c882808f1e0e45dc806818300f21f148c0934d21b2131c9195177a2264a6488686371f3601640e1847109ca4c5c0478f072692471c86c861122ee4d36308933ca693444c7cd80592532443431b81c309ca11c498b9299221a445c3079105011e3c1c9a488a523024cf486c84c72697152c82b5349a532443488b860f2226071631b866683874c5c88280851f36016442c87cd269201dc03c80f5031205f40c181c3038a427c85b9043201a018c08b91190bba10b45088a1500554d267cd9347806600d483790d9268b18cc43a5343846a4c9485b53418c4a21d299fc04b238d21d60238874a67b114c8ff85b50a464cee25a933990c622128cdc64323354cde11c8627066207ea99ac643113d4cbe190932ea6673e6c03b80730302061c821900d25924b8c878848121b14cc630f91fea63b190c01780dd26394cbe30e81e2a377187c8dd467d893619f2996c30506d54cae07f82f4a653193c830532790620dfa400c801026946e68dc81dea64b06247cd532383fe42dc821836d18430d2461053218c4a436298fc64300ae039c98ec2a5263701dc98cd213040d4c5e26f9112a62b03a47cd5313a592410a461c8c3222d4c467cd818102f242dc198900ca5cf42dc92fc74922310d6e32e8222856305f47cd425989d63f42112d2e704fe07e492f85ed0bde0cac11282b10032088412c835b07b14b9e19792e6a61f1d34886530da09e43c2985c03904c647da984c741222d4c1e01f831f03c54c0602e83490e254bfe88c85dd0a394bf631881faa5f717b48d3411f82ca047a97bc62703f14bce18f882f25d320c41c152e7850e07d296cc4c722094a7694e9042a5af1b3488652cd8d9a427a962c6d522094b0631981fa82a305443d452bd87e210bc95cc3c705254ab64738782801b1f4400652a98c6607e294fc6cb22094a760cf8fd0a3e73ee480680df23e54a6e88692998e8e4462947c4e1220920063ec8800a3bf0d248ef528b8c26199a943c2bb256d13660cf904289a7134c2c984d8a3bb1afc942906300424772942c64900c21afc9628206a4f70af432b9198a27b0af489e52798dea1822937c38d085d498e08b91bea4c30c1419c525d84ae182292ac5f70d31021e33d808704b1462e30b80810076099c051918b23fd49462e28770a49b18ac34c521780ba0a0a90ac15b0f5947a63088666a3c7170c26751e18ce61b8a8efc611041147761a2816ea3af183c333518d807646328eac61b08a5474e2a592d0a3a3166c2ef51cf8e8e10da8e6c58125a1471e2a7889aa38b382470585aaa377129c8ff51b18c4219b2547c05b151d46b631e8206a31f19548ca518d894e47a28b0c62b08b9454633591438e6a1d048a0c6e90c111fe63d28436806f02040cc8037014207243fc87d2a27f0adc89ec657044544ee3089258a0ab1d1c82a5129967606a4572511b8e76))) (q (q (ReplayFast.packedGroup 6 0xcd47cd8fd100a6066c86c803524be01dc3e186bf044241f4043834506da1c4c8318282810f021c94e4461a4ea081a043c461010d12a62a9926a810f021c08b83351f363f44029819b21b200d492f80770f8647f4110907d02d205b4035855321e2192423844a581922962230c087031a4a7219acf9b03364364246910d090243c4964929c8337021c110907d1f363f440298f0703363ee4971854b221a0cd4837803305464d1c03b848f25b2415a151c613006618f402987c50f8646bc35f888f03c622cc8d6871305fe0f8c15082a3083b20d44098272866b021c196c04b0c66474a0cdc19b221a021c02591c7222e183c110907d0c7a3e6c7e880530386152c96885ed0bde18cc837832d1012489c103432d9f3600bc8d7932f03c642dc18982f98322051a136c5f925b5066e9718087844241f47cd8fd100a6403401884d9216e061c0cd80db00e6031c82188111fa23e6c029822120fa403401884d9216e061c0cd80db00e6031c82187c30d7e1f143eb92a5213e021c886826d21b20cb417c9104865b3e6c0c3803102023ee40cc93090a6e0c8c09b426d844241f47cd84d9216e40340188fd100a6061c0cd80db00e61f0c35f92a5213e021c88687c5235e09b4990906e84db18940e1864b022708dc3364087844241f426c90b71f363f44029900d0062061c0cd80db00e61f0c35f8713068e081c15182a1254a427c1b788a70f9220cc3e291af105e41bc8f990d9009a18cc2309105091e021c1c186670626179408981fc810f3e6c7e8900d09b242dc110907d0336014c018818701b601cc3e186bf0e264a9484f87c5235e20bc83791f321b21184882848f0c6601341a3820705460a8414c836f114e070c3528f091e0a3c1c33385e50c1e4464089911703fa0cd419684a5011e021c1ec841d0f0e0ee441a87b1102e233446f826d0eca1e0c3818c82894b3f4480684d9216e088483e8f9b0336014c018818701b601cc3e186bf0e264a9484f87c5235e20bc83791f321b20414230c633009a3e6c0188053030e036c03987c910661f143eb87cf02023ee40cc8081013e028412d84a3094a11841ba84a8a3e73e6c26c90b7201a00c47e88053030e066c06d807306de229c8dc48118c920a0e31e90f125924432063c7c30d7e1f140e69301069204442f480c70405066e7cd8fd101c64c4c84f900d03360a0c20d8f9b09b242dc0c3822120fa00c47e8805300e61f241b78833114e204483784a521b20e0c1898323222e18c40fb8237221a18f48dcc48d23d1129602684a50ac120463e488331f36061c18f8382895314bc09b44a586260e0a0cdc283201a3e6c26c90b7030e00c47e8805304b64c4c84f82eb268e01cc3e291af05ee41bc13f91f282273e6c8068031044241f426c90b71fa2014c0c380e700e61f143e781cd1e0e096c13f8fb90102028c04f87ad094a12a40cd811310210bde18f81de85074c4c84f900d0506182c7cd84d9216e00c47e881c305ee443432593330cda1f143e18237235e1afc83792cd063e0a648dc42f78c161844309860f21b241bc9119116850740347cd84d9216e061c0188fd100a60a0c07180728507088483e82f7221a40347cd84d9216e061c0188fd100a61f0c35f828320864d3c46890f0a69f4d240e142f7a626427c8068f9b09b242dc0188fd126661f143e191af0d7e0bdc14c92cca6673e6c02980e326654b36110907d1f363f4402992cd040d4c4e8068f9b09b242dc0c3822120fa00c47e8805301ca0a6c9a78073221a1f0c35f92a5259b080c3248349262643c217cc4e1259243c217bc2f905ee08dc12d91f720dd136626c900ca4bf4d1c7e844d99f363f44071925f221a4d3c84f822120fa18f47cd80311fa2014c26c807706de229c8f490d90cce182c309860f20de445c02692cca2ef18cc8bb44d99f36070c24390f10caa405c26c534f844241f47cd80311fa2014c0e180e5151e203c1b7807300ee05e4243904321e24d2632a9016a68f038c7cd529b8c3a0c9403987fd03c50886110929aa657153c0a55321a65e4c22957c7c910664aba98bd2af216d264e8c08f9b005e230c3e781f703f6096c026809f21b210ec30884530262049c4c987ac9187182c319863111864362919c1c30cae48cc7cd5113809218c419b81fa8443070c32b822122254c5643e8558a5cf011c22d4221a5ce43647e8822109c2441488c85dd0a2e14742638102a5cf18ec7cd84870442427c7e880e500a63c1c01a861100ee1f143e184e109ce46048fe910523fe11c4251934d011e4464950c5dd0206146a947c60f006219ee0c388d08703184c98542f38c660134230427d881e455a112c08920b108860e182b70cae3f4413e910d254208c4007806d00d20884878930d044a1f2441993150d7a035c33d841725ce0d148218f9b06e606041b58381077a0c1420d81fb05e60be414a8101251d4c5696781c2a61b3e6c24093210cd909f60e186571fa23e6c13e82252467121c88942259f36014c9698fb9044a41bc0199232844b070c15b86571f363c24782822904fe011411181f9044a01a431990b7208643640c0929f806a01e213ec1c3056e195c7848f05253e41bc11482230442003c06b86bd082e17bc33d81f903f609f490f529f8386195c309842d222711dc87846378b56151608d852c885b0dbc4538f9b038b) (ReplayFast.packedGroup 6 0x121c1bd802d006a4364018900d005e3ee413c847104d241bc45188a70d7e0dbc15880f6857f09a48378f9b221a121c31d81190a960cc40a3427984d241bc7cd910d090e18ec003885910ae1f344538119046a0cc484f8279050f152c0a342799f3605d496f411984d241bc319910d000e021c0e18f091e0a475c88b83370a9e07f413f8147048a019408c40f7866a03dc0004119810a18cc22181d30056046409c813b03fa0bcc1438279015e0f6415f80d286f709a48378f9b221a121c78387c323fa18ec35f847105621f244198007010e070c1bd907d00ca49ec114822b068a4c5c84f437ba21a18ec7cd848704d241bc78387c323fa11c41bd86bf02be418a1bdc087221a18ec7cd848704d241bc78387c323fa11c42a990430d7e0dec83e9063068a46b414c806325ca05ca1bdc08700c609a48378f9b221a121c78387c30d7e18ec8fe847105620dbc45387c910661f143e78007038649ec15e82290456427c85b842d201a09a48378f9b221a121c31d91d7222e18c41a2808700c6107c1bd831301ea17947dc808501b117960cc80d9002201fc40381fc885b09a48378f9b221a121c31d836f114e475c88b8049066e045c216861126564362158c55304d241bc0038f9b1fa2444c82182b104561f2a158c26920de0ac4003907d048a418c1a2818b0bc9444e0038f9b0302055c85b9063045641f27e8c08700ca018c83e904302ae418a783cf9b00ee01e497582b1a686001a134d10d000e021c05f81c30d4a3e6c78381db00661f5c8788059090e09a4032907d04820b341dc82b100f10ee630980330f8a1f0c8d786bf111e078c8d683e304960ee2158c08700c60ac482142699f3644343eb90f1090e18ec02c8033010e3f447dc9105222641f413487fb10061afc8fe836f20c611c440080770aa605d40ab80db23ba410a889cf9b00b2121c882909f000e08bc85b91132233062440051138c2610b2882c03301d648441c04fd183b64434003808703860214943909f04820af406980fd2589264e15e80d89187021c03381c30caa46547cd81810ace410a400c0e900011f5e0438283038509a68868f9b0066223c13082690c26078c0e18087017e1a9478380570772203c1b78800877318f402b91ad0e260bfc20180bd855a20841dc40078386021c14188c31f36001c837803313261fec8fb825b017a036c0e187d7010d264e05e80db21e2070c043822120fa19247cd8057132502f687888c30386021c110907d0c9202f47cd800720de00cc02b80bf0d4a3c1c03b87c50f8646bc35f91f703c6418c1038a9187c60bfc201824b0f62207c16982ac93271afc103829901a9230e003906f0c26443430e9308910b173c3c647d785b6427c15d82f4817b021c0e18f9b050643c424380bd22190a0e0338850817b070c325930c800f070c7cd80bd000e21448788487221a192c313866c800f02f40e1800710a243c2126c10d1521001e1268007261d09367cd824d201a00c40e18087044241f432480bd216e061c46e829925ca070c043822120fa19247cd8057049a403401890b7030e01e43e191fd08e2154c35f9063068a1f148c08283000e443405e816f0fae436429a93088faf189c02691cc8a6b14dc8ea424d800e44340e180bd1f36021c110907d00ae012499b90b70506045c12687c3264a1f5c03c424d822e070c043822120fa19247cd80570d7e47f48318471068a154c0b940079f3609344428007201a01248898331222e07ec3078534800f221412681c3010e088483e8649087a3e6c02b803100f21f143e186bf23fa081c2388299000e0ccc88b860f11a1001e7cd80312302230c05e81c3010e088483e8057017e1a9478381fb0022013402280d321b23ee406d861108a646344c98523000e1e1a442c24d0386021c110907d0c9202f47cd805705062214806803100f223743e182990d7e47f48318471068a154c8d080d9010d221605e80871f36444c08b91170c1e23443ebc035005e43647dc8085236909367cd824d0f97062485b424d9f3609341988183201909360ba82b1208609342f2d2d72019093605e8f9b0386021c110907d00ae012408b81fb0c161f2a05ecf9b010e018c821817d010e018c03390f11f3602f488684870506070c110907d0c92410c02b85e5220a2214198900d006201e43e186bf040e044483184031f36121c02b8331201a00c403c87c50fae0ccc88b8313026a14cc12648859f36021c03390f1017a443400781fb0c1614d631990d909b700d4468424d9f36121c324843d00ae073404380bf03861a94783831306620ccc8069117006201e43e287c30fae1eb435f8135040e1b5429a824d09b60ab43df858c8bcb3e6c043806721e202f488684870386088483e864900c6410c02b8335101e418c2f280010f8647f4408c15f08e11e1e8c08057039a00d430887ad08a647fc24c85b509e21eec44245e58386021c110907d00ce43c43248f9b00ae02f48868487066a203c103829909b3036c06a43359f360dbc03c8035005e43649a28fb88507070c0438221264641f205ec1c3010e088483e806721e2018c821800f0c4e07ec18993110e9a42dc448834901790886032913c833718f43334087866a3e6c7e880530336436401a925f00ee0dbc4538221010e47a488640878e9a021a110c087044241f431e930e810f)) (q (ReplayFast.packedGroup 6 0x21649ad512f881a44ba9dcc63103f94ede107823ca76b0e44109823ca7671064446c71d0ba21e32164c50b11190b1616483c705894ec63308246911b16bc93a888ca75f023c08253ad8a4620e29d5c20d06d94c369868768a753083442a82c2a74f189c0fe53a585b21a1c972c4fb25c94e8e2e78799274310643c753818b8a173c3ca85de855b032435982ac9587104c3ce938c94f717149c04a619586298453d539f8812092c06091378d5644da9cec41105e94e6e1d393998f4210ca8acc41122b1333e3ce83f30b8a333c3ba539787d61a149cac40d0186141c834539387e61e8c1bd539187e6460a9c7c40d226d4de6206871126f14e361f7839908654e2612580c905594b5e820819f1f9914f629e88d2a59b1aac61bc40d0f012d96209879708652b0e5618a6116ca1e843cd92d7186e4e2459988df22624b343428769108a16c45e750698d5241a29c5c41105d210ba9c4c3eb07d22f429c3c687270d31be31681f896cb2bd45b24c3798de06ac5bd4b65986e06ac5b253878a164dea530c58314c14e16204824b0d5a12540648f55855a3d54278535f88224d7a9c1c3e920861bc43f488d926b54e063d19182a6ff16ec3b4537d849610728cbc35f00d2465a9bdc2d3253149069208782a6f3057c3c1912fa25e068a9bbc835102609ba990c6851fa310349904f9b88120324356849509f63e6a5a0c39b08652bd61d28fd094c32d043d28a61086e0e9457a53758c5a07da530ca6105e22bd25a0cb41034a06c45e752278e3e1e32530d22714c12bd657a81a516c94dce3f98822a6e30c640ce536f841a0b0a9b6c84526d723348969369880e2b729b3c3bf07760ef410682c30f0a0da29b2c8190f7a06729b1c2e508694d861f987a121b14d7e1749156a6bb092c1698272a6b71a242dd876aa6b316ec446535790de4d5628285d6a6a7125425a53518f3e4432972c40125c94c863b49321119914f643b853ca69f086492753478f662222937c40f24dd230e28a88c28ff30e9c3fc523385de48ca43fc3e70de21d9a2aec87f0ab94d0e1c5842ea67307941838338a66f1e8421b53258a464c92999c8cd264f44b459953258a7a4c9443952238b8a0fe42e78795082e460c3c6878f0d1a488a992c49510714c5e0559316a647093c1718419058d2cce2068adc95872b0c562cac50b062cca990d12d15b94c5e053802aa6270bb40f2823ca623166c26a530f8c564b42986c83711ad4c260a7836ca5d710843e08768a5cb1aa446d52db87f21e7c2e2877486ab1c441aa877fa4821dfa943c495095d0ca637883e706521d9a911c65302993346896878095bb1aa43c04ac5a4462ef40db8bce95870fc456e8ac505de2b0c20983a7085d2b0e5628ac315ba4a1c66883a705de1fe296bccd1250f06ac5e94ccf8826173c219872f0f192b1656e8ac30b062b14649c4130f36324a666d1330ec5324e1f88b8f874e10ca562ccd1036a2b12561d28725ae2e3c1778a7b94f64b6c5614a7b836a06ac53d4b8f8ada333464981ab171d333621b87a125b60fc421783c5081a1aac3c088df226233340d58ccf0d561e0446f913117a22f2c2d886830ed248041f386eb16ca4b645d04ccf83560fc421783c714f62f4405785b1257a19fc3b483e71742453c5b24ccd9586333c9728ccd015e2f3c95e83ed0b7e19fc3b452e58b761a0c3b483ed179d4b6e0d381b5179d4b660f2833aa5af0e9c56e50d787e20b8486b52cd999e06ac5e852c5892a13c2957c14106794a76032802aa5331aac46d48078be2201a943c58315b9497e1d3843695bb497c94382ef14c329840d38adca50f497c9438b41968206ac56e5287a4be4a1a834d0690f014a1e3d28437074a2bd293ac8d710de175a92fc175034a06c49138b33179e0bbc3d28437074a2d92921c0c9034548ce3cd8434a44f06940d68a7a91b7236c3c051f5881e0e3c2174b33a3ea06a40d28b32a44706ac0d48cc0a3e71a14422925b04dd0aa641082a8a3ab1d5438882ff2559471e207838f086546861f990d8a33f1964935486d90da13b28bfc495227945b60af8465233e068a7cdcf9b09e10ca68b68328a27b1e0443684f0a2430f34147511788261e7421a5113a2be1d9a886c7030ee93cf604e8f3ca1e31c043ba50d985d2435e2088434a16f1044163509f8a8616aa83ec7110efd3cf622690431e7a12ca837c523267212ba821c3e30b6a027480ec131033940361d18fd185e210da7dcc2f10f4a490a7cdd13903453d563df88709e7b218c3f2487f90fe2392784c83f11ad3c1e31881f6918712842d5485991aa218c25a485780964582403c5ff0d311f5e207838522411f2e1c787f88bcb10340d1877f029e1c341b5454f841a0b0229fc62703ed10b603591a886f7103c1c68432866b0cd41bd806100be3cf21bdc3351eaa01747a1433580aa015c02c901c85e7187c98542bfa65e0c8499342b18c46189486b429780a603940394279830e4c1c3fe800084d3010c0a54007a532001a0e1c117031a05ba08cc649040d03de439853e810f4c2c0759210800f001c04381c31f364434134906f01ee015402b8059208641f4878917f057a08a49198c35216e427c1a288c3052e036c957800081ef03dc3eb90f081ef44347cd863b090e0dec0168035006200bc86c900d1f7203dc08c8191057d03de886863b1f36) (q (ReplayFast.packedGroup 6 0x3a3a6cac74d0b2e0f043bc81db0b520f3c19d8d95030e0c8470f8c5909ae012c3a38dc09b2b1d1c74a4c758e8e3b4a4dfc26712ae0f041e98293032a065c6ca89bf1c3246d402481eb04721d042cb85a909ae0f042d287790aa24f4c62c8b7d18ea31c437881311b754f4e2568e771d5e368c1918e1f8d06317a70cc23d0e92387a700d1ff117e01da4dfc2671e2e0f041e98293137e380439d8e1e9c03192c2d483c10b2e1de4600868317f24bc426b49bf84ce255c1e083d3052616a40ca8597032e46d402486270a7e135c70089bf278e1de470c53cd8a6e31c270ccbf90d0630024dfc267137e39da700c26707820f3c1b993cc9b2b099c78b895707820f4c14985a9032a165c1e781971c020dcc70c8d95236a012429f84d7279b0cf45fc873b095a3ada6cac64b257608846b480811b29386678b822d1c324a960cb89929c333804075826712ae00b46b493d901024a943e287cf1c32028a952c053005a01dc95282969c33128c08185189b2b03ac133802d068a4f343e287c90f9e20cc05184ad1c0a012c6ca93d306fe0c8c70f873b1c3138067f28e00a31712b48c54e018e9a38029ecc3c107a60a4c2d4859709aa041c05b84ab153d4f5e685804d19f53c5e36986c91dde1d1c78b53d59a8e12046a5865d20c14f4e0ca8175030e05e47008dc506be05a29e6c0eb005a16a42cf85970b4a4f3403b805900aa47149648dc4a79b03ac01685a90b3e165c2d292a5052e01cc6b4805926524712952c187030236546e2804b25924a8e70284811c114a569e7810293af01540bc92ca937f12b45fc49bb8b52167c2cb85a5032e060c14b89b781b246ca4dac651044526b62b2836a92af0f041e98293032a065c4db89ad03a646d48f792a30056255c4da826727a526d62cb85a909ae0f4c1e48d531dfa26d41618e39053a275c04e895a936b08b43668eea92af0f041e98293135a065c0ca81d3005617cc0fe91ef079226d44ab49ad936e0f041e98293032a0f240cb92a5252a4f244dd89ad0586075401589bf279a4f4e3648d56a79b12b49ea49bf9aa64f3470a49ada79206540cb89ad27a626fc77e8e15053a38e40ea93cd005526fe4d6819701b206540cb93d103aa00ac22189bea7ab110c3648eaaa7a726b40cb8d57053e036469753c9a7a64f246a95295a54a26dc1e083d3052616a40ca83c90b2e065c26b84430056075416193cf27a226b49e992951aa54f4e13182671c294f469e8829f053638f29e8c5a90b3e165c2d28d6b053a46ca9e7c19701b14a964db83c107a60a4c2d481950792165c0cb8e631a82399c6fe92a504d6135c221802b03aa0b0c71189ad054a03646b749b787820f4c14985a9032a165c0cb89b71cc635049518dfd254a135c221802b03aa17f471191a703c2395c3fd864900c21afc103829901b203246b752a59bfa09ac0ca8197137612b47298443005617d422e52a39a82398c2d481950b2e065c0e991b50056135c7298445095a395c51084811a054a5669e8d2f1a760a6c13289aca3df06540cb92a4936f4a8c1e083d305264a540ca8197136e09941338d3b03a600ac13384451a96065c0ca82651a7646d46a38d3d23de01843248ceb006a12049e551ef8c0217ec1e983c923dd4f2e0cb80d922e60a6406d931aa783484c03b52a583f2074c2f9802a936f0f041e98293254626dc2cb85a909ae4a944dd49b5a24606a44da52a5832a0f042cb8197254a00ac2fd860112ae1ae434189c923061e5c3ca89b503822712952c3c10b2e17f430189530d721a0c4e391830f2e1e5495289b2937706540cb89bb137a00aa4dfc9bd019235dc2568d2e936f0f041e98293032e0654221802b0bfa17d495192950b52165c22e92d1136e469c26a93c12796352c2328573137d4f060cb8195088600ac4a991b51bf24f048b98515035627029e0c197032a110c01591b507924f046b4829b13594f2e0cb8195088600ac2fa845d03c21ffc41389530c0617f41e983c90d7a0a64160917301b6145416e92a583822702951c3c107a60a4c94a81950b3e0f240cb8d531c724a9401581d30bfa180c70a8263234e3b0c4db8465254626fc40491af07024c2c775861d1e021ae438e873b0f194a8e0cb864900c24a8a952c3c107a60a4c94a8d531c72111476180610c92110c753803b032e346c075848100ee1f0c35f92a3a54a081c9518d84a52b06540cb81d50056110c22285f32796354c7538ec300764f3470a81f9045a346c77580eb091a016431d8611252a01da9e6c4431d4e187c01d84451d86346c24093cea797165c2d4844309ae4f3413289bd27a64f2c2cb85a90886135c13289bd27a60f0434193d11ac14f4e13284430782165c25686d31d461a0c75b93d193921cec3bc53cf80b2021a9e6c5f308864f3413389bd095a38140fc822d0da63a8a9e6cd3b03f208b49e5c6d31a9d26b60ca8197135a26ac01553c984ca34ea9e3c33303ed4f16106839104894f0e3af86790b554f060eb81d505814efe10a8240a26f0cdc9dc47098886111c26746fd8dfa1c2430442778496031413b43b18f76220213bc2d1081644da138c277076209c2862c1ab14f13e268628f8909024382986c48b09123e62904d0cd1efe123c86a4ac58ea64c32530ca61158945262db86f10ed648248a453bd85ce042a9ddc2d3213b1aac84e535b8b76) (ReplayFast.packedGroup 6 0x215e530804f000a4f748c5848d090e26ec69d8d471a9600cc31584c510ae11648d28d330a9249cc6978d5900a64a6c0ba8179258d26ee1e983c9005e4f648d282c70d9a385c7558381098a215c4018db706de26ea9e6d3cd16b94f76530804f27ba3c4a9efc09d15294f760cb8195236a013c24686cd1d5546961e983c9032e03648d29060a7b713ac6bb53d98d9a3b1a9ebc8511d314f4e6a38e6b8c5639aa9e6d1a304814f262a48458a78f0a649e753bf8f6a374a97fc6cd1db94b1e3da8d36a54303e40758d4ca4e703940758d2ea32f04348b9518b9a3e1b340274f138d9a347a757c653245939ae262807a9c3f387c32b86531c89387e789865b1c7912ae02c847088a319cc90c409f9ca63c5c72d404f8c2e397c04f8451009e00b46a0800507a60f045308d03091a123c2438e531cb6395c026804b098a0a346fe8d9d08b23abc0f1880306de12ac4abc5f70d391ed60ca856702d5114630886131ca601346fe42f98c72199a09fc1f10519013e04f802d002a005c30b8e5f1a8200141e983c1032e182c2f6862b0c5a18a4729828d1bfa39ac681804f091a0be4297813f08a6213c3e687b5265e3934074807700ae01544ab42f99cbe340c2468dfd1c3e114440181e3265e0c4c17c8e4c88a30dbc42691ff08a201dc02c80551cae405c6e5445188a202645ad4e1f9a0637f412382410322465c0a38dcb0626078c401836f02fa200204fc0051c3e3c5c7298c710c2e397c530847f013d450e23f8a609e2f18ac262845c9d5f152c2a48d9d064a39aa70fc0050c2e397c0cb81951d5e00ac2fa860307820f4c0e9828d1c3e396c6388a6109064b4472b85732329387e2d485971c3d3abe72d86171cbe350400285a90b2e110c22285f30c02394c2688e57231a122431d9181114a1a64739876d23ae39aa747c34b13f10d7e3a0835e9c3f134434e4dbb83522842638c195032e4b1a54fcd6f09d6399a4abcdcb232e388a425c6732285211e1e08597098a1d0434f835f8e8e1dd204fd1a71cad02460ca83c9079e05ac0b9818f06d100161e083d30526255c04f8e631a820014729804d0096367401686171cbe37f40f0880306de09ac0e58d03108e12ac72b843d00b2121c1af807716f6048c04887b28957405c83084aa908f397c6818847090e395c42886c51ccd211e6fe826b1a0606541af8bf702ea05e49df81691b95185e3a38e728957372c6b780dd08d1119e3fe807286bf2a7c0f04005813e3504731895707820f4c14985a90b2e112c30b84ad09ae119c1358dfd00923674681844b005a165c2d284ab06be47fc423884b109e1afc3e887cd18e207dc3188e6b0aa214dc6548bd5012e04ac0024c71809236746818195100205d40bc81871b963934939816b04560d142b38e2320c6395a1afc48d09020d7c72f44ab9a0601241e083cf0956123472f874d137f1d0419e44ab80923674681802d23fe212c42787d10f9a12ac074800580ea00140cc80a0895701246ce81831a05119e2cb85a90896135c04f8d411cc612b44ab83c107a60a4c23380491a0636742558e4d030e2c144df8c5903d62fe24dfcd9d16fa04c46358c71091a12042ba8e5f20d6395a255c4ab0c624f1c11c8e5f091a31aa255cd9d0896165c2d28e6b0aa24f32233c5970b52112c26b809f1a82398c4ab802d07820f4c14984670e9639ca233cd031bfa12b430b81e117f2200c123884d23fe12041afc8051cad027e04f8d1b013e255c1af8ea71aa600b42338e15009212ac775848d137e36ec3668efc9b774f3c15e8dbb1c7126fe04f895706be3a9c0168d530b2e16a426b84671c2a01242558eeb091a361496987c52302463476d92a11e1512ae75384ab0902201476144ab9d4e36cc25587c5230214d43a08f00895703ac23480771bc601649648ec288cf03ac179880306de119c77588051d860164240807688cf0bcc401836f01d6123496980770d9a361402b8efd279e0af471c435f9aa600b4026804b2792385468d8db301d6119c2348de309563bac44787fb0d7e0d7c4008073090e015c76192ff1c710d7e0ca8175030e49cc0b58e87068a159c1af8ec320c638e2255c02d08d2378c9648ec300b2060c039446980aa05e403944679aa61f148d791f707020bdc30e8eeb1d0e1d0c78040e181020384051409f87820f4c149809f19d6099c2d4859708ce135468984ab01e626fa233c09f07820f4c1498ceb04ce16a42cb8467089612b426b8b7d07820f240d581a918e6319c2ee843488cf0f041e9829312ae3c5c04f8ceb04ce4f5c685804b19e603bc0cc8a7110a2343c5308103279e0a6415e846908ce33fc10386c103c1027e04f86d31a9e1d1c6b04e1980b2065c06c82bd1a7a264e32493ca813f3c5c4ab802d1326386402c809f0da636049e78299057a38d432482072796202424091af1d4607840268e10813f016421e80eb04ce00b404086d31c3e3a8c026804b1c2236bc0e581e10ff61ffc40187a90fa20dbc04f812300e5387e07584812315386642886d31d7d3706256848d23fd36ee02b863d2795365624782831d7d2a7e401836f100126fe0868a9e932726fc30c930b10060dbc78b8957005a065c4028d95010e4b4c02c80571af6264c7164d9587821d0430c930b10060dbc0758267005a0f4c1498c7500b212040398d951d5e012c6dd874d030e))))) (q (q (q (ReplayFast.packedGroup 6 0x31ac510802b009207c46d78ca7025604c403a88bf089d024627d8059090a00bc0cb84df00ee021c77787c50bc21f3c0708d812796036415e8e34801b016c079804f100a3b5c00686cf1ddd0036027805b01e6201468b92a11dae353c0cb8195088a02440ea802b005a00142d48597001a134475184a7012a38440248daf15420884083819914f92a86339862d03ce1a7247bc6f50ee902562458094801b001433980f3100a353c0cb8195088a02440ea802b00b6013c1e983c10c5646d41468e110396098c34e804b1b5e345c9508d4f005a128c22b8283020e36045508a7111ee014c04080e1024e00328bec6f50dd12c8e0c3831f16451d0e31083cf0b4a19cc30487430e6e1ba289bc0772426466a74ac04b1b5539de6d581871cfd3166718848b1c51302602b92ef233523f676e848b1d55024640280908cdf1bd437487310ee90256179917d23750246231805b01e6013c1e981950782065c6a78d171dae38d401780eb00ae1b3c77780911d4646d41468e110482098c54481071b2a021c2f093ca8123015c075802f094e122c03b87c50f86460435f91ff0bc2227c10393c71b01016e079804f0122016c6a78eef1a2e025433791a31c6a015c8cd8809235e469c638804b00923a8c1798e108cdf0254079805b1a2e013c6a780eb01223bbc1e9819507820f240cb91a5058e360414f866f236a0a34708826302062a52337c04f01e6016c68b8095012246946a78d811dde36bc751866f234638d2337c43b0102014c01781cd233620243d6904f0222377a091c10315150256079805b1a2e013c6a78091000a0f4c0ca83c10792065c75f81230586075433784430c5646d4262802b051a012c9e480948cdf3afc68b8ea30c9b12045304191832a012419881910285048e079805b01223bbc0cb84eb01b2360204acdaf1c22098c0e58059087a03ac01783c1079e3bcc1a0861d064a4a6c9858c5916ea048c3fd80950f51016e42b83c107a6016c1468091009e0f2433782c70c9a23f47f293d11811301e71e8e2d180713ac6b5464d8122013c33783c107a6016c14680051fca4f441e482c7032e06548da8621079e1d3447e866d0c9e1934638874706d207c42188d23180e300c1ba8c049a4739ec2408e7691fb0f041e9805b051a0244027866f1fca4f4493983c9058e074c0ca819703ce00ac08188fc989f0b0c9e74a9b8c420f042cb866d0bee1d043a387750d31211e01780351a8d19be1e083d300b60a34048819707a60f2406c8fe50585016e002804f108e016c07a8091000a211c02d866f0c42013c1e983c915360b0c16386511fca4ca43368233189e1d1c8b9851514c24f54951826318be321663481ab16f1317e20f8e94989f0f041e4842e953702440278a9b252a4f3c1e083c9189e0f041e4923b15152a6e9e7804f109b040c42682d505a62a6a426c84d1529313e9e88651044608cc217484d85b22a9a376d3db1d3119be002864186be1a7a22ac61f010d016e0278091000a1884675835f0d3e1a6c33785f7032e065430186010056016c39d8d2a80b7342c68f83d30792016c22a8cef058e0a7c627445589464ca4687864108aa08cc336445588aa08b489b44559a0e348c30d803b08760f041e78cfb0676072c13183212616317c3fd88030f5621343768454989f348c1e083cf044608b41198cfb1a0e0cec1318321189d016e6858d230c36347c1e983c10792165c1e785a519fe0b0c14e93cf19de016c93e804924ce33cc2a8833d190a341a93eccff19f64c2c360919aa4cf08e43364c858a6e0c8c642513787820f3c29f91ef00920cf2700c6c1040d1ffe3a487430ee902460028673012238043ff435f8782165c1af4e83806600bc69d4e018c421a6c32583c10b3e0f242cb86b90f261dd4395878c8fff00140488e6b01e6013c6a78d171d4600bc3ff8e1105e6187c401836f18ea021c96980571b024a9471a4c758902214475f47ff8ffe2982322c049226d024600280f3009e0f4c1e0825b051a1ffc63a927d1a9e03ac0178197032a46d4751862d10a23afc02c86450c6a31c4329865700923bdc71a8daf24ce01dc6ef87c3012247f42a984aa8c8b214475f80eb005e19cc7008ef70c8a01640ca80770f861f1c8fe88270d7a225c25582991bbe154c16e816b031e107c7414e0190a23afc02c80eb005e19cc1e085970e661cb477987750c361a642518e00a4fb1cd400286730b3e0f248c587470f19462e32586b898eb03cc00283c107a60a343ff8c751a2d3a3e3988d2a98eb192c31681d30ce60f241e785a50e6a1d343368fe51a4e341c1b491511d1e33fa3ffc197032a46d442887ff1a2e215e3a38d2a8fff1ffc2408c751d7d1ffe75187471d6d03ce00283d3032a0f040cb8a6110ae03cc37d91b5051a39aa37dc85102a2123424393d682a3343c23f8d0a81e7001442b867314c2013c1e9819507820f3c2d281971ab2110c31591b5051a05446758cfb1a26098c01c8381090603cc3ff8d0f0fa21954141918f19de041c2b280e111ea128c30484590d421bec374415187820f4c0cb819514c235648da828d10ae013c24784872542353493e80b71d76072c13183810506463c3fd8803020e35f42b3836f11ee02040298ddb02a20a5a6accd59091a123c74f4d599a261224685485790ae29840278f13091e4bfa4ddc4691b55) (ReplayFast.packedGroup 6 0xf3c1e483670532033416e81a914ed29be00f801d0ce6182400783c10b2e0f3c2d2869b03fa1bf43ba922d0dd11d0e00e801f0c961d0a425c621003a007c1e785a50c96212a1c0c00d189e33bc0328cff1a062fdc6758381053a347c14c8d1700c633dc033800f14de1b4c68d4a6f9a1e31ac33988990d7a194c693438199de01946818d1700ce018c53782450702033439c8c3298d7343c24181511e2e344a619ccf719fe343c2cf83c9079e169469383710ade155c1a88c8a870333bc537806519fe01440338d0f0c92081c3698d1b101246bc1c08cfb0c5a018c67b800f1866096c0fe839d066233cc0cc817714a530ce677806519fe01440338d0f0c92081c405882705ba06a40d783a914a529be0328cff00a2019c6878649040e202c41386d31a36003c61982dd18d603340d48a6e98d706a45ae4c4f801a31ac687806b189d31b632a92b29867096c6194c6b801a31ac0348c4e98d7118c05f8d03001a0f4c1e48cff058201bc14d8ceb17ee040c5398199034a33cc0c68a58989f067c67b4c3384c631bc67d4bf797ee35040748d0297ef03d40778cea92b727740d5895a979723c4550c1a9120d2a762f985f50055287e70b84eb1ad126de3d0843493271b346ab48bf8be6180434e47ff9a9e098c70840918122351a3fec65123611c8e391836a8bcf06ac50a4457825e4522079c0f3124511562d4859f0b2e16946a582632389113e6c0829b1c690d863c98774844331c48d340f3834a253a049c3d30792313a048c2631c09016e23e8a60809f25140d28980801b0f4c1e4819700b600340498ebb04423b7402782c301b213ac6be404f80b6024c689800d1d760164093804f25423534079809107a606541e0819703aa113c14680b704c60d841198e7f0bce115c01584431d3e120422a445780b2115c02584811d3d179e73f8dab1cee119c17b4361816e098c75d859f0b4a179c7d483610ade376c772855717f9179e05b826307820f3c73f87411dc20cec1908bf288af098c03b80870f8a187c8d78e9f05ee3a52227c04f00b603cc00680910ca208841e983c9045a088c8cb82c6844308840028673009e03cc02d800d0122192c35e80931a263aec02c812707a60f2422782c1132638c2227c005009e03cc02d800d01220f4c1e0844f1fca0a32227c6730c424b7434d844f23f5088602d800d01263aec689804f01e6024400283d3032a0f040cb848101c23a7c8da828c812713ec0494127832a065c74191b5108d024e002804f01e6016c00680910b5206542cb81970126049c67d91b509a2088432581d30c4219cc35c8699079e16942828d2b0eda48b43ca86e914661822093c093024d09361ce823c844308846874127801a343c093822189be347a093c3c107a6076c146804f000a03cc02d800d01221884339864b25ba1a6c8fd844f0782165c33687ff0479038631080e08127001402780f300b60034048862107a606541e08197012612142458e99236a0a343678ec701c319cc1af869a8127013c02d92a101e6003404880931a9606540cb80e11a7646d442384df1aae138470c8d2e81c30164002862107a60f040ed8033051a01dc3e291812662351c26f8d570ce61a6c2278d3d09c219249e58d2e8127013c079805b001a024400285a907a60f042cb802f01c2076c04a828d0126134474c92dd0441024e04980e107820f4c0ed828d17ee31ac22183c107a6076c146804f00b64a840ca8197024e00ac08688f4824f0f041e981db051a013c017805b254200340258457153a2dec6368107024e369c096813100021ff40ef4127805e065c02c84df010e01dc2f087c5235e077c06c93cb026236646db820d24f50386027805b01e6003404880050b520f4c1e0859f0b2e1694070828d238a00bc31084df1c2e19cc96e869b23f6113c09340e1812600bc027805b25420014079800d012216a40ca8597032e46d426885e7186608b4716805700ee1f143e187cf0d7e03848cd824c8cdf1d3473d45e780b216a402d8597032e06548da84d1012600bc02792a101e60034048800500ee137c3e287cf01c2179c126c22d03a606540cb824d25ba079c510802a8bcf16a402d859709a230ca126c5a907a6167c1e485970b4a065c16189b68443137c755412780b2179a049c2210f861afc3e2804f04c6096c017805b000a03cc00680910c42093409384df0126385c33992dd0d3647ec22785e79bf2138432493cb1ad1113e22183c10b2e0f3c2d2866f2431024e26f843d2302096c01785a9032a167c2cb85a5032e46d426892dd1d5647fc2f085e70c363c3c2708645236636dc9e58e3d045a024a093d18104c6096c2d481950b2e065c70491b509a23a6496e843b23fe3b1c2f3861b23363b2c7168645045a369c049cb670126049a126c04f00b64a84079800d012216a40ca8597032e016402b8e2d1c1246d411684d104990886027826304b6016c95080f3001a0244110805900ae01547168e091bae08b48f78fa9009239ec6d3818700010886027802f00b64a8403b40918b5206542cb81971a9e345c76b8ebf005e4a84242843d00b213ec04882631c22074c8da84d11d462f2c50f8a21012600ac0248daf024e1f1403b4127a3021eb4093844e8123353c68b8ed71d7e4a8427d8059090a00bc2d481950b2e065c0488e1103a646d42688ea31796)) (q (ReplayFast.packedGroup 6 0x131c918409581063b6c4028ec31a3602540948d1b100a3b0c02c8d53000a08c471c8649034245cc6c280ed0192343a0d0c129000a08c471c80831db6201476180ff01da2982094c0831db6346c4028ec3032e04a4002864d1d4e1894336864b1dfa13ac6c280ff01a104a60418edb1a3620149a08ea70c9a3b0a076cd851a3601846a98195032e049c24080dd1d4e4b8c3a691b5018f38546d98e87030e01cc3e287c3235e1afc997807d1e021cb47824095a68219347534083812a354c0418047088603b46c282011c2a339468d803301ce014c25380fb1c7204a474380c700ee1f143e182a3235e1afc775932f00fa3c043958f04818f04a47438083088602546a98047094e03ec71c8d1b01da361402980e704023854019848f1a3e3bac6f1862523a606046d980c700e504a668d8129091e1d3477541298106110c04a8d53008e129c07d8e391a3604a40768d8500a6039c1008e150066339403b931f05463bf4775865504764bc2094c0ed040202546a984f507a60f04147810b077103ee0ca819703aa01b4015408384023854753861f008210ec27a85970b52133c0768d85039602546a98ce5032e08bc06d8d1b0916014c03b80fb0f8a096c8c091af0176114c0f1804307c636cc18c81290f5a020c08582cd0342107215dc28f017508be27a8ea701da36141008e15012a354c1dc825b1a36039c245805301f7187c020921123ed03b61008e15012a354c27a8197045e398c07d83b904b603b40338737019e3a9c14c82bb056a010430f8efd1c72190c68d80571c0247da076c22f1cc602546a980fb252e03b47614737812a354c02384f5045e398c07d83b9032e019c0678c7105760b7c77e92f10d963baa117c2011c2a02546a984f507a606541e08197059a0a3c11783b901b6346c01984a700ce1cdc01581d51c72298468f82831bc62a6477e4737812a354c68d80471d4e17a62458a60894f346c7618477890a29821dcc5a90b2e065c05c80b3008e133a117c597032e005c38480ba840329841008e39012a354c022822f00a2346c242848f0916347c7618eeb1d4e378c03392e3252236146d980e700620ee411c8469018e3a1a1dcc62707820f3c158c74d067a07ea117c0951aa601140e98195032e46d4117802a8403080468d422f888a3a9c23e8ec2840329840ca8197090a122c7618ea700da46d2076c4df1df9025604782011b0a025407682b11c71025604a8d1b09ea16a42cb808f09aa122c1dc40ed812a074c68d80ed0402361427a85a90b2e023c26a8195032e11dc77585e9000a46d411b8ea7094e26745b3802b009208ba2f4c02f00ae01dc3e191fd0d7e019c0318ec31bc61924408906288ef346c076802f00ae01dc3e29181012a13d42d48597011e13548c683b9918a3a9a04acd1b005e03b41008ce51c2a0254775848f08ee38e402b86cb00ee44141dc44778402361404782b180ca001415a8cea812b385404a8ea714c218942218d1b09ea16a42cb808f09aa167c1e785a5090a0ac422e90491d86230400780150c9e47242a49140812b346c01780ed0402361424580952376398c4278f510f9a38e415bc05700ed08061008d1a845f06646d94201811e0804117800d00da1cda117c5e9045e3a1c100802f011e065415882b7045208c49698e151dd61f143099181235e078c8dd932f105e0c4c7538f011b66012c995435b8ca211da117c2010bd208bc15bc2b706b61cde2708ec28bd3138c77e4201811e138c77e82b125a6484c10042b189ea16a42cb84d5090a123c2458ec31dd63a9c312845d2092003c2b9918e840302040298e3909c63bf46898de3039a00bc27a85a90b2e023c26a83c9079e4b4c3e287c306de46048d78159114e138414d8ec31cc61954100871324da17a43238eeb0f5a001c08887371b663a1c1b382b11c2a08dc9788c23094e3a9a158c4f50b52165c04784d523764cbc75382b100961172100c4f50b52165c04784d5069208041a88e87000e1cdc775918d1d4e23149458e149a3f12142478ec325923baa689c4e31dfa13849a48ec29a1f4c6496947499d0e1d247854159839a1afc10382030bd205643d44d07890a3652679c00f01b133ae0cb8ca780ca0362645cc3118d706a45b64c63834a2a0a628ce5b1dba466c7184c4f8b7e0fb43b44c3382be1c446f74a9982fa3022546ce5f090e395a413c827070129be0d2893286b701b41ad482789c61d0e2708ec6870316a42cf85970b4a35f48d984df1af50b760ca928c84cf16a41e9859f0792165c2d282c7151603246b78d7d23664f4426f806d1af507860068c4f19de019467f806319ee0e0441381e10472341c1a48ceb1a060b7468d826707820f4c14983cf07920d9c5fb8a99019a314416a842f18c50786413800d189e33bc032838105ba346c67580671a1e33fc0318cf719f608f40f087fb0d7e1d0c8314827801a003c6278cef00ca0e041e083d305ba0a4c68d8ceb00ce343c67f806319ee4bdc67d81e10ff61afc44890631a0e1d0e1a887371a4d0b761c0800d189e33bc033806519fe018c68183d307920b7468f82c3053a3a3c61942dd870200346278cef17ee1d0c16e480ba45a053216ec6730c9618840318cf700ca33fc68183c9079e341c1b383490d7a0334546823d14de096c0318cf700ce343c0328cff1a0e224440588270692) (ReplayFast.packedGroup 6 0x5642758eef0cae19cc028862d003a007c043825b23da07e2043c0050ce6020401783c10b2e01dc3e287c30f9e47f4051889709463bdc405869881070244006805117ee00141e983c91d06048c03b87c50f8646bc8fe829b087a02841608219058e01a410780831cbe38446a78d811bbe072c04380810f5a17840ad8470810710f45fb800d00a23a0c03b87c323fa487431d8471010635a469d8dc50102056c0af89970f51020e5fb800d00a201dc3e191fd0c7611c421e87c50396020c6b78d411b96020490a40838c2618ec00291050daa338c697808327a6353214dcebf1cae11544478e08814300340508241042e0144002809102460bcc30e8a1f053644144c9461da5660012179c00d0482085c0348bf700a23a0c0028091024601dc3e191fd0f8a46bc00e8e5f1c22353c6c08ddf05e6021c27588971d4618747778ef723c23bca091d21d001a003c5468123090e056618c84851dad048e75f848f091a3aec74c8e6b27b1028690e8091001a003c00280a102b20a6c091831908aa35ec0648bf08633121c2408f171d45048e5fb809102b216a42cf85970b4a048c18c8bf7001a014474180770f8a46bc14d86ad05a6223c777429b953e395a0acc09101423a0c90e800d00a22fdc00286731cd605645468e5f1ca601dc30887c5230247fc35e84a30bda01ea0accbf7024648745fb810302b102865fb8107151603246b78d810daa35f2048cbf7001a0f4c1e4806d00ce0b04050921d048202440838737151605661698a888123003403680a104820f2403383d305820144007800518da3c5c0488e351bf2388c69e81591c51024600680510122399c7778e171aae3aac0acc48d22090246741921d001a01445fb80ed101e0dbc03b8159054a2fc41338091091a1ffa133ce5f091a394a076c6432336081c1528d6e81430f24006806707a601b4160806b00a22fdc0028267048a0284636874901da399c7298e231ade397c6a0848d263903b6076829b1b0e1b346c0429b8f8e1f0c35f819111664cd477741919c6a1b3471e40ed800a1d24423815901da12347148dd3032222cc6d1880f06de11a2076c159108e353c6ef8e35089e03b20accd81091a35da050c00d00da099c122806700d601440078bf70e6e02840ac8d81091e35f20acc0050f9a123c6ac8ddb1a9a38c4987802f01020a6c2a581591b561f0c23447cd9a9e377c71a844f005e03b604081590f8606442348dae8143019c035806d00a202846a78ddf1b0238d422780ec81430144036806b00ce1b546be8ddb1a9a38c43e3802f01020a6c05047c780024b4c25347378792003403383d300da0b0403580051c4635bc72f8d411b96396c017848f263e4b4c73387c30ce6195435f927f1cde1aec3c28e7284cf00340338bf70f8e397c3e681070e6e099a3e6cd41001a019c6b7806d1c46014400287cd263a1cdc73347cd891a1d2472947c7801a0f2403383d300da0b045fb873727a2048a3a4c4c511891cde1e4800d00ce0f4c03682c118da0012063c04d018d041606c81048bcf012c16e42038e8a080a15dc2bb1d15129e0be8d368773195c9594319943e471215dc4eb1ae50a8e15182b1835206dc4c042a38bce25a214bc1a7036625a212cc4c9246108ee488822f834e25f2110d23514be294a101c74b0ee906860ca81971539049e0ca81970c02180c015411389062982088c6530d79031e1408c6e812b0a64089408380b200d403b87c50f86139c8c091fd267a12aa002c0831db6001400780951d4e29840638d8500ce018c7618d1b1bc6121c77593410c4a4b8c9488d5325a236cc78081a1005e14bc08881791c2a18741928258818f049c71c8a61012a3a9c0028051001e020c76d819f1bc601ac68d8ec3090e3bac9a092e32522354c01780dd03421d3406341a1a5c618949a083c1079e068415842018e9a0cf20d0c3d307820f3c11b823905260cf42b0412794c20254753800500a2020c76d806500da01a46c28ec31a36378c2438eeb2682189432892e32522354c6d98f01005e03740bc866d045a4a6c70a41138d7e081a076c02f25a60204050c1590f8502565308005001e007c68d848d090200d47758ec301f601ac71c8de3012a38543a687411d0e3c040c08349057d0256002806b1bc6007c00780fb1c72019c6c2864f00a202547318749053606041a482972426080a04ac627022500160028ea7012a068477540059a36001405091731b0902860cb81950886028401581d51c7200140768d53012a3bac1e983c9017e03748a584871d86214477e82cb054a23ea050c0ed1aa6065c0ca91b51c2a00e4002804b1a3636cc09384a322e6361404080dd00a6060c0cc807301421f443e34127809636cc68d83d301da0f040cb8195236a0a5470a80051aa60f3c8b98d8501ba049c3178f0106820c9453a8a97013a2ada093c197032a46d470a8d1b009636cc0768d53000a0f041e793c91e020d0419280e9033229d2002c0ed000a354c04a8eeb01063b6c0ca819701b603fc68d8d85024e29840408053090e12347618ea7236a38543098221009636cc0c1819900e61f143e791af0142078c25183251e02040631793c881db025477580831db60f4c0ca83c1032e03b40808d1b14c2123475391b5008e131c15d40ed812a3bac0418edb01da3a9c0d0cd1b0253123453040ed808e))) (q (q (ReplayFast.packedGroup 6 0x18842458e5b09920d7c34c40b180de185c007800d008a010c023802d00de00141e983c902b6099c32880b102ba0b741638223046609e402c82bb05e60c640ac8a1e86334f6c75542f3801e00340218db709d6358a0acc159030e49dc40142799d32369c7048d7b1cf6187c072827885bb01bc007800d22e602ac056864100090a7e5968b3f18662ce214dc1ab15b50576007800d008e0644264835f02ba1a7a058c06f04ce1944007800d002e0014310867301624862133c26702b6003c0068015002e001403786210536003c7168e3d0126300a133c1ff02b6003c0068015002e00140378621053e099c16e829b8ce6192c30480b1816219cc00a80170782165c35c880b05350b760ff802d001e024c1c0805703fe039403b87c30d7e466c3a18c5084cf003c006804504cd0a7e007800d008a011c0c882678992024454d415d815605720c8c1910902122c75d41919d32121474f415d89921462058c69901621a6a0adc12300dd056630f9306824b049452d812d14e90496098812f14a5048e007880481231d3411e406f800a0f4c1e4806f14c2132c1338123090e123c2468d5901223a640ac800f005a010c02286fb1b46381475591a5058e184c6bb805301ca0a7c9e6815b00e630243e287c31c5246bc3ee865d232230d40f190170aa60d1409281611ba5056e0ba8179277d05662228005032e03ec12c80bb1c5203f412d828b0c7a35dc702889f00661b04447412394c201bc00284cb04ce0f4c1e481971d4600d4240848b1d7e3b5c22284c902b203ec0918259017638d407e828b0582113c1208c6d16ba3bbc0d28c0882b3120475f803507a60f24007804302b231d46d78eef234a3604163805302b601cc60487c31c6a1f7432e9191186a405c2a983452596377a0adc17502f21ed46ef415981b603948b98d808247036c07c82591dad02560c18000810f065c04340918992133474f4087805a00d40198e531bfa1334041c28b017501be006806f00ca020c04381911c45021e006806f00ca020c0028091010e0254091802f13263502091c00d00a22fdc03b87c30d7e46b4356800d00a218f45fb80770f861afc38991fd0f8a0f4c1e480650586018c05f800f000a3b1c6f38ce7087a11c42aa815d01aa043427a8f170f0e3aaa04ac00d00a22fdc72f8d4f1c6a3bbc0179136810f00340078123010e056475f4087890e021a041c091001a003c002815b0106048c18c80871d7d020e03780050ce600340318065012201445fb80950106352c7168dd7005e01dc3e186bf235a49fc14c81111d9d020e5fb800d00a20244037806500c60014339815b012a003c16e80830ca648b46b042dd800a19cc05f802f00ee1f143e1836f0d7e47f445382dd1b8e46b414c81111bde4c0c03e8deb0e8a373a16ec63b08e210f427a80050ce61a9444b855505ba46b4831829902ba044467487871e2e3aca16ec6a5000a387c722922d1c91025675f8d4f1c6a377c0178649113201dc77b87c3012a04420adc0050ce60034037806300ca02440ad82f305ba3afc71a8ddf1132044477b42dd812201bc0ad800d00a2003c5fb8455101e0dbc03b8001108e00bc018817505ba34ca22ac09100de056c17980050ce600340318065022211547168dd724fe3b3a22ac00d00de018c032805117ee020c01780770f8647f422a86d51c62376c44c8ee488ab372c44b8e6e85e70034031806500a20a641798ebf1c5a11548d642f3801a01445fb82f31a9e38d4017864926350bce006805117ee0bcc22a91ad0daa388a22ac00d00a22fdc407836f00ee000401784a685e73534718802f278246b20adcd071dae121c75d40839a9e34dc69e8d5d090e2262037c091010601bc0ad8ebe8537167c1e483cf0b4a1ba43b6878c82b735ec72b8d4b000a021c96987c30d7e2a3c71687c50f9e00bc040862d001a0074007801f17ee0f3c2d293d90ce6195c90c86bd0d72083c0fd81f904b6028c251869905e63b4a043c48f1d7612343a48e9880df0014041862d01220034028800f17ee021c243806f00d2056c01780770f8a1f0c1b787cf23fa229c22a8d6f05361b346c3429b80d2359c6b786a50daa0a6a22ac00d00d20014316801d001e007c5fb83cf0b4a020427084eb0536379c339865724321af435c820f03f607e412d80a309461a646f982f38dfa1e14374429b80a20014316801d112e44ec14d81ff1c3e001474f8edd1dca19cc37193031dc10a6e0ff8e1f001e007c0028f171d563acc33986b90e2e48620adc63b090e00146718d2f0f8e1f143e1918123fa11c427384e11a9a3c5c423934d1a8d01be006800f000a01bc423802f1a5e138478b8d4c80df0f241e982c1001a01bc31d848700a22fdc00285a90b3e165c2d280770f861afc8fe84710aa6056c6b78d6b2336418c8d983450ce605b414d81111b150a6e03b87c30d7e01f40c78d7282b7121c31d800d00a22fdc03b87c323fa11c42a9836f114e1afc3e2918107920f4c160806f001e0014275815b1cce388c3399063068a04440b68e6f00fa063c726415b890e1384002859f07922a3c6038e310ce6035c088878d260639043b68f170d3238a425180a18c2247fa043c00d00a2003c5fb80051cbe353c6c0802f02b201dc3e186bf010e377c0348e350c92227a043cd811a9e00345fb80830122053c0378005001e) (ReplayFast.packedGroup 6 0x1cde35a873698df184c0f14c5f87be09ca62cc88304e53146007814498670fdc544877898472a243b94c07804a005c05945c78b8e135c2d085509807075c0ea82c2952f496c3b241f986722a5c0fc4bf7a4b609d25f8c62d0d352d96388878291b71aa428388da956f17dc34d4aa7a25a30da54fc5cb06c30fdc3818360953b2a745c1809918e52a7604b924695371aac77f455d8e2216a429181570ab912ce37584b29533105c9134a97867218c419e4a8d80d605ba545c3eb04e6496c3b54a89867618b43e64a7b83fe0da252fc62d22dd22d62058cd08fcb1f9440b88b4943f064c2bd817293ef0b5c20592989377015c389499d8af6331a4cbc167269d264e8f28cc491fb17ec30086b88f9f1be43e748c188fe3e02459c30506cd227e4668897a25a16a242bc34710ad223e1e6828c90ff14b42d5485788060d2c15092ac909f07cc12c484d85d6448a3d4c2eb086d1c1620c87a884370c14382883b0eba086a425c307022e0ce2423c3070675086e182883b082a1d7c10d41418e0e050419f47a98d6e1ad43d448278f261c7c0b887748967076c19d4137829e064a099c44d0965000e09b8003026520460ec87ac9017163c988470587ea07cc382833a869f0d3c15347ff8d0a092c13747fd81822e5a3f7c195060e449a390d3591e1216ec34487208fc317b49674787879a0efc1e987868fbb0f341df833a8f9f0c2437447cd86760cf402481f88f8f1a1463947c386121be48ed47b58b7616fc5ec454d8e3a15323d6c30700551ea61fa912722aa0c24304479185861e141634787a2aa49741ec478580ca4aea09ac09f0c120094069400b801604d23b6c02102dd1d5e12783f500de4514146432b86560f623a1c3e10dd91cde35b86088e43026c27ec4fd26a51c5e129867c8df71ad433e46ed8d064dfa371c1ed048d086e30486e104360da2370c7190e421822360c1e5048d19be202916c8c87102c9bd464187da47ca01bc0df006d041e0d6810685f3183c17c445787ce115a30ec3f3273511a6018846885ef0fd496c403d807a0bda30bc7570dc117860bd9292889f0b7c22745a9880e41f214fc3f7053d167e11887fc8233018408c456180d61ed22aac5b710fd14d61f98b64807f00fc29a454f888a1f8202fc05f112d0576316815c89c7013495444a787e629ea23cc04d0ac1115620987ef08f21e32227c4190d6e08448b44381841a493a1afc5cf082e1e3218cc71f06d50bce1e383bb05da0a3a16ec4150a9d0aee24a85b50b190a7e381877284f30f341de81e5051d099e16182c7010a4a7212cc3f522420cea104c3f5073e079489092d883c31a5c21c41918e364afa0aec045051607f20adc06d0aca46420acc62908a10546019861311a1049e02b91ac8247195435c4107834a06c454140fb846a0cf2076c3490411038626286988163018c06c40938352330a048c3a30479021e057869881070dac61a406f80de020c0438d17259233dc994819f19dd021e0438a6100de078400284cb1a16340c0418445032e356426480fd19de024407d80bb19fe096c1458a8f19f6202402091af111d02460378d030122020a043ca6100de078400284cb1a06020c0438d171ab20964048c00f10a23c4a043c1e1088a1884327812301f6021c048866c810701bc002808303c2132c0a88a608107020c0378d16810f065c14580b28107215c037c00501622984076806f0106194407080870c420f042cf83c91fca19b41af82330e6a1d1c3c884310126084c0328069041e041c5fb921d1099041e2cf87350b4a15bc1e083c90e8e10c426581911a46132428b858318be062414f4093801a049c04940e18c4219cc425835f001a024e34c84cb09920642041c00500de1884041864b10960384336815b0019020e00280b114c203b40ae83d307920b0c043806f0106064426592e3001a2fdc0288093020e018c133880f06de056401780311a65099e8cd8c51090a38b20acc159090a369c2348dd682b326ec6ed409381aa209c1c084eb1d75020e00280b114c203b40ae808700de3c5c0418159012612047168c09031219ba0acc0db04b22fda049c6ed0126018c0ac415d9d8e12042428eab1e2e3b72076c06f010e111405880fb02ba0034033800507920f4c16080ed27a22fdc1e083c90e8e1d34218810318be2a9a0aec0b1010e00140ae80db01f2039412c8d7d00ce45ca0aec06f2652001422280b101f601bc1e983c9058203b40588005099601bc13392c902b9099e002803501063a7c6bb84e31d55057622280b101f6021c53080050996057462c88fd1812099c24584e31aed099e0be8dda82bb001422280b101f601bc3278621032e13240ae866c82b338a47558a991ba503b632792b2810700cc01a81971e2e211c70284c90105027e00f9224810f001405880871cae29842408485013d021e043815900ce01ac6e58445016203ec711805700de193c00281951096399c076880f06de099c5fb8d41005e01cc23481751b3a05142b9926a84cf111407d81972586394c2458e5b09922a6c0aec0bb02b71d34145823c810f05640338d6f088a02c407d8e2300ae01bc002884b1cce4c740768d41101e021c1b7931f00ee396c06d825882b3111405880fb00de00140ca8197001a00ac09392c31ca6056471183c9079e47249648e6f06e2372c1a889f682b3)) (q (ReplayFast.packedGroup 6 0x3c163648eec8ec71bac33f87629e0319543614efd8d96397277bc6cb1cb219547344ef38e663bea777c6530d853bae3af875d03a6110c31986089dcb0a643614ee18d9a3ab276ec6d31c753b6e39e8eb89daf18ec31e8e2e9d9f1b5476f4ecb9d823a942408d189d8f18443078eb09d330fcc74c4ec384ca47da75fc145271a052a75dc61108fe4962382c75b0e09327e1fb85c526a114de29b8c9e9d6700bc97a4eab84fe138a03ac02f01d201d2753c64924413a8e27a9162958310cc8e384130e4d144e287851315813a7e05b910b064242d2628c01b18a130063438c008ee70fcc3b94e998f461dd274ac3f30f4610d2747c2eb07e249ba745c7a1272139163818e449d0f0b642104e319be616cc2d68a7f1c6235ee3d08d7a9d0710643c54e7f8c9e49aa33ec68b0cf9239e3aa824b11ce4b3229ec5550de214f24dac0651369394e20681a29bcf394c24684872111342e1fc8d0a99ef10146f347b5872233da37dc2570df514ae2d887b4861f0c3c2954e7b87a601bc33f83c1052539de01980b69807018c8ee42679806099a562c3e1158939ce20391d49cdf19a48a84d57832a355a735c1ab03622482427c623109d399e0d581b115a138560db8e149cc715ec8ca41418742050200cc019001e02ea22fc1d508bd047e09c811e9cbf152419e4e5b8032003c0594e578cba1822729d08b09024242726c843084139267ae8f5908fe3d6a722c3f70ef139063448fb09c7b0f141dd833a9c73046c0a2452983a614a271ac3ef245138c62d885b3150921fe2ea887e8a53075c147411f8a52047a716c6230c4e0cea714c62525a11dfe203877f06ad388e20784111869387e2d985af0b5a2f5243fd23f020e06ac52946fd87ee1bf43bc4307860e0f44184887e9c33074c0ea82429c13074c7044e17815a00aa08fc307023d151e2a3909e9c0306dc7004e1583562592708c5b10b6616b45f04e0983aa08f2702c1b703562efa700c1ab16c50a6e0db81b105351c963158458865f105c3928d5c86570cbc195427984f20e7417b4df98bf214b2459c06300ca22ca6f9c1b5036e43123d6d1550f5a0f62126c1e504991db600c876c9bdf1a241f5935a9b570e543348daa9bd7006c007814a9bcf057c0d14de3a6ba205640a92cc9bbf06945844ddba59a375e8af86ec9ba72d5c0d28bec9b9f457c3b44dc585fe35a26dbc16704320db222bc68508ad36be31086290e9d36ae10a8244862318848b7413587160e5c18840cf819e04d242ac393041a215416e4da380c605aa6cec62d03f936662328fc28fe330a460f8375186103c66e387f101e2104c1f88dc50865342e34986ff0ee51fc66e387f101e2104c30e923e8fe31fc46e347fd873a07ac11e47f1a47e03c4209938d1b3a36bc6cc8dab247e0e8c21b82e51b16092c078841308660ef416683e70ea622340d387fd17ca10243f88da305fe057c6b487ed03451fc6204871f0fe20dac0a781a281e303c4638c1a717d92a760b3839511ee1b84304821d06d907b61f281ec81e303c46e341ed8b724072078d23f03da03c23d4c3a30f5107b61d38db681e303c491f8c7107e636ac685837b1b46101c3aa80db1b161aac16b824b1ba636741cc938d086e0f1417a8dab1a16036c6e787030eea0cec2e581ed14c2147c54e80b90d3a14443398fb29ba7092c17f83e3017a037c20e4dcf9b5610e414f8a9d1b9e3672685c1a71a15373e1f182ff0839372e46f85230fa903c60788dc699ef058c67b4dc78366069c5e240f181e237161d3923e81e303c46dbc43705d636626d9c707255d03c691f83a701e236be0d38bea81e303c46d5c1a71705368e0d38bb681e3366421b82cd05ca0fac0788d8a9b3b069c5d44ce799ce237a6ccc1a716d9365646f92cc9b17069c5cb4d85849633ba62cc89f108922d60af8354915f316445740f18d561a1445a8813115a4d7407886d896cb101c5b24d81a73a10ca675c3e304c20c8418a8cea9afb3c1c9ba87729a830fcc2078d409af70fcc2e44205839a4bb41024d77908235ce89683409adf0f843b44d6b8cb2481a6b4c24b07c61ec23b5c3e70ed5359e06b865e9ac7103c1c5843299a744c43b2831b91061ec418d826e94f7092c1f5875311061ec418a87fe8fe31fb43f887b110420bf453d82a68f8f1f1c669868718fd1f1e34187c683c30fe40f048f787f223da6b0c28d0ce618b434c40cf804600740674d5d861a0da2295c52b0dd13566203924106ad355e3ae830f07b1354e2fe86030d711df6352877c9a9f103c9a14d4d874a4cda6a5c3e70dd9351e0e981d5047d35063d0838f086117262e490f09a7b1aa43568c9a9a770c2c1b54d378a0e13b2699c39306d1348e2e58d229a5f07fc1604d2788224d8a691c6911a3f1bfc3b84d1b8b9610e43ba868b0d2249e268bc64f0c11344e35684f09a1f0ef41b54d0b8cfe1a1c21c8bd899ff33fc16e4d07882e1c7c3cd878c9a0707fc05f82c099ff0f341c04cfb8b02331267bc30b070133be20186ab23a90d56203835499d720f446c876499d3086416046f786160f62293c6f70a4d339e8988ce58aaa0abe2c08bde85570abc1d982aa99c7189c14847858ca21e12194c5bf02620ca2668c04d258131d60118015016901161fb910c80870114021833898e70fdc1cd939898e3104430e434188022b7207dc0fb0681) (q (ReplayFast.packedGroup 6 0x1b1476486531da245dc2a585491b52228476642fb9dd618cc221875f0b4e0f5c2ce859503a635ac32a82fb1e2a1b1400342fb9dd6195417d8e3f22ee0cb42a48db911423c4217dc44b0d8a1b2c3779177065a15246da88a11e0503b60768e791dd6196473e864f0caa091417d8e848cb303b473c8eeb0cb219a4742465981da39e47758d091c4e015c3308487048a18d43ad85e11d121b14746909908c3228c35f846081db03b41228e8505f61d643ad85e11d121b4474b8e810bba1e9c17280d681db34240768e7d0902389c1ea83cb0eb6074c11b86271ca2196432582c31d1a0a743548c948cb33944713875f07aa1d741e5875b0c1212a41618e8d053a1aa44f144a98eb623f2076c75f0eba074c22280ed1d0a189c68b40ed9c4e00b423d8e93088a198412280ed0caa0bee74686c50bc23a22076c6110c8e342421d8057039a1d7c3ae875b03a6182431686311d123a448dc86df114a228c44e86bf0ce2081c7728e8c805b1d741e5875b07a20d9c5138237005a34247138e851ba218f40768e9305f612a473c91e90cb20dfc73e46598c7a015c45188a70d7e47f41b7906308e2055c44844a99dd6194c746859d03a6110c2ca875f0b4e0f5c3198d6b1cfa013411b8e8509be3a043628f171d110bee24684871cf239f432c8eea81db00b46848e2700ae374451382371d0a0f0c1e8927f101e1afc1b788a301da0bec2468e79065a11e472f917685f70be474886451b4200c417d4335891a199a076ca27046e00b47428d0905023a2419a848701da39f219ac70d145a03b609186c51d190376017860d1b8100b6513823701da0cd40168e371bc2015c323922b0302203c1b787151d4a00d403c8ecb118e0c4c23a80dd277207f477a85ed095222aa23ac00f009236c423a92688e2b08dc71b922b101e0dbc0c080dd08f20c4c46340dd846e38dc02b827f05be0bb46a8802f00e6037406a8d82805b289c076802d0bc21c543628e3a8e2b178419a80572456203c1b786c51bca060446383130e2a224475447158bc211e413f8d55005e03a403946ef9c6638ac3a48e3a805b03b4513833507a20f2c1b386390bc200b471d8dc91c7e183438a8667114647f402f86ee8e2b121c377c1231c5d00b62f0863900ae01f435f88a3005a37a46f29099090e048c6ec45e18ebe1d6438a402d80ae01f435f88a3101e0dbc31c8181118e0c4c2f0847300f2200484c860b005a07f4140827f1aa917860c088c70626015c03e880f06de224424386ef02463ab48bb832d0a9236e42f08f1082471d7c3ad81228ddf1c342ce85a30ade3a748bb852f0a9615243774335846e34646808cf90c7a0cd465d8d210caa344444c8557190d32ee3af87590d8a347438ac28117e10cd693f86bf11461d7c3ae875b03a63bac6868ebb1a221114304862d1a3a1b1435c8d2081db289c11b83d107960d9c3ae875b066a03b41bf8d2881db1d743ad80ed1c8e0dfe32c837e81db015c07686591df237c490b8181101e0dbc4488eb522ee152c2a487149123123494f40ed80ae11143af875d0eb6074c77586090c16224465d837f01da37c265dc75d0eb632ea448c75d0eb6224465dc37f1df122463ae875b091a3ad41bfc5650e4d0cd6513823707a20f2c1b3875d0eb60dfc77583351e2632ec76587271dae154c4488cb7890e123474e4891990e344219ac3351bda224468c8d0123be3432448cded112232da6f6c75d0eb637846f88dd91baa3b5c393855308e2383475d4891869206046f68891242e3b026f6c75d0eb62034407926506de4a0403c8553006a1c9c75a4cb79c6e37247178e2b0302136e30884da86ff0cd451382370c6a0dfc71b8d011b9238bc72384870ca638fc65b836f114e475c3968e42996f0604243880100f234fc01a8e2b09be4d14719437f8c6a0cd4513823706fe194c77c8d291be23b4424392170302203c35f836f1146200403c91d71abe00c478d827f0c8a36fa1bfc635066a289c11b83d107960d9c32f837f069237646f48cb711461afc3568118990f346467c847f24d234341968cf486ff18d438986bf1146203441985ed046e1d7c3ac8fb3196e321c14c82df0d360dfc7d48d191a421b1468e437f8c6a0dfc68c90991a390dfe2f68635030223746f6837e9f6718d47608ec91f66475c76a87291d993ece688920d091a3af474e804d1e2e1b147624c87846e321a7d4c181090e0dfc765831308f137b6189802d03f932de67c8de1090e475c6fb87291bd9321e6438cb71a423bc47c0c48714c132de3ad86ab1f0232da643cc871f031ccc77d84871a59289e1228669144d3d4675c84811a59289e0e983d107960d9c12286270e6a1d7c3ae859d0b463bac30484450ade1d043a38a2719763c4c76a8f510902375473c8eb10aae22aa7a8cd0919f20d2c2ab89fa9e2734a476884811d69364e1a583511ba132ee6808e2f090238aa516ce271ba239f444c8e92944f16742d184450ade0f441e583670eb627e45138a2d0e223a4c723888b869237c238acdbf0bc23c6a377ced70dde37247178d9b1c860d342ab832319411bbe1a586ef1bda364c6ec860f06461b7c97090628ddf485c406888b0dde155c76685e11b511bbe1a5875924d232ec65087150dde36f255fcdf31b8e2afc0d48a829e1f1e9c3a74f0b853644a4784c1af034a2f12783c6cd1dbd) (ReplayFast.packedGroup 6 0x71404a418b80fe0254243803f0d7e228c01682350e8a062c9818e6c831700b403f803f101e0dbc35f88a3012a121c3a280571d661b4c03f802d046a496430786d5068e037477141278eba1d6419986310e1614bc39f8eb9022b184424692b4812b01fc0168235012a3bac08a839f01b9045608a86d51ded045672e8ebd0caa3c1a076c48d1d4102560168745007e1afc451807f0c7a08d476383351caa3a740768ee0807f015c03f802d046a00fc247848d090e0e7c04a8e5501ba397204aca8f2336025406e8e9d01da3ab206ec04d08f1025676f8ebd050635fa026c04d07aa0f0c06e40858c1a183c78187491dc500fe03f802d012a00fc39f8eb9006a045201fc07f012a066c0e18057005a08d403f8095007e229c1b78eb3114647f48cd8a8f0c7a1c4c1a2812705323ab46bc8d49010a08e493f8dd500c609fc74e8ea7250a154c06d818b00ee00c46d2427f8ebe1d6c78042399d5a1d7c3ad8eef1d69070e016823500fe025401f819b114e0dbc093803505ae0ada0cdcec7033500fe31e80571caa00d430881151cda199c30888a5114e46041b792b5007e22442978d9f02ea01241988149022e05f46e641158c221d743ac83330c621c2c297845322ea066a04ac07f005a08e411a875f0b4e0f5c2ce859503a6110c31981c3012a04546b58e7105f239b439f8e74822b02547758127053239649818e6d0e5e045204aceeb0c7a015c38983451146229c1b784611cd219543298e591ce249fc6e6818f012a35c427092d304fe397204ad1fd1d4e154c0318c030316036c04a8d9e88c33bf4453836f00ae11849a280e91a85118603b802f04ff4d146a141c380ae01fc8cd81c304fe3b3a1a3c6330ebe1d6419981e51e06356c26686a084ff01fc09382992491070e02b919b1dd6013403f802d04721b4c0e186531e2e3bfa0e1c6d300ae466c775827f0caa070a13fc7491dfd070e7758127053204563ad8d6681db1d7c1ea83cb0eb6195414182c10d8503769a28f17052501fe01682390e963bea01dceeb1cc21954778803b1aa20a2c782403b9dd619547788e6107aa0f0c04782930e921b3c76c402d87960f4401680ed007601fc06e82451c6e3bcc1b48ef9022a3b0413f804d068e081c0e18db0868f1d643ad82eb22ee15242be8f0e84ff11147798ef906961d7c2d3875d0b2a1d6c0e98ea5068e07a4140827f05be182477684d71aa219542568c891de21aac65c434780d63be43ae8759040e36c445081c31dea004c0f581ef0e1616042b9816e840f045c2b3818d1519070e0c388a1118e3bd418993b8822b03b401d80dd1c6e01fc7798ef92456203c1b7805708c6070c7528ecb006a04520e1c0dd007601fc07682451c6e3bcc231875b1dd6197c0e182df01ad070e77c8479062606244634115831201e206ec66903a6189c030823700fe03b43af875d1dd6182406e80fb8e8e3b5206ec3cb07a20374240873506d203ec4fc834b0e8e392a07dce471ce20f541e584a905863c5414e89d481bb1d1c75c407f807634643a38d2c80c31d7c3ae84451a2d00ee076802d0cc2091407d80dd1a02343401d8d110ace01ac44c919480773aec308847f00c211cc694843b0c7a07340a787510eb6229445188a723021afc8fe82070e2611c414c8345068e154c7078d2109d6139426f86b119e2345444e8063256e03fc942852519da01fc01d87b308a647fc2da82bb110e045401f861681bb03ec330824501da00b406e81c3066f00d4308818911a1070e243863b1c560cdc75a81c3090e016431d875b1146229c35f91fd06de081c389847105320d142a98e0f1d5a13ac6bc8063256e44646a44337a456483c19b40dd81f600b406e904f1d390cde31e81c3a132178475440dd805a03b406e81c3091a1844230836f114e066c19b4461805a03b406e81c3066e015c0c48890866f38bc23d8e468387123430883cb07a21c3431c83690cce229445191810d7e48ac7178e4300d600fc6cd8567038503762468611006a1d7c3ae87590c62118431c8667114a228c45391810d7e0dbc95a91ff245614bc251870b03d6079419b86a11b3638ec0c380dd00f2000469f805301b6425c6b644618c621234308875f0b4e1d741eb859d0b2a1d640e98659088a18246b586350cce2294453918106de4ad4230852f066e1c2a32cc72d1da111867238dbf00ae061c44840fb8cb21c5424380ed01f6118433d8e430e7a392a33dceeb0ca6391c31a860f23ae1b7c45288b922ee14bc2a586f30646366a230c4631dd6198432f8e3f0e5a390c30784df1c664d148bb8d3f0a9600bc33d8d9a81f71c5432c8eeb0cc20914076802d08c2194c2b4872d1dd618d41e183d1065a03ec23c828104fe0bb445589e311ba05d440048dd890e1ab446e49e3805e00c469a48ab9e224a3c6dc4801890e13ac45591d71146229c601836f1aca34c40c3880091571b1478144618cb21c54243805908c63bac31a8661048a03b43ad865f1156278c78d846123ad278e39e8f1e9157121c02c875b08e6183430785e101ae3c0c16f84790c8a0c4c6da8187118d1c5632c8661048a03b468087150e7a34b238ac0611dd6349430791770a5e152c67a83230e2a34a403e86df25c11c5632987148cb33bac33082450cb2344444cc6550e2b32ec690465981da198412282fb9dd6178417d8e2f1d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c4141427f802e1e8413f42b3888e110c34b80af22f50a764c08121002e0fb42c08a3d026227b41cc83ef26be09fc4ee879b0e7a293419e840b05fa0f14473842f05de2712141c581147909fe1f78399201a4e3421b83c505de07e211cc39f03ca0cfa11ac235229a110c75b84451da619346954235888a110c76a8f5114c108ae30085f3088e110c26784d1050a1a6a114d1310aa908568ec85d6842303247ea420b841624dc0d28968841706bc0d4892084131aec54d4201803e005c918800c83d7141c27d890c83a30b848bc41cf81b6007c01280d1039e069c4c341cf802e009406d80b5039a1a0c0d38970839b3eec06f8fd2838b1a0c34289bc83871864761404f9cd6013a0cdd32f10620df20c5c72b0f15049e1768208822b172c3ba40fb8b861c2207cc48d118103d60e781d10f6103ae3f482ba81cb1d6c2e7914c81c319cc33b82c681bb17b44ab40d3825e04ac5b440c798362d7c0968aee814b0154019818100f1028e6f38e4881430fac34285b10ed102567008c8a810b171474c407f8d8a3c3203bcec109be3bc201fc75f0c9600fa005c36923f100263a2843280071b6c55388ac800329840018009000233448bb92e300150026001800901f6000c3a38f5080170f0c1e887070401000e005800900023b2c68c8ec109c633444629177090a096c18984a30a5e3b649a2854b1aa236c44f180e90332060c05280030fb21f4a005c00900be45dc2c0800900be45dc2be800a80bf32dc688847f1a19002e00580090a3a00ea026d23f10fe318c534403ba41a34542438ebc8017002490680010076121c23f8d0d0016345201dc009241a00046888ebd091a3a74005c4e3118a002c28a82ef1e15002e000804d09c5002604a807700fe000402f8ea5118a45dc01d80c700163bb400486150a923bd201dc07f000200ec271400b8002169c2ca80c71d561352004c05f00fe01dc752863310ea35440178eeb0caa3bc43a48eed0ce2000427181d300ea38dc0e6859d088a16543af85a707ae35ac77c91770a5e2314251863519a20c4c12d832d0a9236c477a86df0de622dc45e80090f560acc038800a801322dc45d87ab0fa20024051405f80ee123c042844500021d7c2d383d70b3a16540e980a10c663344775917700ea35ac18986550a5e034c02f8f150a923c4436f86f3116e1afc93f904f1bd1017e0e9863300ea118c00086c50d9a017c06382fb1e1a1d2c74440d38dde1b1471f40a182463ab436286cd1d52178472a408580ee021476d8ec6810b000466891770e0e021204ac0771a1a3bac32a8d2100fe34643658d151dd61954690800109c618cc03f8d1907aa0f0c3a4887519760a4a03bc077091a074c04a80751a021d743af84450c121954690859d0b2a169c1eb8d6b1a5200041e583d1209e33e41b883511976348468083d507960b0c0698d04812b01dc24686310c5a17b4308843b07960f4483092fb00a201ac0368cf91a0234746928cf10c7a048c6908671054a0254694873906ce00c204ac1cd0dbe0d442f587db041501de03f80771a3101fe0e9862700c101de245843b00020f541e58ed900ee1d1439c8ef51df2186c36f904f1bc2015403f92d51c6e0d4432381231de2025403391a90142398416180d3853a3012050c0ff0aee147204acd831c6e07341ea83cb0eb63bc416582a50416323c40486af113901fe39c83cb07a24a0c1b84077a09e3a1400083cb07a237840c0802d1c6e0d9c1a480311df2191c23a8759000230ac57888c70b020c4c61292fd0de23bd2018c75d0eb60dfa016d2d5135a0ae2000c02d25062984000802d045a3444760848f091a3af40188e9c80eb1d7c3ae84451cad00fe3ad86b880030004016822d1a3208a4682875f0eb61b343ef8d20806300b4115822907860f4401891768003118c016822b045208b41e183d1000229842428ecb22ee3b64018c5490a960cf406e4001805a08a43af875d0c76121c01f84430c664864000875f0eb24264018805f0d9a3b7c0708efe80bf1d7c3ac8e6501c23972018c6d50d9639a2000c07f005a00fc775865b042e0854108875f0eba18cc2219219090e016411488a706de000473484df1cba4d146a1818900e90006243863b114647f42558553114e0dbc0188487114e0dbc07c8189000100c602c8077005e00c402f814f01ea00040ba816f012a045c9a28dac80bf02846af805f1a710286069805f268a3b9a03bc07900ee05d40c3818101b603ac07280950142034e9a28ddc81431db40b780d3022e359204acd35236e34e203fc02d007e1d7c3ae86330886486411582291ca21b34746403f890e0164016822b045200fc03f8e511cf23a4404a81eb03ca3aec01a88a5114e46041b780a100ee128c06d80eb01ca351484b8d7480ff00fc243863b0ea201fc01a84db030e3aec45288a3230247f408a80a1095616d499240958c621d743ac870b0a5e3aec8ba811480ff00fc7588631005a08a472a875d0eb61b4c75486cd1d5a23f4228403f890e18ec016822b045200fc72a91d7114e0dbc96f81891cf100fe016822b090e016411480352606229c1b7889100ee062407a8e50805b01fc01f8d01005a04a4715402d807e00b403f82351c4a1b5471987491db900fe01f802d0e9634b201fc07f005a00fc40491810316049c03f818b1d8e01fc01f86bf1146) (ReplayFast.packedGroup 6 0x942eb433d87da0672159c00912b508ae3d0925e804b00940e28009029616c42d985af12e20acc4c340298f420782012c00906fa052a00fc40f0455005e0e283f101be17ec00b841105c2093c8ac84310f21005e0e285fb0052007c00b802523323a3c22f42b188220b848b441eb87e245620e2c1c503d50a5e80881831f3d08d63d0829e84570e1499642019b0210da0fcc40b11cd07160fc81c5001214720fcc1f9201a0e8c17885f3002e08049af81fd04471d1c123420183f240343a381f907460bc42fd85f3003e005c123824503fa09f48cc41eb8012013a0e2ca610bf617cc0e281eb040219b20f5c1eb056107161bf81c484031d1c57a41f980120a5c0a541eb801213fc0a541c58012052c1008443038a22fc8638445039f438c3268f8a838b07ac33f81c50f42073a0f5c2b113721a1c51041cf8e821dca004c7a5001102d61ea84a8801300242c181f9016a2bd40f540b58012176c05a874d039d02d62fd85f30cda02d20fcc5db0b86111c4b840b58b0615dc014801f02d602d400484370bb6170c06f84b70bf618143a787271582103c1de836704460ba425640b5801210dc26f85db0b8617142e085f3002e1814385874107de10cc1e281f905de12b2004c4450052007c05a83f3010a002411585cd0b06471c3a0874502d62984158823509c611cc19e8924846b002405a84a7046a10da271c44508861224241848f1ee911ce7a38485207108d630085f305d60bc41bf869c8457177c004c0b5010a0fcc3ac85d9229a0f2400441eb834a069c47540b5846a02d40e7c47314c102d611a86010bf617cc336874d15ea10dc175822b0d36073c0f580b4846b176411a44df8052005c2c1857d028913463a2808488e7110c23944cf8b6e148c097853c888f111422185770afa25bc4bd8977089a119427b90bc816b23c40128017016a246448686010be623e4350809d1c8110c61c6856c840313e427f8a20826b3dfc09a8f8681f7373c61b40e58f2e462206fc0df11fa080427a938101ca03ec2c1843106e225c2218c4f501f6069449d83718a1229820dfc7990bbd039630085f30cfe1a642e1822b00de039206fc8fd01be06fc1b8413588fe3e6206fc8fd06e2037c26884cf11fa104c09a86010be600a400b8443004a3afc223869b0862170c2ed80bb038a3ec480390c7033225c44bb84db889a2982218c60111fa173c3ad8430888f18042fd91a10d79037e26884cf026a23f406f8ccf0401037e30085f30d36301c209875b0052005c22384431d7e0c640a585cf01be453426b81c50009037e30085f30d36301c00f80250b86176c0e28fb1200e03440cc8fc701be23c2268c79b11f907160e289c90d0e28d2267c8fd063215f40a544318bf6453435e83c121b104d647e813506e10a5e0d58950826b04d447e8157037f160c105415785de06fa09ac13511e223f430085fb0d7a10642228029003e0a5c0a585cf0f322a64446858312c625ec490816f12de01c40ab84651e8506fe1f89116826b06fc30088fd0bf61af40128017016a04d40d38aa084030dc447e4135849e10643ad86010be600a400b860507e20b841008293051a0f6433f8699086204d43ab81fa852f0c6447e41bf8c0217ec35e88fd037e133c5e541bf8c0217ec35e88fd037e052c2e180e507820a5c1709116899f0fc4170911706e112b62568a610a220ac2256c90b121a142415844a980020a3a23ad0cd21d211fc87f4473856211c6986920888c70eb4376446180be3b2a229d0d90e964e2a218c3f30f2e10c2203c7a1238d0dfe30085f3088e110c60384d109a6172c34d437d835606d447843718632052a1a3c39327550cf60a9815513f50c6673583190b0217542fd85f30052007c00b86050546104c3cd900d074e4e3475f861d0cda1c2c3a7871f143d0cd628585128563111422182b11f1211fc198c4871eed0c662bd8319036a243a18cc1b7004a007c06885d50a3a111428283310f36283418c89068667030c7e14331888a3f2c87480c308ca242a18cc0c31b310ac62228443217a03e4870428388ca13b213fc8690bad052e1588a1502962602130c4fb092a21620a1c1430aa1097e047824d89f64d4a0a5c14b074a26920a5c14b148e1e8412680f10631093621b814b0f42291a0a5c25f13ba093413082830be6005c4e2876104fe1804014869b05a61a147f3814b0b02050a141c5bf049a27b41f2827f0506023c0ce87e911b2069c48a80af0dda28ca141c261086e098412f89dd0f36293435592bd0cfe313c8af8c3684c30984177828284c3271413080970633245417889a484c3097c4ee824b059a16fc12689ed07ca09fc3f2819c84bf097c526879b04c1097e12f826184c210dc1d381a51289098617480f11229097e4d28755049a27b41f2827f0c0217cc00b82e50632280417f8407074a1e842b68a470d3627140fe85bf108a1a1446688d7106a1ef40ce826104be414a18cc2e5082217cc00b838b041a10bc2b683bd03fa0da4398823e849b0fbc4d2839705064e2c4d28283063227744d2828305e20e5c2fd801f0fae46643d08a47009e093411e89c503b60cb612582d30c8109fe13f804e86330bc41cb843685f71d043a28f6a84ff09fc15142f98e060ade1fb833c853b0c1420b831884ff260413f8283834e245213fc29d148e2604090827f13da)) (q (ReplayFast.packedGroup 6 0x2962a5818d24c5027e0368079985206ac5b0406d9b2601b4713403b87a20f2c1b486610002090c1e1833b1d26391c03c803b182a413c445403b9a52121c76840318076413c39e80311c66123c68040318076198405a800107a20f0c19d83cb06ce00c404f80a51b2603b4143805681db305458f823f035a06bc55a82f11939029600083d107860cec7498df100f2084a04fc193255617b4041c57b24d501e60008e931c3a0c8478d407594c201e4035807f00164a0c3308001078616741e587590eb60f442d1803b08c21cf42ee833b0f4e1ccc20d807d009601d42a5818d25a20dac2f68deb233101f6000807d090e39f47058da903124bca03ec00119fa342467a818525e501e6035800b25060f0c3ac875b00f200ec53040798bba1e9c229851c80ef148c2db853c80eb152c8df8585022e15ba036c34d1b91002e005874700d5015e00080571c06386c1918d9680af482c19083251b4100b60bd8b1f02be2c9a005c07f00d6002c0008e131d0a39841e183d11a32091c019873d06763bd4190932f18321fec35f802d00ae4a0c23040579cc20004709809f17e609941318150805b3464742875f0eb638dc02b807d23363be4778806d0ca63b047728118801700240008e1300fe3a14035875f0eba0f2c3ad83d11a3200cc01682431c6e015c00580a500da3be41b4834b00fa26646168809235e4cbc77a80750c1219543548ef080eb1d6461580011c2600cc305862923ee1a14776406d9c6e000470980331d0a11ec6f0818106921ca415f8ef4801701ac03f802d1c6e00041218e8507960f440058ef900da11ec6f08367184101b603f8e8500d600b471b80010486002c77c875b18720b34751875f0eb645ac03b402d94c23a1468c80791bc206040008e1307860f2c3ac875b07a20294036865d00ea3a942458ed920c2177439e802d0f4e360c19d8ef51cc60bc4071832114b501d60ea80751d0a37840c080550002384c01983cb07a218bc77a932f10060dbc03980ed1db2039c6c1815b056a020a03cc2270002384c68c80331d0a3b0402c80a5042e05d403c87c5235e4cbc39e8ef4842f3a140528d19043a085a052c0011c26346401987590eb602942ee873d0f4e3bd40c4841b06424ba4997421d80020f0c1e8837f043a4cfc19d8339809610c210ec0011c263a141e183d1067208721bfc0011c263a141e1884b022e08765918db0842f11845304213869205fc58f40ed81c603a46c18d5101da41820a8cd5109963bb2091c20b1bbe2e0a076c5ed10e902d605a848f0912343205ac0ed1a29029601d8ed91a321214760407780ee3b6204fc00107aa0f0c14684cb016901fe3a5806b80d6027c77d406b80d63b547c08d2c80d701ac1bf8a6100fe3ba42478d2c80ff02940918f1900fe1d7c3ac86c5249a3c3203fc4c500fd02965308eb9013e3bec2468d2c813f1d34035ce971a5a027c0528efb00d6111c0008e210c2600cc2439259114a46bc109406b800238840528efb0c26027c0358e971a5a3c7c31c821725063b54243815124b205d40c08187114637dc6e191fd022e178c2554217814a3c7c3a78efb1d2e00047108d2d1c96090c915800b101212348d78eb9105e4cfc6e140a5870a002404f806b1d2e00047108d2d00661d7c1e885a30e823c7499787fb0d7e48ac72581d50ca239bc95d409f813e029476a82b90cba0f2c1e890170e450296004809f03aa3a5c0008e210ebe0f543ae83c307a2029477d86510c12111431186250c4238b41188f1d1ea23c3473a828f0642099462b42138886078a052c0011c4234b474b818902a1027e1a28e9700023884696803307960f44725836906ce11ec109406b9d2e00047108d2d00660f2c1e880a5068a085c04f8e4b06ce01ac109ced520c620248d7932f1e3a1cac2218c6f1df5027e0528d2d0ebe1d74109806d043a3b5404f84451f023bea222ce97000238841e183d10c4618947168f1d1ea20c8460c421787960f441b4806906d5029674b8d2d0ebe1d742ce85a3014a01b40348ed51bee06042228f1f0ade0d342ab8c27196a085c7a88487013e189477d444580da3b5469680011c421cd40a88efa814b029478f8445088f00c476a44459c9619240528f1f1d2e00047108d2d00661d743ad872d1e3a4cbc3fd86bf02324c046fb80630ad2363c39382a50ca63c62052ce4b00a23a5c0008e211a5a00cc3af875b00fa20248d7932f1e3a0294031806b1b1e3b5422284eb00163c648c58242814b3a5c0008e211a5a00cc725805100fa20248d7932f1e3a203c1b78df7014a060403984451daa019c0618d8e888b4a447a8444380023884190872d1e3910c62a58148870b1cd478f400b87960f44386800a86ff1d3477d404380121054127830510761fbc0cb8e7b008600ac4598ce8842b085464281a917050df600480a91c2d034e8f88f2902ee3cfa063c0d3018d0c6657981a915a10ace004862d08a10ac60099270812738140498bd885471a1c5c14215835606dc5bc420b835606c456941cb8396187c0209346838b078439e88a8804b4d5c4724009801200942c182a28297093c17182c681bf143c027c21525990096004820a802f173c3c440098012052c18c8025038a002406f82b1002e013a012c37d0012052c1598025112644b496681ab13190df6004814b0a1e2982012c0090296) (ReplayFast.packedGroup 6 0x6e60798411037a277c1158411125206c40dc89d8837b36543aa81bc88e71acc22bc0c926f106f6079840f07f605bc22b81bd24be1e844e38dc5140506f60de8dc508e5115e0b789ef13d21e8429b41bd837a27f21e1c0f30822103c20983c308ae271c52789ef1406277c1f1852888af115c07984130956141c92f81b11295141e255845701e6141c92f84110a7b06c44944507a59a12ac22b85070a6f497c0d8892a8a0f1d4c079840f0a0e497c0dec92f037a257a283c8df01e60fec17f8d6924be06c449344ab81e6115c2d883c30822104c28389cb135e26ac1f392cd11be44c43b481ab0955141e30185f507861a6c2fe80f32472115c20884130a0e27cc4e684552775141e0798411081e104c1fd85070a4914a617f81f88a4b0fac3a98a0513c20bfc050851384964812283c6030bea1a6c2fe80f324721044207850708524eec4e74507a6d6028227cc2ff0ea60fec272cd691b29115e1e1816f01e610442078413138229244fe89d913d2290c17f83e703f10f0e0b786eb01e61044207841307f60eec3d08d7b0eea172c1e189c1149227f44ec89e912fa28e4518875505fe092c1f187e720850f0e3d081ab24be06c448e40f381e60e9c1d284e508ad03ce07983c3085d13ae1cb8d4689cb03cc1e18349873610ba079c1d703b203cc1f983d90b2e0d2403744e388a6253a1e8c1d503a60f42214c685140503ce07984e50851115e0b784e2885310d4079c457085210bc1d283a701e510a62148e09134e1a144c744e5a4be0fbc0b78437074a138a239c4eb12a5115e037915507de115c214847309c913ae4e081bd124d13960b7925f09c7268c49181bd129d11ce037915507de0e9422bd1cf1a8e253c0b78452812307540e9809088a706ac4d144519c2a36ec4be41c79c2a25f20ddc1bb038e06f44b241bb92fa06ec508416f8b0611cc0dc857d0f4a05bc4958947127a1bc42db8923074a382457a82cd05ca0bac4748929124e092c2298451151505be2c1857d002a009c0a4857702de1d3427180d3a3e2034c0bf81851e4905be239816f074a38620b7c01d0b0606e42be8015004e05242bb845702de17d4303870b134e267c4ca89a1025e1bc40aa8fde88af06e4239857d0aee1e948e383f1134e267c4ca89a108ae263a043c529010e0a32271c01d004e05aa239c4e3034a11ca271c5831266160c0d4891c89bf036c25444ad834e12ae4c1868512a512161d48e08837317f400e80270c0e160c2be85770a5a465425681b914c212144a0892b002a009c0a485c50eb2247409884651b4e12ac2808ffc890b160c2be8577095a06e4530801d0bfa46542fa801525a2181c013852d029217143ac84df09c612142728da70955137e53085f5002a4b44013814909be138e096812f12b9137e00e85fd232a137c79644ab8c06008c25544df9e5600742fe9195089a137c28a848489bf119451744ab8bb2230a0dcc583095624e448481b912d512ae3cf8583004e15f42558015003a12b42fe8577232a17d4968814903a6137c49588e9123a04c427184eb090203a47d144eb81d23e9226fc1d309be04bc271807111da23cc272818903763fb41d2890289cb121c2408ffb03121d347f544e39e5a3cac793847f1e621d343a08f2906423cda26fc8ff03722572242c4df090a3ff42458ff6890b12042428ff889bf3cb4795847d1e5d12b62be85770b06288c51b89e7127a00742fe9195002a009c0a4815502d625cc09584651fb112ae00a80230166078463a44a9895206a40d988ec895325940d3890288f7125499d4473835e2592230c1d503a6090c4a742cb9aa60b2a22fc73506d1115634289ee88a71a144a34097931e025c4a74451923a025c493444789f64b12222c1e70479110e10691c0886310c47a2902b030e3f6a218c4311e5e06047f7443182f605e47b4407d858e01f416043d1847e263a1e5c7530b6e1f521c2c46509e5095e12b867c837f173c0df437f81923f3a1bec31b0ed50ace127814b05c60b048a982b305190d9e232855a86bf173c3ce84130f190d2633f8e8a8077173c2e2878d00761e3a192c27b05120f6215fc5cf01ad0ad61a6834920e90a1e812834b2035099e3ba858f0b2e1e348aa807e844f0fdc3818c22843b0fe447b8d0b23061a34018403b8ca6460c339803a84371c7c1af421780ce46a2109c5230ab5081e2e185150bbd07061f989b68337058c0b3837c832318bc3bc418d8cea0224250400980121bf20adc0091021056600487ac82a3002454e414d8012346a08cc0090e6d03b60048704816b00243c340a58012086a04fc00904cd01fe004819080fb0024228407580120562036c0090dc101ae004845480bf002498b40578012488a020c009243100ee004814c80630024304402b801200aa005c06b00fe002c03a8a610e7a00c4399803a806301fc0058a6100fa00c4684848d1cf100c603e8a61001601fc03a806b0062177404f805f00820f441e5870d06d201e4103806c80831c341e883cb06d200041e1833b00ae010460f81c116bd027e33080010485010600083d107860cec2ca85a30aa2015c04f8d971b3636f46d280410696066a04fc001030a4bcc6fd8e071c360d2c29b407d80020f441e1807f067601ac005807514c200c42ee86610796090c39983690076027c052805716be307c0e0904f00f9))) (q (q (ReplayFast.packedGroup 6 0x123424390c2845f0c1415b4227887e11043ea421d882a4ea2108c7950b8a1d1439c877507762212104c06720d5076616f82dc83af19a40f2911f09f2096412986f9004d074e2e281bb1a3e11620ddc4c50e49066e1ef8e8682d31054172838b2751053620782e507024eac10683cd0e1a1df416141198f32005a079c6a92229005600a858c81b3005415940a5802a1522048c0150335021e00a821c8077005401d4043802a010a030c01500c1002600a800880ff00540a6406d802a0462035c0150149017e00a807e80bb00540364057802a01aa018c01500bd00ae00a8056804f00540184023802a00aa00ec05d254d0056221801d004612a41d280230952005421b87a5045e16544884023803a0054011848502d1008e00a8087004d007600e8091133500762718015003a23cc0d687f91245007600a80270886021a00ac0230c0617f400a801d05d21af417782f10bea263c4c886ad07a21a6c23089a68047180c2fe8015003a0ba435e82ef05e217d4215842507a21a6c4d3898f13221a1435680051dfe455200ec42908a2024407986030bfa007401181d30d7a274406c87990375074e048801505c626cc1668a1703a61a944b288c90a0228220e9c0f3274611420b7c68502dd06ee356821082df14142d8913481e7024410481d9002a24cc59988df226206ec15a816f142e25940eb81d307da313c42286ed0cfe26cc0798a0e8413024470a8583142107660488a1a83ab0e8411341cda41211c487f848d1f2103462d892750aa9033e17f87b0802b005410483c3034e260a059c4490b55005600a84df0411025e20c8386802b0f0c2fa860301a20fc434d8015004602cc2158209019e0b9425680971f75033e2fa86030d36005401180b30bfa181c06784ad0399034611d8423078617d430182e10d36082400e8023052a076406881d503ae0b2a14ac4ad000908ee21182090c0617f42fa8607019e109c06081b504760a543ce8d8d03b10a5630185fd0d7603040d3845322aa0a546c344538d5a3622213c427036a2762213c7a5086606d42d380f08847181c2fa86030bfa1044067841308a6109410483c308460bac34d842688c31a1488a4427884e27849cb89aa884f03047ea8fd30d561a144e544238c0e17d430185fd0822033c2098453084a08244d4842301821aac7ea4423834e2562104c59d08c2240c21184270411169e1cd816e88c3106c230459d88c216742158425041323cc1e189170c0617f42fa82e505d623ec34d88f50d0a00140ec91550412246a2cec3c3122e1d4c30185fd0bea0754303859d07de10cc229840f08261044480891b019e23ec35590811faa42ec15288f307d60bac47a459d8786245c3a986030bea074c47f83e711e60b9417588fb0d3623d4125868502de244405090b920e2233418a8409106916560d588ec8b1b1e841f9814c8b0b172c3bc41f18f3e49420adc1f102b50ee615e83b88ae71c64186836a8adf16ec24a858c8aaf003c8d4455188ba4b4426184b90a8216aa2a4c19500be39ea130c5bb0d0609843b443198632141e0d281af16c50ace20a824f058208643ac83f90566017c0ca86f685670fe43ac8415049e39ec8e182b2864b174438e879308321e3217cc3a105f10006000832481f3122407c44c185a6141a14ec389053902d61e380b484371e6410d418d8982063229ec68f0e2d14de0008dfe86370f8c18d4151803a0542135c26b19d50a9615288568a530b4c53d452587c63612183c3cf060d141e1f587fe814b0e2405244f98c42213a195c001065513ae0da8dc687ab0e846d940b587aa02d2272c7930b9112ae209879b111900ee3ca803a88c3024448141d983ae07643ad841307b1021e1f8808688ab10641ec44538c0617f42099236810f180c2fa81d703a6021a221c3d1085105a622181a902d1110e537896488530ad422843d18f420f444a781ab056a268a1e8caf507870f0c47682b5035624421e1c2b5045f06d411743878b9e1e3a15acc9f02dd0a564ac86ab13110a1e06486ad09f63f220e3c08f03d906f612586ad119e21120dcc387088502460d4809102d306bc48e40f3815e0fd414a40918836160c0e3402783b2074c07983bb01220e6c19d8027223613aa013c091073610dc01380f3077602440ec81d307360cec208873b07a20b4c4c8402781e6103c04883bb03b2074c1cd833b004e06e40ea81bd0e5210da013c39b03aa007401381d302d21fe492f823d0e76114c23041bd837a0ad4143901e856b0d4415a9072837b421415a9024837303cc1dd809103b2074c20789b113320e5c19d8411139e104c50286030bfa17d438181bc812302444c7809101e6104c4d4809101e610444c881b9012212ac4ca41b9812203cc2078998812306e43b080f30822103c20986030bfa17d404889b1140a273c0dec6bb08521a6c9dd4091837a06e41e180f30822103c20983fb02de139404882d3135e27041f392cd0b62444a048c0f308222764048853c837b06e41e180f30822103c20983fb0c0617f40b783a50d76351c33084e508aa26ac4ec89d30b6206f2272ca4913e614944e544558c0617d43b0869b09f2139422a909c89cb0bfc27244f987a21aac852873b214513963a984e4895706e427c80f2837b143c3428ccc837303cc20981b9037a02444d441bd81e6104c4a581a51311) (ReplayFast.packedGroup 6 0xfc419541bd85a606f2133c79304cd0546685815084d71d4c13542a58eaa0a92063c175018d010e1fa80428a632b5414a8b1a895f48042578531079518060968ca28bfb00c48a7416f85a605ba2fdc3ed1bad17d63418c828a7314e481745f38ce6192c35d45eb87460912195c32b0519178e3108ce28bc3163c94445d18526165434c45c98c9e09122cdc58f0b36135a2dcc5ed24a916b684a85ad21f21b3488045ad8d921b4c87d45a783ca1f748a7459d8b6216bc5a44595852618b4146458d8ba21e4c54c45578b6616b45e04549a1fe1b148834125824a29fc532812b157111563ad824f08a914f63418d6e866319e404584a084771a54347802681f33e2407c8331217904d611d813485bf0e7416f81e5276d0a061cc8c730e0608d411582811c7914ee0da80f08293006c00781488a7305e47fa4453884606cc2298423035a160c59c452f8d5244f2071c0e31ec113f610683911ab913e61fc85c889c7342c02f44df8a7a009a258c05f1d0512b63c98d0b010e23dc036871b1d0512a6356925689271b9c08e852c890b1a4c346802688e31ab42234463882a4dba230c5f120cd0ca617f8328887f1134258443b8876160c21f4453884606cc229445d874e15b221dc4230876069c5f24453884606d4663445188a2114a0e5c6a52745007e00f81ca840b007c1024453803e2222228c01f0f6510fe21f8423034e2b8a221c85302d5110634185bb09fa217c431912d11aa118c56e443f835a108a062c6ad018a1eda18dd1310ea60c6c901416f87d605ba21ec5b317cd10ee0da84228857104c3cd8b4088472a0421181ab0b062b2a211ca67034a2a021b1c8450f82066a0c7c401031d039620980e4861b1e6c92f42cb8822070215bc7a521ad0ad61708071873638d200fc0710356007a12cc2ef24bd089e03a836c81ef0c348be401f803e0d8c00f80f714760adc00f82b5149609643aa8071088210fc2df8227106e233447292cd26d221144ed89ff13860ba41f891f484b3007c07b8a3b00e2244c12c85bf056f35ec5224259803e0ad45258755056d03de038801f01ee108a113c01f056a117452540f780e2007c11389eb026216e415a8a4b0eaa110421f80f7106e1bc44118a450f420962113c01f074e01c42dc82b514961d54220843f07de069c41b891311ca4e2c11342b5803e0b2c509841300e20ad4522861d084706944a143b185ce4f1215ac01f056a0d8e50982cb835201c215ac0710b7e1d4c220843f0f3620dc411825980e2007c0d281a71286244c92f82cd05d20bbc4ed89c3045f1ab4204938881ef10ec220845d01ed089e96689da831f35dc0cd407180e21034038801f12fe10f421f86a90f02238c3dd850509d901c6038897913160964255896680e309644b3822f00e2063c4c5875508ba10ac11383a7119a053c0af870d12c2103c1b583bd081e007c4bf81b50c3a49bc477898505de02844aa418f84b2259c209822f00e2063c0a7815f12c20e3429a89850ea6089c386836b077a1e6c1bd418f84b2259c117807105961d4c4c287970a6a063c6fa4259803e06dc4bf422f803e25fc2d689750b0201c6038891e83a71e9c0784085871208ba038c01f036225fa00fc577010a25e4042801f1316108c0e98070810b02142bb8071003e29046678a3f096e1a942118443088210f421f83cb10d613b2042c01f04b2021415a815512990ad6038801f04b202140af8a07081e053c22185b908c20e341bd9393077a29441d8836a810b110c2dc80710876110421e855b059621f43a9836314a2021429c4259888616e4038843b088210f4667835f0e1a1564113887d0ea60d8c12c89490a762b0c09889f083a712dc0e9835e803f114415a8755088616e40d2845d10e601c421d84410856089c29d814f02be1c34090801f074e064a228c2b50eaa11442c1845288a3108c21e843f08e222043dd845088e3110c2db82b508c201c4220843d0ab21c444c283f3238e2582230c7a500e1108e21184430b7214044b6442380e21e942bb8501144a11842118a2a88c315dc2808a2500e2333c1af83b11451108e3aa85830846114e229891e88471d5403884430846089c165840f071e471c386814f1a1d108e3aa843b088210fc443822710ee1c4429d812d1261007e0388443123e24c4098801f12590ec63a9870d044d01c621180710b0624d20e9c6a50e1a0ec2038c42312ce110c2dc812d0876110429d8873087e01c450c8753107101c62118967088616e4096843b1416110429d887308ba287443c885d02ea14bc9c0879509ea01c4482821b193e084428a89f513ca051c0e983771fd51176220843f0eaa20e2229c15505950ec6220843d087e13b41d88558844f110421e822688a31aa42764443888615f44ba42b58aee0ad451244438b0615f40d2893e88571d5416542b5887a10fc28082b48597110421e82ca88531ddc2ad4427801616aa0f0c79f03c1109693591a90bda003c22e4227844e4c52038c43b087a01c42494423835206bc2c1891e87a3155c22d403b883200ea1e1c6ed1ae623321c3c2d507c213ec35688ca870313ec89e42cb844e21f42ad42b7844e21ac21e843f0d5234da06cc2e301b10ad659986a910d90ace1e5886a852b1a0c6274259844e1d4c0d28984810b1bac042425387ee1c0c413423b8476435424090ee8477)) (q (ReplayFast.packedGroup 6 0x51c52e81250646015c7ee438182be2b62191c14714ba296c0928fdd0de218a47ef40998d3e02e404c8fba859f29ac0d38ae682030404159ca63034e2b7a080c7a302020acc21b83a503e10ace17581f084c329940d38ae082031e8c05c8099020213ec2ec8fb483e329540d38ad0833f29b40abc1a715d103c62e287a30bbd00b60008577005903ae1f683eb15a500b60158001005a03ac17783f10f4a435c57a815701e22bda0abc7a5086e171410140f18d52103461b88df226203c429840f387ce0fb456b40eb805a00ac00087a515ea298457b87a501d61a7c57a860d01e643641ed8afb0b763f42079c60d0ef6035c07940eb87e619f42538d7b080e327c33f86a901d62c1c57f8457160103ae284861b15aa2c3c79e8b14805b00ac000802d02ae1e9457a8afc805b00ac0008a61005a2d145a58b0508ca333c1af842b0d3e2d242be919f15be2c940a38685168604c4800402d8f4a2bd457e8a61199e12dc1af842b0d3e1a942be919f028e067c3a985bb005a13d430681f104c203ac16782b3160d03ae5a6824d249603aa167c5bb0ea64e0c59382b38a4611ea130c09d03322c1c232900083e32b8c57080eb0a461254159402d8b9e15f4667802c833f2b9c5858b4f165613ec3068f3c805b0d7c2158d0706861cb439c81470a121834859903f2206401c191802c8137092c167831c80570004015809a8203171420e40d9892a1aa41c0402b8056088201dc3e104c100ae015803b166a1a0c2dd875309f612542be8b3714c215dc226906f167100ee01581f107c21bb4466912d007606a41a08ae880771e642be86830b7606a45708495070e13dc56293b30a462b8a015c101166a2cf40158b3f081a2b6c24a84fb0d5244f405f819f01922c4c06c879f193e15dc27c8b21028e05b459b81311fc100ae56d85bd07f2171401593810f2a00ec59684f523062c4c530867f01921254356866f09e22ce4435857110c20e2459b410185b607c4080879f0aee13e40d48ae915c62b843aa8495068216d46e5410187f217143ca8775020210fa27bc1a915a910fe1fc85c50f2a460c530877500761cb43a0811918da04d220ec79f0a32177a04dc09b087d072e35580fa8137000404d81cb09ee2c4c5819359119a44b48c38b33167e4e8c3528577083a29820e5c09b000213dc2dd853d119a44b41f081a915aa2b4c16c84fb0682232c0e58ae889ef16ec3b0860d070e2c0c1f586b115b5026e04d843f966a07c60d48ade8137088400081f101362cf4585860d07670b6497242f38b6a125427b843e813700040f8875505e62c0c64f857716422b6c59c809b0cb50bce0d48ad3274a07c617981f10d3e2d6458d860d0f32086c9d9816d16622d4c0af904483e30ecc5818b3f16261a1c9c0879503e2025c27a83f70d4a29845908adb0b7a027479e824d166e217c2b89187083b03ac59c43b383522b4c34382d903522ba456a85cf27021e5420c84f5012e1e3453086a5092a1b64456918701d613c4571819f15a215a4173902683e300ec0f842f385320ecc1798b051692092c0f8831d16950bce1d682f287670b541698b02875b102c1cbc6ab01e3125427d80f0864f092c18ec6b30c650bce17986a116190bce14c81f1167a0b6e0d48ae683e31e642e782db077641743c686530e5a4acc0f842db8b8a1e648c1877501ba1cb49598118852b0c7420e428383ca0e5c42682f30ec638f2075c49509ee0a0a04dd0430a4603aa000c001247a29a2000cf0b01360fc45a382ef05b61044127856d06e62b942de83ad16aa1a0c1f6829500de234c46a882910c60934047819903a20cac1468b2903b60c9c00043ad8822185a16dcf0b01362d1c58c86ad09f6125417783f105b610bc1d28af885b70fec2098b5701e3032489e409b9e162d1c58486870d5e29a4078850d01360b6c34d8b570d52236c36c83b3075a22ba34dc7970d351abe3578b4716121a1c7858ae50b7a0fa404e824d10c623549b086ed16a91aee126886311aa313a358c09d26ba206441f824c8d5f2d1c58c8b090d4313ec30d469b8e422d5234bc415041a0e4c02e8d5c858b0b14935469585c6454a33ec7a323410b7617382dc8cf7418408542c5842e0b12333cadb166e04c459042c58caa4a0c16240998cce026c04c8ad28ccf294c04e8a568cbf2bd48d8465d8f324eca32dc57d166d0f0e1f083c28bf717ec599446f97b61a145be446d88da2e8c0978bd488db04ac0968ca888a311b423784508cb323843dc91468c9f0fbc8e3460988261c7c8e3838f1a1d08d6304823483df07bc036426787ea1d6c3c98703053e342c34682668c7b095431e40858e0602121ebc3f3080d01ae29183ca808701ac1eb8042808b1e84022414d87160532324d3330dd918be315862f0ee5191e99388928c7b105490f41b9837230ca31dc0cb019a008a193c2fd064d0e26226928680870e24021463990de208a0b7c6ad02dd18d6169863381924e3a30fc1b103562b5230dc2d3270918661f68dda8c2f0bbc0e0461583562b5a308c1ab15cd183e1f882ef23e918363418687161518261e28a888c0f181c04c809b16e5181e9ef8a728c0b1aa43568b1c83af0e7c0eb456f8ea615ba271c79309c513f620a84fc8c070fd499c40f78e3203da215c3ef0855076612781d8837310540dc432b8ada093c20882e11cf6) (q (ReplayFast.packedGroup 6 0x5d401582a9199606e435480950b0232946598bc5198a05744ce41b983720252154c239044e05d403f802a854713d49d74257819202f211cc05d192208e466586ab18d2092c31a423980ba32442048c6904960b4c6528bc507d208e465982ff0d5a032405e858b1eaa140466042398b1a0174648840918d20b4c66386ad0192495c411886500d63302113c05d1e122cea0f4c2d326f907563d08c73078a07520ecc2e9045506e617383a90b9608349e28dab047a19ac23c81fd015a04e412b86730cf2135a09cc697004d01162e5804480bb017420d821480bb017420d8f0880d714041c2405d883600ac09c81e903b206a45f6841b1e16172c5f2806b1c8a0e84345869100ba2edc0af85a911ca02543f98e53017e04ce9de84c905650176381830500ba06e2035c41b1e1604cc03580bf166623943f98e53012a053c17383470e6a4f12035c41b1e160254159809100d507a609c81a917da026c5cb41398272076620d81c78af63c2a09cc41b005606a45f28139176e071c03f8b96838f0ffc16c819d81921ab467b937324ad04e603f81a908363c2c1ff82d9172e105c2e587930e3e472c1ca86a50192495c41187f30346053c687813880ff10643c98d23033a01fc1de81c700da095c01341c78f261bd48ed419d8bee1adc2584139882e1e4c38f88270ae6472c113918282034ed4128813c81ef0f1403ec3cd061201f2077c3e106ea0c6c726402b8056024a035c2e701ed00ae035802b01de332432483ed178903be035802b01dd03b61ce80ec81df0f0c19140ed820204e430140e18d063f42015c0e1005630c204fc40b02be1c445b28d5911c60ed4154402b81c201ac000802b07f20bb45e2809f03b232cc076857b01de331a0aecb6526f2237c05f87e3038e0aca077c71102be329417f83a922ba1dfc46f88e503fe1f8c3f9823d19ee02fc159808f02ba07b44c9409f81c201ac1d68c90805731a40778c9100561a1c206819d1966027c46f85a91339027e430809e833b330428482e7278a0ea439a8855043a02fc352917e81df31a43438bc500560fa46f140e198d601ac00080e101de0764076857b026706a45db8ba917ca0bfc1ba88b481c3038403540f184e21b740ed93b081c306a407040ef880206a41cb8b9681db1c0c16f81010472008409e40e185460ecc5c140758d560b54852406b81de30c4077849500ea332434185bb000203c466582ed026632cc0ce8bc5075203b40358337194a0384047824d0b02219c66287e903d9038617682f880d7106466486990d6a03842a680bf198e160467b8cc500d61fb20ceccc90b761a0c099819d196504ce17681d919220324238886b10c20c2a076c66b03d2091a04fccc10b0204ca03ac00101de03c466580751966125427d819f19221ab406484f110e21fd467b899c80130fe4127828f22a610643ad87ef03e6027c35b86b501da165c004419d99221ab417684fb092a067466380c909e221ac4308575198a330428b92b105e5097e12f82b2833b324435680c909e2054689c8cf681e331a434380f119921d4c2dd83eb178a00ac24a84fb08f609346f788670fd206742998cfa81e3332c0a8841918d21a1c3c98bc5005616f41f4824d10ce1fa40ce8121057632941b0870307420a7c3e1858f067e18b407842bb83da33ea099c1331989054663486a1192103be077815105760e0219bc3a105da0cda15dc68306450766171820d0f6a07641c882ba870331ac176832307c216ec37688d510c60c2a19bc1d70d810c8e0d48bea855f428420f90b882a30abc5ff82af01de1f1c63f85bb1ade2354431815105ce0c2e126808f05f3145c08642af800203bc0a882d918d61f1c34f82e70752420c7af81a917d616ec6b788cd11aa461c43188b1092a13ec943824d0dba0cdc04784ef017e0aca130c1a916da07be1ca871f1b6e0b9c42a820d0f6a08f427e821d019607bc011415184c203bc1c386a118fd03be0778151055d0aee06680cb088a008a157c1a917d905460a8819f88321e4c0cf410185c6093c0804151800201d40a8826183522e5a0b8c12105f1054600081a9176e032423888710fea33dc2bd8be480eb1e4c1fc8417072a1c7c41391cb02e21bd48c1868d00ea05441b4830b0062145c08682ed01290496064847081df00040d48b8304c22fb434382d909f60c945f28125175203bc04782af092a16d429184b508f6219c1db881b18bd0496192879308320d8414f87c30b1e03749d092dd00da18ac28b8bcf24d603e2077c79301de2edc1928be507fe0abc1ba815f05b2148c5b682e707520acc72780bf024a0aea159c2e7020509860d48b830d422e5a099c509026504de09b813d827204f4011419f895a163c9d0878d0d6a138a080c2df0bf903de1c88cfe81e301b49d040ef95321c7c8e583950b32163c35b86b501ee009c37f8daf0ee1026616a8c0e80af164434684850ede138c374402b98d202745e24001800200ac01682b300ae026407882cf0d0616ec0808683081a236c07784408203294c1f68fd081e3173428c80f08133015c255819e80071aac16b800280af0acc2be810100ae1e9416786830132435c130850d13ee069c56a426194a6186452c405782021e9421d819f04c20b3c2e7835f1a0e479c21585230d060d0c02b81a715b20e04061856f080a04963fa81a280af) (ReplayFast.packedGroup 6 0x103429741ef8a0a15d40f780a187862ebc3378a6080ff141498281b716f244c4050807f0595097e12f8df2860b137441c4271971a092c20482d30a0a1ab413880c9065d097e2c0825e85970094223427188120b4c9aa86390595097e0db82711c3e175410a8e0503561a1c28585d7112a2184700825f0d422e32138c1b70aae4d540d581b70baa0854449881d04e22e34117c2d3045d09c60d581b70baa085444a9131014201fc282827085bb06dc0d58b9e84e306dc2ab85d7112644b40d58446846b08d42ea8f0b06260a041f7827110fd08d60428235036a38c211ac1b70b02021470882350aad09c61cd938a810b06dc0d58271010a2f1c2ea8215053f0e445304271885606dc0d582710baa08540428bc707d64c845e4427187de0c4c1cd827105024e2c43f427184e202140d5829f26be0f741c3429fa6be0e1c20e8b8684e302140d581b5150e4ccc19f4253970e0ecc5bb4085810a09c41fb81b703561754785870306c213943c98a9f04a60a7c1d0858f178215ec7028baf1786142c0af85d7112621ec8a3870d0e9e4b743c4419d85a60672138c3130a6a1e5c1cc8281234221fa042c5d505ba085478581b703562f246f9858117820edc1d98baf010a0e1c125870307ee0e84182833b03b60d8c2c2867f259a1aac169864311be4e3c27a8883017e09c21b1c1b703560b742ea8f0b17920edc70283630a160e1c2eb80851126225c5d742dd835606d411a8c73008a0fec2088a7d08420e1a050c0a1178d0956173839d060a08343da89970ffa008c065825505b912162fa8c76815315ec5c0408587420fdc3ac80a90109115e33586e2889b139c2ad40a9860a265c09e81970c7901f63ad84190fde0fd417180af00fa39ec22a407d87ea093c17180af015204fc149859500fa008a223cb33179102a612a80cb093a02a4046407d819a01f2222c2bd0215110688e86b887031ebc6d1429f8f260a7a0c0c181070110fe71687cc882f042c2648102827f0b8c12783f5027d0a061cb829b10fe105c0d5842b03622ba496688df22620a0457380a115a60a0c568441787361e8420b8234887b17c42f68726879b030c25242818b6216cc573416f868e0edc1cb81b1035606d4211816f05de2b8c8ab841317d24b3446f913105020f345f3828316d505be0d5843d170205bc5f3443d836a08d4211442194e24e1c543441d82de2fba1a3c57b076e0e5c0d581b109562ba496688e50d5603242828346882f0bbc21b440196ee0e445d843dd81be29821dbc3b7078706dc1e143cd8b6210f21e1c1ab17850ede2ea81c683971a141f581ca852302bc1484397870e06ac5c443878c3e0e1c1f7842b03560e241cb860f05de2e6c5c59157078a0f545c9857b172a0ece2d4871102be19621cbc387085606ac1cb85b116e62e6c1f59320872f0e5c0d58b98872f0e1c1408389046b04cc11a4393956235ec5564267973235ec5c940578e061e4c1b08267053e342c2c783c50d1a015c02f874f0c961e221c8c5b10142143c93a4389835606d45394387836e06ac5c6438585a612a20c0c539030e06047f043819e9a3dcc0bd8f3a86fb2b4c0b78ae686c7102c5bc9387177d0d1e4378865224a175a19fca85014229c2197c5871ea9084e43d8212843b08341c9871f065e0874036866b04890cde0af87110efd05762df875307c602740ae9359119a235c41a87bd26e10c6e2049242816b02d4161415d8d1202745fb9358826f0c6c09b82f105d20bbc0158b6d18962ffc0ae840903790c6e09b82f105d2303a138d3af04e10be635682f8862f4acc2f6916e85f31a14125925705f2207a09bc137062e0bb46184317826e0c5c1738c30862f04dc1668c91081231a40158cc9194a1a14125830986120c2e1f3875319a50aae43887f50f7e0aaa0b1c1631a750c2640f82ca85f30f9c3a9913106f90bce2db8fd0826f04dc16fc1a9175104de015813706450b2e06484a8826f0b3404a82ed05ce04da135c24b0d0a1d4c135413787fe1d4c1ee8215026e1a140d48b97049609ae165831504d607a209bc3ff07ba1084421868506c604dc18d42ab8d5a032415581a303fe4c22165c75326ee0c5c54b826e85773e147ca847f1ef50ab6009800f02e508e67b681831fe102c603191bd01610416008800f020903960088cf280bb17b4935402b80ba07140154099813230c2015c05d055a0bbc165805d055a0bbc0158d4102ea03946e98239034a2edc5ec86ab02a6032422391391ca50ab601581751e1500b60b38163006100ae02e81c500ba00b40ec802a854717b48b2879083b30bbc11541d585de49ba09bc24b172d02f620582ac80bb017415181d90546017409b81d5054601741d382a300ba08ac02e8535026e0a8c1f982bb080e18741fd8bff181e34f43aa82cd0496307c16f80c907c602f216fcc1f05fe30a215dc05d0a6a04dc626423587360fcc639870304690aa6154818902fe3d2a154cf6f02fa40b2151c05d0266089e1138af8847306945cb4227834a2db20aec0c9181d04de02e81338f422bd202ec23902ba089c0ba802b0b96017454f8ccb1c8a1aa454f8ccb186e23943f98095073a04cc05f80cb019a04dc729423980ba3244356805d18d232440ae822702ea00ac5e283e90b962a7c6658e450cfe06e612582d3271e02fc32182a31bc5057611c805d044e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a143418c66802b06dc0d58025002a013c02b887f010a076403f80a9046902160d880a115d20f9c2d8808501422ba41f3805710fe01fc2d880d103a102169908ad280af06c406f8ad5010a21fc079807f01422ba420585b10ea64b3435581cb11be03ec105867f015e0bbc1f892bd05260e3c12480cf15b1013e14d8015804a03dc00a845d036a015c1c4850500ae028454385b1009d03de02b85d509d629e2012c1b5004a2a1402b819e804b07bc0e280f71c620f5c53b802526d107162ea81c514f107be0da81ef00ae02840d88ae883df028454341d1815e07420e2c0571e15028605085d51e16015c55f40a18f3602840e241d9836218520e2c1c50f36435c00a887e83ab0b941c593671a9d07160e284130a6a18741d28e66838b06c40ea81c507e2104c919887e83ab324c0e241cd88261e6c5c741c5802a06ac1be8ad4833b10140ce419f836218420a8c6670c0204ce095812f17810496033810281c3162427640a9815e0caa042c0df0c2901fe02b807f010a1e6c57a8e66810b06ac02b81b1024a038403f8ae715d22b7c09980a915ae0ad4042413381be2b540798dda824b01fc07bc7a101432bd402b8e6680ff0a6c02bc1ab01ee0284092807f033e005402b82ef061a04941d68bee824b005402b82ef061a16bc05081c5033e2e640548b9a81ef02840cf801500ae045417783a7061a049407b8bbb17662ee435580af0b620f9c95e867f01f503de00a805701420e9c1778125039a16c41f381510d5604cc07d867f257a02bc07b415185de0c3435680c917a605442bd8be8839b005402b819f074e0fc4177830d024a10bc1fd8bef0a0a1ab4064913d0b0e013a099c6ab05fe33bc19b82a126f1049600a805705de0e9c18680a1038a067c5cc8b9b172216c41f380af257a034633f8fd08143005402b82ef07e20e9c21783c5061a04942d781c5072e067c08a81cd02660f540688bb501420c920e6c3ad1759034600a805705de0fc41d3842f078a497c06882f70e761b02068c01500ae0fc40e282ef061a0e9c21783c5033e0342092c1c5072e00540cf8057022a0bbc1868125177607345dc4125838a0e5c00a819f00ae04541f882ef074e0c342178125078a0f1c057828d01a207945d58bad039b16c41ee40d1872e2dbc2d88b5f01a20f540af8a610a0a0f742eb8be311261194109415182a201aa0e2c01508ba015a0cfc01503b2015a092c39717462ecc5ee847301a103de2bd8bd681431a0c2858495024a21ac4309131095d01fe6a580f71199015e0db8057171a01fc702850b0b5e09fc092405780fe38140db80a1002a015c28585af033e07bc5e340f7a30e049202bc015036e2e7c03f8e050a1602842ea83a100ae2f1c07b8b8d0d061ab40648471230e2d8c45682ed0d82198436b40f78eb60b8c1278419027e1fbc31d93230582145c22240098eb60b8c20c813f0fde002431d867f0d2603dc037912680af0e8402b40a1836e01fc70285af059501fe0db80a1094601fc2d883b7038a224c9aa41c5971a0324356918700d62ef2050c1c50946005403f807d05ba29840db80a10b022f020e2c4a300fe16c40db82ca8373399c113416f85ce087209fc0ab027d04ce2a98346822b0fc40ea40e18b3a000206fc31305010346189816e80ff06ac2ea809300fe071400a407f836e2f1a00ac581002a01fc0d58b7e81530f9c070407f8356005403f80df170a03442878b7a80ff005403f83a70a6a0fcc20381ab04a602a206fc23503562dd200ac01501be06d40d5829f1509005603f822b0af601fc0dc80df040204541d3801507e6101c30e8a610f420e9c0e6862f026610e422c40158f4217543348741002a147c19a8e9e839b090c711813482674c3c009800f0096287a08ac07f046a175411b84790f420fcc1d38a61080e073409981150a3d080603f87a107e60e9c06f82008373037c11a81b5035629d2099c64527720ab40c940df8af601fc06f813309461a7c0dc850b0d0e17543cd8517220d06e60d585af0a160b242eb864717dd04ce03f80df046a06e4099825f03562daa12fc07f07e61d841d3861d0266101c29a938b07f616bc28585d7112a1f8c12f81ab04ce4e1c5f1425fa0862d841d98b7083730fcc1d384070a6a06ac12f41678d5606e206fc27100fe0e9c18a833f081e059c14f81ab074e38445f7840d081e2f4428780df0bae2e6444982e927161fac89683bd077e17943c080bf0d4a42da19fc07f067e1e6c92f900d05d20d840d58401080a0d8c1c88bcc86c70bfc3a983e30aaa233441a824b16b90d860d58b6e867f0a7c0d5832597ce2ee45f783b317c10c5611a831503560e445d0431583562eaa0b3c71f0f36472c92f8609201a0dec0b383bd227e0da2138c07f074e14d41f982350f4204cc6be938b080e17540d5825f064a0c542828270864b2ecc5ee8bd70a4a2e4218ac61d07920e9c29a87a107e61d6400a85cb087217e43ba84bb0ba6087c2d58545032509c61f180b7216a0c545ae81f916e1097e5d68ba5174e0ecc5ce41efa4ea352a06cc68519a9028627f80d080ff06ac6f981b700fe2efc5bc80a105922f1a050c25f036e01fc5df8b790d422e3406c850b017e38041738495043a0c9405040d9977e02fc5e4840d01b101fe0db8b7904e206dc282825f017e01fc2c38557065e2f240f78e00865f) (ReplayFast.packedGroup 6 0x4b42162c2e9086e15dc3a682c5026b04d4530446f8d0e11ba1acc17d1e650246048838f05d20d621b5c52f070d05a62e2802a81230e3c174809127160efc85b80bf082a0ef41b5814f0a8a0ba421b87a505d202440b481b9061a099a2a2d12f166502461748091086d14be342836281230ba420a938b077a0da41b5820d057a14bc3d281b90122040a297c7a50a5d14f629e8c01187d14f6342868317f114be20a938b077a0da410683f107e602a4164825f0a5e094a29cc18302fa3f820a8cf3b02ee3d32099c15102662e7a299cf9d0d8a3e7a0c8c4590e4a064227ec4fd0a921b1c365910e845308a41ee40758f4e005406b80748a6316ec27f452f8b7e027427f451f85da456a278c79b15e90bbe0d286ad035e2e32176c4f105da0bbc18c451b83123c9a288cb3903522b8a082c57d020a4b42287c5611b2114367958f2f09123cc2285c1a5175d14160d781a5177d13fe34186ba89e3160c27844fda22a4444368910889e30bb41778094893f16fc07d42518b264742046c251014e023424f85d0823349ac8cf86550231121e01885e285ab121c64282d50889038638880e089df121432f434987de0d2203ad0a5090e11140f580751909121e16982d904391206354829a85770aec277848709024342277d0ed091a4302276c05900e5026600a80d701324292273c5c50f3e177a272c31500560c92155c2ab09ca160c56944e5855606bc5bc87a5035a29c457a8b5a89c71e6c25dd3950535108e2c08334860b1e6c29d42e1860a030c25d84230a760b8426cc79b04cd0b8605482e1272e0b2225dc0e3084512d60d382aa8847030c211830484e70fa49b2827288470ba40504393885604da18bc01501f50c1616580c385ca0bac17880c3060a111c29d879b03de11149cb8420860b030c17882e5088e038e3d0853a8187030c17882e501c62ac40d38b988223160c00040e385ca0bc43d183f30186358c66780e3035a04442c18b1c822315dc2c186a9079a2c449bc8b1681c715dc6678ab3154a0e4c21186a916ca057c47087b901c62aa2061c0c305d60b945b982f1034e2a52061c7a505e20bac17282cd0afa035434287610976170c25a84b7082622142e786a5062e04440028fd32786148406186850ea62ab453985b7189e232418288cc896b12d455981a7173512d61f5868509b2160c25a44d985e62ab225dc6850ec21a7c05c8fbb0c0e12ec55544b5835a12d225dc1a7172112d658e83cd24a512162f68ab680a7014c02c8fc48883467422040d9890a1a1c06c44b18d0a44cc42244ad834e097a11cc2390312061479943d9819210e2016c02d0201056e07982d9059105661fa83d902b2056c05584ac895f0e2c0d4841c895b0ef444743e187c24baa254d26b05721722252c58107b9005600a8d3c8133005404c4137802a04da015c0150055000600a8000893b00543f8447f802a1f1a01bc015006d11c600a8b0888bb005455e4447802a2aba222c01518a510e600a8b188843005464c441d802a2faa205c015158d101e00a8c8c880300545db43ff802a32ca1fdc01519790fde00a8cbe87bb005466243d5802a33621e1c01519b50ede00a8c7c876700545f243ad802a331a1d0c01519b90e5e00a8cde8723005459d438b802a33221c4c01519850e1e00a8c5c86fb005455d437b802a2ca21b3c01519490d8e00a8cae86c3005465841c9802a07221a3c01516a10d0600a8b2e867f00545ab4335802a2b92195c01516a90c9600a8aa2864700546324315802a31fa171c01518f10b7e00a8af885bb005462242cb802a303a164c01517fd0aae00a8b82853f00545e2429b802a2fb2143c01517b10a0600a8ba884ff00545ef4271802a2a0a133c0151899098600a8c4284bf00545b64253802a30f211bc015159908d600a8b96844f005464b421d802a3242109c0151995082e00a8ce08403005456741ef802a326a0f5c015190107661cf86c083a73fe4802847f1ff907160d781b0836f093c6b09152836b0bb408641b1802a33242c18b3d034a2f1a070c78311c2238c3dc87bb01c2156207cc50101f101fe2e2807e83571064442410183ca0fd48a7810124c1067e1dd92b881c7148c1b3400385d60e8c8c987a90006079471e873b048d000e0f5919308263a3c175808505ae066c35584d90006067c0718fbe800707ac04291930826066c1d182eb048a198453085110005067e1d18657233201a40c985811bd5066e00a8c70810b00546c5406b81de00546638015192203240158cc9194a1ab4660806b10d644c404240ef802a160c0158323019f00542c182df002a06ac2c1819f026e033c20c81a9002a0ffc5f28bb706ea0bfc0778215049e021c4668ce4810f057c04340ef82be0bfc1ba82d90d0a03bc0cd82491082021e3f5882b010d033e00a858303560ffc1f081a917ca2edc5cb80c906ea33dc16a80ce835700540cf858304c200540cf871f072a160c1ff81a917ca2e5c35680c905aa2984155806a833f00542c1802b0646160c00a82df002a06a45f68ce7068103de00a81d281e7005461840df81aa037a027c0151576013c56640df81ae146c00a8aaf050e2b1a067c7eb1049015e00a83e718ca31e464086f10b6e015a054c0151895028600a8a92810f33dc6818352810b155467d407f8f3e021a02bc89f0ecd013e2aa8ac8804b)) (q (ReplayFast.packedGroup 6 0xf5c2068b951716024c09f86a901c10c6e09182f105d2160c0d28aec862b49ac07c42fd85fa0c1e2bb812285fb0bc41748c0d0246160c09182e905da0b3417e8aff000203ac34280b915aa2c742df86a9012644d217ec12305e20ba417e83070afa302a183c2e9099e06945c442fd82461e9417882e905da0fbc327839b08560bf421983c5060e1c1c6058c130aba3012183c74f087a1f3217ec12307de0bb43d2839b08660f1417cc741087d0b8e2be930e817b092c18d9373017909861588e5b088504de411886509e5046608c813f1f89048e09b82ed059a048c13082e100560c54125842b063a082a130c02b095e048e17681230d0a098464282f10591048e13082e305da066c09185b70ed2233489682f9190a4b341c981ea85f30b8c176819b024616dc14ac2950ed1098617681f90d0a0b8c20d82ed0336048c2db8769119a098410a42e385f20b840d482e304690be6170821d05c70b9c04a42c389d213744644295919a098640e822e8247048c17882bb052a0f720fcc1a90555066e1f683eb0555048e091858104c1048e785813708560b8409b839b07de00ac176840905c61c1c2c082c303b60cec17e8123041607ac0cd829a8247048c17c841c8247048c1f581f885c700ac1ea82e3078607340e542c385860aac20e829b102a1302161c2c305f3069419542c3865a048a15dc5811e150a560d4827e81cb0394968429189222982146c48914c109e62358a6084ef123c53042738cca2982138c66314c1054629c815082030e7408040cf8836033a135c1330ccd09761cf8456802b0054275425985da121a08cc1e9023103be20d80ee836b02ac0da425785da0a42127c56b092508de64f8084844b0fac135422380fe1a72100c2b10d4507a62bb84ab038d074e1b383ff07ba0ca414f41cd8b6e16fc13f41b7a6e60c6a0cdc3ed0ea6144c42241918b0601120c6c57d0bb6176431b41718df6113c01341698a0629820aed235035e069453c408d8d521ab4559407f82ba0234015807f0a2a05a417683f90eb217742ec91830eea19fc346806f011616ac2a386e5089214b408d819301a600020aec5770055029e3cf802a811b05a41fc820281170634250808b020500c617680310c76042203fc3f902d2080c0158c9f0f3e13e42c181e100020fe496d8d0b00fe0bb4046874108b205d40a38a61018e029a046c02b02d219a42bb8c9f0f3e160c000814714c20644254808d08da142423a408580560212051c0a314c1052e0af83ac827f1194530413382ea04ca08acff303063dc207cc0f914c103ee06f8044810b01340228abf002a0e64042853504ee066a042c2e11c6a021206fc7930a7502e62e7879d040d029e28680a71ff2123c7fd40a7891a122c802408d83a602347ff847d1ff50236241808c814b06945e1408d89123fda027c57108b5005606d84b5009a000e00a8045000612b200ac3a70a3e104c1f8938b022a005403c82cb04ce11cc2bd82dc802b0e9c28f841307e24e2c00a80d7009e02341e3811505da1d1c2f58c350142145c05782930e920aec53040a185da043408580a7194d02361d382ed009e088c1d3851f00560f1c17683f1051a023c057808c813b16b4049c50114c1023612f80a90a62094a027c53b04b20116138804d008a013c55f80a50172029410080df081616f4192809d0d0e02341be83e9074e103414c841105c2024c21782370d3e0efc0ae8fad01f6097435286cd1f560284161822d1f6d02361d3808d07d210343aa824b03960b4c0f48273046e0bf40b840a5874e15b406f404f809e10241388045081616f40268abf085607341d3879b06fa0f6c1f983f1086e08dc19282cd0ea60274344824b04e60a54545404f809a2afc1d3879b05c210da022c045009e1e6c55f404f957e01140268271074e104c92f8433271a14d416682e107e20df411b840901920c942df82f8808b08040268271157e0e9c02282370b7e0fb4027856d26420c92027c271009a2afc022823707da16fc1008447014a4b3435580fb11be19fc8988fbd0dd6013c05082eb04f1013e2c0804e814b111c2df81cb06490116100840d0eaa0114115861d07ae00a4049837d059a104422e8325002a0f9417f824b04ad024e170822a811b111c1708e3480fb148c599854511be23841e587b9089900261fa875b05da04fc20c807d049e00243f7863b05820234052820f060e2dbc03e8009083204fc3ad87ef0c76093c17682c107ea0234052820f060e2d9c3a9807d0012106409f875b0fde18ec0a582ed07ea024c1af83070b9e06dc04782250b7600ec34184fb00de11ec29085ab0b822f04291865d17850c1e29584ff00fa0694000841905da1d6c004807d07ea04fc3f7863b0216024c2e7814b036e08942bf85db0af20c1c341806f08a914ae049835f00fa141408844ff81260d7c0048159835206c2049c13f0eb610643f7863b05da002403e83f5029606dc0478159056a12bc29584ff0125056609f875b08321fbc31d82ed001201f41fa814b036e023c143841d0b761a0c126886311aa1d0c15a829e814b02940ac43a582be0e8205ac41900da02d21afc7a505450b160d282aa854710441748435077e10dc04883a5058a14bc28a87390afa0d7c15184588a9315f422d452f88220ba421a83bf086e0e9404887390afa0d7c08680470546) (q (ReplayFast.packedGroup 6 0x7a421b83b306e6021a0e0c14d020e4ccc06a407185320b84038414d820e0f9c0cd82b50501041e14c82e10822070420e40d5816210043a981070556000c86b8335056a1e6c140829b01aa0132083c6850ed2073414c82e100e21d4c14c82e1016210041408107008a053414d830d01d60cd20a6c0450162100406a8422820f1a14271853a818b450c7b340b1816203140a682350122041a0a6c0c5035a0114091814d0392074606d82aa83930fc4022812323e9036e12582d3083a1a142048308818b10741a2841b066a000c1c682ab0d0a031406d8123012209f411a828108120b4c12582250616420c7ab881f0d3e105c0e480bf0fee495c15386bf0d4e26ea062c25f083a000c15586850336011429d80c5046a075425d40c5808a000c06282aa836f1a1440988cd098212cc3b2414d8fae0a0207fc153080103ae785875307ce069406a829b01c713c412f40d5880a054c1bb82ff02462b742a288df11c202fc06487b1105a08d41248353082234ba05cd08d212619347b140379f2219348744029805200dc05c80c30d0a096c07586a9272a127c5294029805202e40db82ce817300dc01480010172055c3548c3711be238c8988821045e03541af8ad5108a2c6a06ac1b7005100de0148001006e145401c80d504722c1a06ac029000200dc05c815700720d7c1208aff08e61f2c5804037805200dc3d280d4806f295c0d382aa805300dc1a080b1065600a4238833526da030a01bc0c3005211c4058832b006e237c8988845066900de16f92cd087200dc0a640b18056038c0224029800202c4014832a81630fc41a380ff009a00e405891f5068102c6000833507da02bc01c833f07e216a446f9131189e19fc0e88293033e10e412486b31ce60d241bd4037816200dc1a340b1800200dc0f0843b007214541af80b083c3000421d8039017205b40ab840f01223a545838b53162e2b8c0dec5bf039502c605780b1021100de01b813f085a024c0a7816d03c2024405881bd000214543ce80d70c0a43920dec093037a0f647e141e1806e04fc216809307021e9428e8333008900de09f816d085a024c0a7841b0002128c87481bd0a2a0e0406a864f1f8a09841008faf006e400a0dec51d037a02441ec85448233188407c40d581fe055c11090d701ae0f3406a86a91fa903fe3bd80c382ae06f408c80ff00020a642e78799040e1ce41108437018607c208cc5cf0f32000410381e908761e6406a83cd023106f60ab81bd03c21e6c57a82de83c30114182804503660e420dec39103520cd20cec13f2125055e0ab819d167d055e19f81e1161a07dc58e81bd16b21e8c06b860505a6055c852803914d906f60fb8b1d019210240f08b0d037a2ba20fbc33f02ae0d7c53641e195d2078401c81a714d9078600081e101ae0cfc0fb82418a2a08e6057810c83ef2c74064860514da035416b8fbe83c30adc19f41b78f3e06641f98ccf1f72349c6a680d7018603541e686ad1fa9066618c8199007207c20cec1a915d1066616f819909a208dc00081e115d60dcc57983ab0436063c57e419980021e7c691823703c207dc5778aeb086e2bcc16c805d210e0c8418f90a71fd21c040a340e99782136c5df4089811203a209bc13f09e503fe3cc81aa81d312f4250405da0aa414402e80b704ee3d3a02ec0e90b064154828805d209a3e047a7405d81fe04dc82584c3097214dc6fe85630332017495541999bfa04dc82580ff0972130c29b85630572415412084c71fc63e9c0cc825e826f415482881291e9d03fe7a780e920aa41447c08129209a412c07f81058af60f4207fc58101d341548288f4f1f02413409b9055020a09048288f4f04ee02dc094904b01fe131c7d3817d05be14540748a5481ff41548288f4f0252412c000934b01fd041682a90511e9e3e040824137a09e4052082d283209903fe0bc8fe281eb003c96840e1842e042a06cc1b7045d00e607a81230f4a0ba417680390a2a02e4103857704a2035c2be80d9015a03842f092d10c4a13f2070c48509de4c3c18a40d98b8614548c284d50c56041201cc0f501c20bc417482ed0072036406b813701fe067209bc1230aee0bb417880f500721e9434f82e901ae08e42be85830f4a04da11cc3ef073610cc1e282f909f904de0008147026e0e3c0b68150826f1a7c29e82388073048c25b86a505e2086c21581e9026e03d407082ed059a14f401c40d981ea0bb434f80e105d2036413780d70126440407f837e84df1ab40704137824615dc09b419d8d561a7c29e837e826f038406481230126100c07a82f105da04dc0ce81dd0afa2fea09bc0e101920bc41768123188e2ff41f5868520d21a8462480b91875027e355809e81eb0bb417880e10246333c2bb8237094e19fc2be83d705fa0b3407a81370d5a024c06481dd04de344c2c58a9117f909be064840310e21efc1c28bfc83bb148c0af813f085233da09bc13718c211cc62d4137833a307207ac6ad007300e46508c550192024c09f8137045d00e60498bf50192102412583e3045e3d5440f88230b16125c24c888301ea1ec4432935d04de0c0c18084f30072309c0ee845085fb0bb41788123199e0384612831b05fa11cc655431b99ae067463d42fd97f6149462040e185fa0bc409182e901c2333c60840e185e20ba460982fd02460ba418d8b990aee) (ReplayFast.packedGroup 6 0xac3d38045007202620cdc15902de011401c83ff042600540e383ad02be4db42fd8545042a0e2405f80af020506660b7802b0d3e11fc85c4159802a05bc015815883232ccc109418f9c52053e01c814e82df069c00a40f1817e0f9417f83550e2216a43bf88df03fe0a9489882c1084221142224049847a091402493a6813b459404e403781e200da0abc157032200020abc1a514f9053e023810c829b4eb442f41418352087209ed09322864232038d0af00e242b209bc039086d00ee1d683ff007604fc0af90308203107c05c40e9a1aa03a47cc405b80b60402099cbf909b62fea098cf591eb6450c7ae412d834a0052095d0dd21ea19347cf41239e523fb43268fea819f033c7c64037806e433208fc03308ce4cba08ccfa121be193487b4111a45e46ac26b41078066119c0e14101839e431a067c0cf219103fe2ee807c813740fc0be8f8a80fb005c0d587e080b701f402d84771ef101f685f85e91f0500e6183807d013600e4052c1af014903ee79881131e5903de07d80f70bd20a347b540fba1523da409490b081ef3d9413b90aa81d3193487740e3a07a17a481a40cf8c9a17a487240bd812604da03ec0e3017a033c11b809b02aa00e40e281af034a021403e8bc881b3134c8c2848508c2126c9358119004d033e09185cf0f32081c05e8553013605d4091821b02da038c11b815500720bb434f80f7019e069406c80e920ae40da05ec09b0aa602f40d780fb0202026c01c82ed059a03fa080c09b02ea048c2e787990436038c103816d028e036207fc1a505562e341938bc881f7026c09181af0afa0b9c01c8c1705ce00e404d80bd038a30bc267809a817b03ec07b809b02aa00e417682cd01fe0b9c0d282ab017a2e3207fc0390a0e026a07dc0f70aa6048c04d815502ea00e407d80ff0436038c0b68147026608447eb40ff81ee026c01c810081f703dc07d809b007203fc080c1a5179103fe04d83770072048c10d850a81f7026c01c81a5173d03de0d7809a81c715f4091409b8246160c04d812301c6145401c857d018603dc0cc823705ce09ac0a38b130d56139c15f8093201103de01c809b036200e404d8adb01860bb458182cd0d52024c464409b85da026c1738aeb01ee048c2be82db07be030c0d4868505e62b8204dc4f705da07e404d80c281ef048c071851501f603fc17681a901ed03fe9c0815681f70b9c0cc40f78556026c56a40f181e2016c23b8f7e81e33e1c2f490c281db43e42f48f9281d70a340948f8a81c7044409140df9f3a43cc32690da81b704fc87940d985da1a7c06581af019d035623782aa819f00e41768025804a06c2065c0cb030605dc7a440cb86b23f72060cbe1025602c6656812d175502160d281af178101de973810c80e319347b9403b87ba136c1c4402d9e16013455f803b00e2087414e839501e6053c091802d01b23212038c16f01e500ee0f4804d075a00ec1c5801506ce0aec1ee813100ed01360d48014805700ac022403b805603ea00ac0151e1602140588071009a0aac091803b0202097a058c071050203042bd80de807701c4015841d009a0aac00a829f011e02bc01d8286810b005414f8401035e0cd4042857b07650216042829b002a0a7c038802b083a06bc19a804d0556154c23980cf046a03b412f4085802a0a7c038802b083a06bc19a804d055607a41d980cf001208d4064825f03ca05040ee827e809b00540588281010a035402680f700890136026840101620a0406f80db002a035414d80cb053d037e00a8f0a81ab0054785801501620a040268401157e035411a80db84aa097a06ac0b105020134200829d029e0362065c09b046902c6058807180e20112058c015053e0b6412d802b0246107434280c103d202c2060c313002a0a7c07781af066902c600a87a7090242848b890a480e300540d9829e809b005414f804d083a02140158281008a0dd406f818f0535013600a8abf002a0a7c02683750502097c1bc833506e61a1416c834507be048c2c081cd0ed2233446a87eb102e22c40388235010e02fc06680cb19ee04f41d9811f143d021e9de810309ea023c07840718d0a0f7c2c081cd052901363428015053e0b641fe83e1039a005414f81af084500560268039008a14ec3cd829b009a00e402282cd00e208d49cf8014809b021c071804c810f0114182804d810e0dcc21b829b00e208d43d0841d259a237c896913101620a041a483c501aa000c026825f05ee0a0c38381cc816302c42008071046a100c1bb8529066a000c1554087853602c42008071046a021c1d782ff0502021420e839b06924b346ed83c7225a030414380d5008a02bc8a7825e818323943f988e310420ed420180c1002a0b441a781a2810f021c1408071046a036c001822b03a1036e0438281053602c42008071046a0cd402680ff005610741f392cd0eaa100c46f88e111ca1ec441687f306a60a847294087810e0f1414d80b1080201c411a8403010a10741cd8437259a2384896882d01aa000c19a80ff06a6097c0ff81e505ee1cec11f40d587760f14155819b036d021e04383490501021e043804d0056107419a80b101d61002043c071046a000c8ab82ab0502097c1d1842f07e6036a038c07103820a6a038c14d01621004038828105fe041c06a88d90ea6101441e8249119a0a6417084110f36)))) (q (q (ReplayFast.packedGroup 6 0x11401c8031075209140ff830d26be010c001803d076e4db41cb403d82de011401c8031075209140ff830d26be010c9c583bf0822000c01e81eb06c2211446688d70fd61ef467b80bf0566023c0f685810785010e0b7802b07f6082c1d0836305fe0cda01dc01502de011401c802b0076010c186800326be0b7403c80a90b02013201ec16f008a00e401585a911be239489887f3108a00f41c380f119ed01361338c5900ae0e1a021c03b002a05643a985bf008600242c0815b009a0f741ff83ad190a148c202815f108a23343f588390586068a021c15902de0114077849d0b02074a01dc03b0006025201dc01502de011401c8095061a00ea01ac57b006900ee0b7802b01520b2416581bd04cd00d600a80c3068200ec01a8470807705bc015936d065500d60b7802b065616fc1f680c301a200040b78045015e07a40cd83f10072067c21a874b0a3d00c605a803080671d1c0a8403180623c2a004c16f008a00e40218009033500c6019803b00620e5401a89b50cd61d1c3a0858101ca05bc0228039086e15ec01a82b9136a00dc05c80fd05aa169c035403b806a00c41ca803302de011401c810302164d042bd82b90a2e02bc3a3843705aa02e2019c03500620e542bd82b9041a086420a816f008a024432880390cda1cd40b1825902b60b743a3819c80631d1c0b78045006200e492f4031806a00c401d822d015a0174029874700660ae47a9901920be0ab4335864d239a416a019c031015a0174029819b00a2106401a803b046605d40b7802b057200cc7a6902f2076016408f8107208e01c48224053807a0b640a583fe807b0c8c0af83b6806700d405682b900ba00c40198f87007a3e74132813f076d00f60cd8051083200c40794033806a02b40cd80510572017420c803b046600c40ba816f005600cc8578059020e028485c4033806a00ec028820f015a05cc08b819b00ba1064018817502de00ac01e80590066047c083900f00e2404a01ec035015a066c02882b900ba10640188175007a014c15e8072807b10640b7802b023e041c87b807121e500ce18f803302ea05bc27687c50f9246bc419803d05b20e0a02ec035007601440cd80ad006205d40b7804500721d1c15c90931ec605640b78045007200d4116805d006613b43e28119235e01948504119883203ce0b7802b01430c44039c7350f1501c6188818a80cb1a0434291f680a302b401a803b045a00c40ba86510cc205bc0228039186a466416a805100d2019402e801500d60c4c3a382d502de011401c8f632126409c7e0803300e601c43e291af03be1384258403b8062066c01a86510f0a4aec03481e902b605bc0228039005605640268c8507fe0eb4342815f2046105c34f40318e9a02540cd80a1083203cc01d80350142083c0cd816f008a002428b816f008a005401c802b021a06d4018808f02ca03bc0d881018a620e2201dc19b0142106401a80f306b600ea079c035045a05bc0228039015e095c08183b90e6a1d1c3c5403b806a064c97180a1041e066c0b78045001200e428b810b036a00c415e813b0a9a03bc01d40a182de011401a86510072466403280a1020602bc28b40b58e8e05bc0228af5002a02543a3816f008a00e492f81a505bd01c60b7802b074a0fea024c16f005613941698420806b1d3403881b702de011401c8049047a00d43108669016a0a2c13d828903ce0434081863b0a2e1a3c11d81391aae10640cd40b582de011401c802b14be2fc42308677016a118c0cd4071836e05bc0228039009208f401a802b01e601c4145807480e317cc0b7802b0f4e011401c810d02064ca43a4812b00e2040410e86ab042503ce0db816f008a01240799313024d03ce0db816f008a00e401a802b0d3e0b5420b81e9041203cc08684c50e8e02e2079c4c90996070202fc215065a0502024c0950092000c0dc404982de011401c8437006a19fc079403582de011401c8035047a012402f8437023203ce16480f309b104660b7804504ae04b2079c16f005602a402283eb02ce0b2c048801526da01e202fc03502de011401c823d009203cc3a3816f008a00e4157404982de00ac05480450d061a141298257059100d601a816f008a00e402480af257a017c0eb809480bf00d4024816f008a00e405792bd002a017c0d480f280bf00d4024816f008a00e4057810302324af40cf862703ce19a40d38695077a070c37d817123b6017c293889b0b361e320e1c45f0335069e093819b01ae069c26f412782de01140f481c2823305bc0228039015e4af4313802b0f4e1cc439d81e9023202540f38127038701ac78541278c760c3c0b8411982de01140938094809305bc0228039239e1d1c024809503b61cd4785801502de011401c802b095e08541968685028242e483f82af000e09541a583fe815b07a40cd4049806a189c0b78045007214fc23c81fd0092003c056880502de011401c802b036e1d1c3a080df00e204642e3836b02020f7437881b0836f05bc0228039239d00d60b780450072473c01a419986460b4c20340358e8e19840db816f005611fc0228039033241fc8508f9d055e06240d88389190a4d64462837111aa436c458803518121b5a0dbc1b7118a05bc02280390cd2145c085906103831d1c01b41b7812a04b6001812d0001069e38c8d5c833701340cd409982de) (ReplayFast.packedGroup 6 0x17dc011803524d5008e00c80890bee17bc0358039008a028401180a30032028402c803900d6011404485ef0bee008c04c803900d6006402280590142037a011c059014219b43a080a900a21dc402080bb01bd006603480190072016401a805100561d343a08e7f008210dc3b880a100d603ca00cc03500b2014402080690046013408e80a50ee2006404a80bb80d6141434181c4803301ac01c843702da0d740b5843507e20062052c5a50b46029204ac05900d2028404a80de809b025402c8051008201a405080df0072028402680998da603a2026c131009a05f48104095804649ac8d485f9003600ac2964017802e02541364069804601ac01c806500d202ec92f806b00ca201c024809f256616942d18041006a02d404c8296817701ac0328069007210dc1f98202815717fc1118806811f00ac01a85a50b4602d422480d280d301a403f806b0cfe008c290808f09ea02ac03a8041038a14143a985bb08f502ae33f8521011e014403f806b09ea01040e280850a0a1d4c2db847a814b150c10f40698cfe01ac0248019234e0284047806b00a200d40158041014a021407885050b6a136c12684951d360532012c04100d60214078850505de0322011c039084e01bc33f8039084e01bc1e083c900d6016421a9183004602ac06a81a90049008e01580fd0072109c1e083d3032e01ac05d828f032a008c0288041028a3644077806901fe07ec1e483cf006a1cd4699816c81ff1d341e083cf137d03f601c842707820f4c0cb806b01760a3c0ca80a10c4e07cc31880ff04d20144077c42700720164035804101de03f48f540ff80ea050a050c06b007221d497388c5008e132c2f780710112021c2a0842707820f4c05081a081fb03f48498f811ec503f6369806f084d02861478018813301ac01c808d013206943548bbb17ba054c7cd8b9b014206bc5e440f3810a14140e280f109b61a0c85f40f1827e0292077c50f000103960c28f2e81bb3d147a0828d1e8d036681881771fed019606c802d00ca16e402c805100561d2c3a380010e4a03e407b9017031205fc7a240d980b2019401c85b90cf603643a380f881b3053c8b040d182ba0882067cd63081e44aa064c4db2181000e07f800280fb01f400140c3a4a2000a05fc0d9000502f61718002816b063400140afa30a000a056d1e3000502a67dc8002809f013c00140a78a92000a050c35f0005027e151800281331f2c001409784a2000a04ac1ab0005024e0df8002802f005c0014091812e000a046c4b70005022e2e68002810f176400140798ae2000a03ac57f000501ce2bc800280e31704001406d8b9e000a035c515000501963cf800280bf1e64001405d8bbe000a02cc5dd0005015e2ed800280a7170c00140518b06000a026c66102623e0409490888093037403f85b8808b19d40454041800615dc00180010a2a00e408680af021602fc04980e10092010402890e10002014c0268045019e1aa4061404580060c449c08044809b000c02691e280a7112c266829121c6216c364918709e5012600180010a2a00e40708052808309cc13886d30d9a000c04980010a2a170c01c804900a2438c87290e9037e030c05386731d5e035c8b29167233a12148738299008202bc388870f20ee042410280bf092e0cba029c0030126000428a8039211e014609f8048809b1d1c128404980521442022c0030b86192c22040438f4a000a01ec03d00863e3c1468f96808704a42f490fc807b434c7be8277219500ee0d6808c806b15dc001403182aa114a016c16906e2055a015c57d0005005632a8009a34e00e40924003802a0694018816f008a00e401580350076000c016857b001202541d88074801305640b78045001203bc1b3819111be44c42aa84a4801305bc0228031007200240ec809880070e5400a803102de011401c802b012215ec1868003007a082c0f781eb065a099c0ed8246807b05bc0228003012200ac01e84e500920c9c210403d8b7e05bc022803924de0f6c001830d012200f42228685062d00f60e586ab259a0edc47187bb019202f201dc035002a05bc01580450656030c2df8f0b081e02441c784390396147c2384035806a00ec06180290ef6066a01dc015006205bc022803900760ea4122824703fe076c01e8043061a000c02680510332014c16981eb08e60eda029c44526da07ba028c04d00a2089c222840703de0cdc1da864080a30cb419181eb013e0eda026c16f00560fec10583a10092027c2104043807a05bc022803900760ea4018824703b601ac0ec815900be005201ec03b002a00f4021815902de011402680ef06ce0eb4028805302de011415980bf19ee160411487ec80a705bc022808f015e0402028c03d075a0d9c0b78045190a211446688d70fd61ef467b80bf0566023c0f684a4809b00ec00a803d008605640d4803d02de011401c803103b20134029825d080a16fc1f6819b08320ea4122820f048e076c0ff83ad190a211434288cd11aa235c3f5882b102e1ef467b80bf0566023c13a833d04920ed409082c706ae064c50f806d0e1a04743e7404d82de011401c803103b200f41d481a9075a32144228685119a23543f58817116233dc05f8086808700540d483fe807b05bc022803900620ea412281ff061a000c9af938b07b6010c2df803d06464c841fb403d82de)) (q (ReplayFast.packedGroup 6 0xe4015807700a6024c0a7930f0036063c04e400980060342002c0350056003c0108015001200140098024802b005c0074013808604dc0288035005200460aa843a801f010c00280370086002402880350052003c9718180801f00ac8bb8009000a014401a802900264cfc0a3921b07de211a004c051000a010c01a802b012e10dc0168039028e003c029816d07ae471c1f88261017e00bc26a4005800a010c21b82e50045001601a801100a205b4158803307820eec1de802b005a051c02b8087005200141b48735049e109c063801d0972029a002c03307e20044016803500a20ac40fa8003008610dc17a826102da0fcc21d802b028e413c014836525f2086489f816b021e00643a08e290b3e001400a81230a36062479180091e6a3cb47908f391e561b7c31f867104f2020400f4019802200d4028816d06ca00ac01681470086413c00c802880670044021803500a2471c0b6402380a20044015802d028e00d4021904f086e00a40199245046200663a78019003a06140c1802305f500ce021843705d60144008802b005a051c01a8029056205b41eb80cf0e6a090c8bb8d9d003a001400ac2c50d0a0052016c043006a0144327816c8023010c0288035005200ac016841108660fbc008402d80a200d4014802b005a10ac008402d806a000c028802901ae00ec154401d81a6413c09181891e623cac8a18f2c802b02c4189812f0181004e00a801280330ac40b6836511361d3a00ac015086205e40c3847720510056009801d086205ec7a381131e85004e00a80131ffe11dc802400d8e960032007c001005a003c00c402f856202f2009c015002609dc7fe4027a09e03e2012c0dd01c604a413b9032804703147b2400d804a003401184771f31009687f90e91f023e42011c113001900767b48f6702263daa00dc003029e4b4200cc0e51ed1003e0c181891fdd002608a81851e6d001600780050012016c015904900a638a4023880b00ba1d1c007c009000a003c7c18f8b02263e4a007c00f04ee11dc875400fa1f23e048714009800a0164001803501b610ea003c00b00ae021c9a5804b0a9612e42a884270be2001c08d80730a59001e0258e38800b005c002800700123e4c02c8533006a4192004d04f0252015c001844b0a324b5c0338110800f005c00280eb01d900160078019004e006c0198025250641ec0028023209e153c820800706a20074404880d235e499400485530116157c03c89d7097e45dc8058fb720da4aac017860b0bda078c8d38313029100262a78007250641ec8279041003a203c1b78005001243e401082170a963f3480580e708d1009601280338032433c00bc0351cfd003e00c800f219e39fc9648016801f1094027800f234e17b403c8458804f3bb4754862500c1005e0398017000100963128e7f100a003c03c92d08033006400dcf79006a009200cc2770032006c0138425000a0024010854b200e05e4827903e804f006c13b80050ace009c004809a804f4d2c065401b84ee001400d8009004600942a980790aca159c8bb8007207e02dc73b928300aa184c83c8351003a202440691af24ca078c4eb81610626401c0878338804b00ac010d1a9004249aa011c07300ea020c8d480218bda03d200dc00100ea0412004c057010e12e400484270abe46a4935801b1bf1006613b90c700b2436a00bd03702fa3de200ac0fb1e5d004e7c081131e5d003687782771f0d002603880870a82109a001c02b00a2006401c801318a200340048003007e01ac00c803902060cc402c8735006a005405a401380060104004806b003200e400981030662018c0068057010e01643a68735084e023c00ac01722cd004e01980088007004c0358049000600540138675001200e433f806f00ae021c028874d0082023c213401580d602aa009c059002a004c01c806b0006116405c4015802601ac0018459002a1b240954015802601ac001845901bd004e004801900724ca4081400980720084004802300b20054009402380120084035800308b2016401180991f26433c32690ea804701640108039213500260358049001201ac001845900ca04d2010c06b0006116401c802100ca01240128009027a1b34011402580d6212403f807a8043008402c80150269008601c802500b20082012c03900b2445436690a08027008488740038072000c8b28059002600842f68025221e06ec0048134804b00e4001916500b2004c01085ed004a1b3485081bb001204f2012c0390006459402c8013004217b488a81bb0012008e86e914321e9008601086c50da64292010d1110d92426a009c059003200e431086230bc619ac06180130c42016433580390032178c313862500d641c486d8fbb2142098c099401380d614f2008c14701a5000e001805f00fa153c048808d00d607a402883430e720104012905701a5000e01c87e10006033400c81028007214400c803900221f842f7806b00b2000c04f803500a20d0c02285a10942008c0108145002501162f8875b003200e4006885100061f840288343006a016404f8011016a004e020806b010a141407884db01b10046036875b003201ac01c845b0022003c82c800d0026015c2d5401380d6116c00985f103d214b200ac0190029002600c80088047021c02b8011001e128400684268033021c02b80190112) (q (ReplayFast.packedGroup 3 0x2bc1428e5b2351002e01480d08013000c002874d004d001e00180050e9a0032001c003006a46a40158051000a3144827874b001205440144003800e004c0158051000a000c01a800f00160344014874b02a1004e002874b0e9a04d2007c005006a01440688029071e05b46c84007800a1d2c3a68051026a179c0034005801e00140288008801f00d40098e7f0e8e003c01b4013801e03e48278025002600d40078051002a001401280f9057203dc8cf803d06da0d3452e81b3165900560078051004e0104012801382fe03da007c00500a20024007400b8016015c04382b125a2116c2f884b90165003e028800501a2) (ReplayFast.packedGroup 2 0x200d40158021000d000600180050e9a00d407c800101c200d4028800b000a1d340018009004a00d40084001800a000c3a680f9001200940008039006a00143a58051005646a4006839b02920542006c03500610006002874d000600e401a80f90e96025c0288001015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33888 : (runProg 6 (evenMask 217) (s33888,get4 s33888 0) p33888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h68 h78 h79 h80 h100 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7260,(R u1 Z3 1)⟩,⟨Z954,Z4496,Z954,Z954⟩,⟨(R u29 Z1557 29),(R Z5325 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6358,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R Z7629 u64 64),(R u1 Z195 1)⟩,⟨Z1134,(R Z4762 u78 78),Z1134,Z1134⟩,⟨Z1822,Z5502,Z1822,Z1822⟩,⟨(R u56 Z2745 56),Z6504,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z395,Z4002,Z7808,Z395⟩,⟨(R u29 Z1260 29),Z4954,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5980 u68 68),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2984 124),Z6678,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z573,(R Z4172 u78 78),Z573,Z573⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5096 u78 78),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6146,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6848 u68 68),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7337,(R u65 Z28 65)⟩,⟨Z984,(R Z4556 u100 100),Z984,Z984⟩,⟨(R Z1628 u64 64),(R (R Z5353 u20 20) u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6400 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z269,Z3774,(R Z7681 u64 64),Z269⟩,⟨Z1160,Z4806,Z1160,Z1160⟩,⟨(R Z1920 u103 103),Z5592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z6540,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4052 u78 78),Z459,Z459⟩,⟨Z1322,Z4980,Z1322,Z1322⟩,⟨Z2083,(R Z6016 u68 68),Z2083,Z2083⟩,⟨(R u124 Z3034 124),(R Z6714 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),(R Z4290 u20 20),(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u124 Z1455 124),(R (R Z5117 u78 78) u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3303 124),(R (R Z6882 u64 64) u68 68),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7383,(R u1 Z45 1)⟩,⟨(R Z1038 u68 68),Z4691,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5397 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6438,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3855,Z7737,(R u15 Z308 15)⟩,⟨Z1195,(R Z4859 u100 100),Z1195,Z1195⟩,⟨Z1960,(R Z5712 u100 100),Z1960,Z1960⟩,⟨(R (R Z2838 u103 103) u120 120),Z6580,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,⟨Z1358,(R Z5016 u100 100),Z1358,Z1358⟩,⟨(R u108 Z2164 108),Z6054,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6769 u68 68),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4350,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1487 93),(R Z5141 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R Z6230 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R Z7117 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7540,(R u1 Z104 1)⟩,⟨Z1101,(R Z4741 u100 100),Z1101,Z1101⟩,⟨Z1763,Z5442,Z1763,Z1763⟩,⟨Z2628,Z6472,Z2628,Z2628⟩⟩,⟨⟨Z356,Z3883,Z7770,Z356⟩,⟨Z1229,(R Z4914 u78 78),Z1229,Z1229⟩,⟨(R u39 Z1984 39),Z5868,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2916,Z6618,Z2916,Z2916⟩⟩,⟨⟨Z536,(R Z4143 u78 78),Z536,Z536⟩,⟨Z1395,(R (R Z5076 u20 20) u78 78),Z1395,Z1395⟩,⟨(R u108 Z2219 108),(R Z6098 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3158,(R Z6825 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R Z906 u20 20),Z4418,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1504 29),(R Z5176 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z6272,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3430,(R Z7187 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7268,(R u1 Z14 1)⟩,⟨(R Z960 u20 20),(R Z4514 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5330 u20 20) u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2521 113),Z6366,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,Z7643,(R u65 Z227 65)⟩,⟨Z1139,(R Z4784 u20 20),Z1139,Z1139⟩,⟨Z1830,Z5523,Z1830,Z1830⟩,⟨Z2754,Z6516,Z2754,Z2754⟩⟩,⟨⟨(R Z403 u80 80),(R Z4010 u100 100),(R Z7814 u64 64),(R Z403 u80 80)⟩,⟨(R u93 Z1287 93),Z4961,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),(R Z5988 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2990,Z6684,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z582 16),(R Z4186 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1443 124),(R Z5102 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),Z6156,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3258,(R Z6857 u68 68),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7344,(R u65 Z32 65)⟩,⟨Z1016,(R Z4583 u100 100),Z1016,Z1016⟩,⟨Z1645,(R Z5358 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3800,Z7689,Z277⟩,⟨Z1170,(R Z4816 u100 100),Z1170,Z1170⟩,⟨Z1939,Z5618,Z1939,Z1939⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6552,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z469,Z4066,Z469,Z469⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z6024 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3079 124),(R Z6753 u68 68),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4310 u20 20),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u124 Z1459 124),(R Z5122 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2326 109),Z6200,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6951,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7493,(R u65 Z69 65)⟩,⟨Z1042,Z4706,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5407 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6446 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3866,Z7744,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1199,Z4884,Z1199,Z1199⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R u56 Z2844 56),Z6588,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,⟨Z1368,Z5027,Z1368,Z1368⟩,⟨(R u108 Z2176 108),Z6064,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3096 124),(R Z6774 u68 68),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z803 16),Z4364,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1491 93),(R Z5147 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3355,Z7148,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7544,(R u65 Z128 65)⟩,⟨Z1112,Z4746,Z1112,Z1112⟩,⟨(R u39 Z1772 39),Z5459,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u124 Z2663 124),Z6480,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 Z364 16),Z3974,(R Z7775 u64 64),(R u16 Z364 16)⟩,⟨Z1235,(R Z4920 u78 78),Z1235,Z1235⟩,⟨(R u39 Z1993 39),Z5947,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2942,(R Z6628 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u79 79),(R Z4148 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1408,(R (R Z5081 u20 20) u78 78),Z1408,Z1408⟩,⟨(R u108 Z2225 108),Z6114,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3182 u64 64),(R Z6831 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z922,Z4450,Z922,Z922⟩,⟨(R u29 Z1508 29),(R Z5182 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6280,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,(R Z7237 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7289 u64 64),(R u65 Z20 65)⟩,⟨Z969,Z4534,Z969,Z969⟩,⟨(R u93 Z1581 93),(R Z5338 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6378,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z249,Z3756,Z7654,Z249⟩,⟨Z1144,(R Z4790 u20 20),Z1144,Z1144⟩,⟨(R Z1839 u44 44),Z5537,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2777,Z6524,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),Z4030,(R Z7839 u64 64),(R u1 Z408 1)⟩,⟨Z1304,Z4967,Z1304,Z1304⟩,⟨(R u56 Z2049 56),(R Z5996 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z607 108),(R Z4258 u20 20),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1447,(R Z5106 u78 78),Z1447,Z1447⟩,⟨(R u109 Z2314 109),Z6170,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R (R Z6862 u64 64) u68 68),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,Z7353,(R u1 Z37 1)⟩,⟨Z1022,Z4602,Z1022,Z1022⟩,⟨Z1654,(R Z5368 u20 20),Z1654,Z1654⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3829,Z7706,Z292⟩,⟨Z1175,Z4824,Z1175,Z1175⟩,⟨Z1946,Z5646,Z1946,Z1946⟩,⟨(R u39 Z2803 39),Z6560,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z478,Z4075,Z478,Z478⟩,⟨Z1347,Z5000,Z1347,Z1347⟩,⟨Z2144,Z6032,Z2144,Z2144⟩,⟨(R u124 Z3083 124),(R Z6758 u68 68),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4322,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1470 29),(R (R Z5128 u78 78) u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z6212,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,Z7011,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7506,Z88⟩,⟨(R u93 Z1076 93),Z4731,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z5419,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6452,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3875,Z7755,(R (R Z348 u79 79) u103 103)⟩,⟨Z1204,(R (R Z4905 u20 20) u78 78),Z1204,Z1204⟩,⟨Z1972,(R Z5782 u100 100),Z1972,Z1972⟩,⟨(R u56 Z2852 56),Z6596,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4128 u20 20) u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1380,Z5042,Z1380,Z1380⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨Z3105,(R Z6798 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R (R Z5155 u78 78) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6252,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3688,(R Z7560 u64 64),Z159⟩,⟨Z1118,(R Z4753 u78 78),Z1118,Z1118⟩,⟨Z1789,Z5474,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z6488,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z368 16),(R Z3980 u78 78),Z7789,(R u16 Z368 16)⟩,⟨Z1244,(R Z4940 u20 20),Z1244,Z1244⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5960 u68 68),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R Z563 u79 79),(R Z4156 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1412,(R (R Z5087 u20 20) u78 78),Z1412,Z1412⟩,⟨(R u108 Z2269 108),Z6124,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3205,(R Z6836 u68 68),Z3205,Z3205⟩⟩,⟨⟨Z926,Z4463,Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5313 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7243,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R Z7319 u64 64),(R u65 Z24 65)⟩,⟨Z979,Z4547,Z979,Z979⟩,⟨(R u93 Z1594 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6390,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z262,Z3763,Z7663,Z262⟩,⟨Z1148,Z4801,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5579,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2781 u120 120),Z6534,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R Z7848 u64 64),(R u65 Z440 65)⟩,⟨Z1315,Z4974,Z1315,Z1315⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z6008 u68 68),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3029 124),(R Z6700 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4266 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1451,(R Z5113 u78 78),Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6182,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3296 124),(R (R Z6873 u64 64) u68 68),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z7364,(R u1 Z41 1)⟩,⟨Z1030,Z4654,Z1030,Z1030⟩,⟨(R Z1658 u80 80),(R (R Z5381 u20 20) u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3843,(R Z7726 u64 64),(R Z297 u78 78)⟩,⟨Z1182,Z4831,Z1182,Z1182⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6568 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z488,(R Z4082 u100 100),Z488,Z488⟩,⟨Z1354,Z5006,Z1354,Z1354⟩,⟨(R Z2157 u44 44),Z6040,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6762 u68 68),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4332 u100 100),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5136 u78 78),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2336 45),Z6220,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7029,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7523,(R u1 Z92 1)⟩,⟨Z1091,Z4737,Z1091,Z1091⟩,⟨(R Z1759 u100 100),Z5434,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2615 113),Z6460,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3879,Z7761,(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1216 56),(R Z4909 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨(R (R u56 Z2864 56) u64 64),Z6608,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4134 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1388,Z5056,Z1388,Z1388⟩,⟨(R (R Z2210 u44 44) u47 47),Z6090,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6819 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5160 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2466 108),Z6260,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3417,Z7179,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3712,Z7607,(R Z165 u20 20)⟩,⟨Z1127,(R Z4757 u78 78),Z1127,Z1127⟩,⟨(R Z1815 u100 100),Z5489,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2719 113),Z6496,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z3992,Z7803,Z372⟩,⟨(R Z1252 u120 120),(R Z4947 u20 20),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z2032 39),(R Z5968 u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2976 124),Z6668,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z567,(R Z4167 u78 78),Z567,Z567⟩,⟨Z1419,(R Z5091 u78 78),Z1419,Z1419⟩,⟨(R u108 Z2275 108),Z6132,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3209,(R Z6843 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z932,(R Z4476 u100 100),Z932,Z932⟩,⟨(R u93 Z1535 93),(R Z5318 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3472,Z7249,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7264 u64 64),(R u1 Z5 1)⟩,⟨(R Z957 u20 20),Z4506,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5327 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6360,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,Z7638,(R u1 Z206 1)⟩,⟨Z1135,(R Z4763 u78 78),Z1135,Z1135⟩,⟨Z1824,Z5508,Z1824,Z1824⟩,⟨(R u56 Z2748 56),Z6510,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4006,Z7809,(R (R Z400 u68 68) u80 80)⟩,⟨(R u29 Z1261 29),Z4955,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2037 39),(R Z5982 u68 68),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2985 124),Z6680,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4182 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5097 u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6148,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z3237 u47 47),(R Z6851 u68 68),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z7338,(R u65 Z29 65)⟩,⟨Z985,(R Z4562 u100 100),Z985,Z985⟩,⟨Z1637,(R Z5354 u20 20),Z1637,Z1637⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3793,Z7682,Z270⟩,⟨Z1165,Z4808,Z1165,Z1165⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨(R Z2786 u120 120),Z6546,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z460,(R Z4058 u20 20),Z460,Z460⟩,⟨Z1323,(R Z4981 u100 100),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z6018 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3035 124),(R Z6731 u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4294 u20 20),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1456,(R Z5118 u78 78),Z1456,Z1456⟩,⟨(R u109 Z2323 109),Z6194,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3306,Z6907,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7390,(R u65 Z66 65)⟩,⟨(R Z1039 u68 68),Z4702,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5398 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3856,(R Z7740 u64 64),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1196,(R Z4863 u100 100),Z1196,Z1196⟩,⟨Z1961,Z5720,Z1961,Z1961⟩,⟨(R Z2839 u103 103),Z6582,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z506 u78 78),Z4103,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1359,Z5022,Z1359,Z1359⟩,⟨(R u108 Z2165 108),Z6056,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3093 124),(R Z6770 u68 68),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4351,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1488 93),(R Z5142 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),(R Z6232 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,Z7137,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,Z7541,(R u65 Z125 65)⟩,⟨Z1107,Z4742,Z1107,Z1107⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨(R u56 Z2634 56),Z6474,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u16 Z358 16),Z3884,Z7771,(R u16 Z358 16)⟩,⟨Z1230,(R Z4915 u78 78),Z1230,Z1230⟩,⟨(R u39 Z1987 39),Z5879,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),Z6620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R Z4144 u78 78),Z541,Z541⟩,⟨Z1396,(R (R Z5077 u20 20) u78 78),Z1396,Z1396⟩,⟨(R u108 Z2220 108),Z6102,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3179 u64 64),(R (R Z6828 u64 64) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4420,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),(R Z5177 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6274,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3452,Z7203,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,Z7278,(R u1 Z16 1)⟩,⟨Z962,(R Z4515 u100 100),Z962,Z962⟩,⟨(R u29 Z1568 29),(R Z5333 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6368,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3738,Z7646,(R u65 Z233 65)⟩,⟨Z1140,(R Z4785 u20 20),Z1140,Z1140⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2768,Z6518,Z2768,Z2768⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R Z4012 u100 100),(R Z7816 u64 64),(R (R Z404 u68 68) u80 80)⟩,⟨(R u93 Z1292 93),Z4964,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2044 56),(R Z5990 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,(R Z6686 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z594,(R Z4187 u78 78),Z594,Z594⟩,⟨Z1444,(R Z5103 u78 78),Z1444,Z1444⟩,⟨(R u45 Z2309 45),Z6162,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3259,(R Z6858 u68 68),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z7345,(R u65 Z34 65)⟩,⟨Z1017,(R Z4587 u100 100),Z1017,Z1017⟩,⟨Z1647,(R Z5361 u20 20),Z1647,Z1647⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3823,Z7691,Z285⟩,⟨Z1171,Z4817,Z1171,Z1171⟩,⟨Z1940,Z5632,Z1940,Z1940⟩,⟨(R u56 Z2796 56),Z6554,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z471,Z4070,Z471,Z471⟩,⟨Z1335,Z4989,Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3080 124),(R Z6754 u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4314,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1460,(R Z5125 u78 78),Z1460,Z1460⟩,⟨(R u109 Z2328 109),Z6202,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7502,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4707,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,(R Z5410 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z6448 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z3868,Z7746,Z329⟩,⟨Z1200,Z4889,Z1200,Z1200⟩,⟨Z1968,Z5746,Z1968,Z1968⟩,⟨(R u56 Z2846 56),Z6590,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4118,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1369,Z5028,Z1369,Z1369⟩,⟨(R u108 Z2177 108),Z6066,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z6775 u68 68),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4366,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),(R (R Z5148 u78 78) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6246,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,(R Z7151 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R Z7545 u64 64),(R u65 Z129 65)⟩,⟨Z1114,Z4749,Z1114,Z1114⟩,⟨Z1774,(R Z5464 u100 100),Z1774,Z1774⟩,⟨(R u124 Z2669 124),Z6482,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z365,Z3976,Z7782,Z365⟩,⟨Z1238,(R Z4937 u20 20),Z1238,Z1238⟩,⟨(R u39 Z1996 39),(R Z5954 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4150 u78 78) u100 100),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1409,(R (R Z5082 u20 20) u78 78),Z1409,Z1409⟩,⟨Z2231,Z6118,Z2231,Z2231⟩,⟨Z3183,(R Z6833 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z923,Z4451,Z923,Z923⟩,⟨(R u29 Z1509 29),(R Z5185 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6282,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7238,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7291 u64 64),(R u65 Z21 65)⟩,⟨Z970,Z4535,Z970,Z970⟩,⟨(R u93 Z1583 93),(R Z5339 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6380,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z255,Z3758,(R Z7659 u64 64),Z255⟩,⟨Z1145,(R Z4794 u20 20),Z1145,Z1145⟩,⟨(R Z1840 u44 44),(R Z5546 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2778,Z6528,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z415 1),Z4031,Z7844,(R u1 Z415 1)⟩,⟨Z1307,Z4968,Z1307,Z1307⟩,⟨(R u56 Z2050 56),(R Z5998 u68 68),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3021 u60 60),Z6694,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4261 u20 20),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1448 124),(R Z5108 u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2315 109),Z6172,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3291 124),(R Z6869 u68 68),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,Z7354,(R u1 Z38 1)⟩,⟨Z1024,Z4604,Z1024,Z1024⟩,⟨(R Z1655 u80 80),(R (R Z5373 u20 20) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,Z7707,(R Z294 u78 78)⟩,⟨Z1179,Z4825,Z1179,Z1179⟩,⟨Z1947,Z5658,Z1947,Z1947⟩,⟨(R u39 Z2807 39),Z6562,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z482,Z4078,Z482,Z482⟩,⟨Z1348,(R Z5002 u100 100),Z1348,Z1348⟩,⟨Z2146,Z6034,Z2146,Z2146⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z6759 u68 68),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4326,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1474 29),(R Z5129 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,Z7012,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,Z7507,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R Z4733 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z5426,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6454,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3876,Z7757,(R Z349 u103 103)⟩,⟨(R u56 Z1205 56),(R Z4906 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1973,Z5809,Z1973,Z1973⟩,⟨(R u56 Z2853 56),(R Z6598 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4130 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,Z5045,Z1381,Z1381⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6805 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4382 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5156 u78 78) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6254,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3376,(R Z7166 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3707,Z7567,(R Z162 u20 20)⟩,⟨Z1119,(R Z4754 u78 78),Z1119,Z1119⟩,⟨(R (R Z1812 u100 100) u103 103),Z5476,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R Z6490 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,(R Z3986 u20 20),(R Z7790 u64 64),Z369⟩,⟨(R Z1249 u120 120),(R Z4941 u20 20),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5962 u68 68),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2970 u60 60),Z6662,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4162 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,(R Z5088 u78 78),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6126,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3206,(R (R Z6838 u64 64) u68 68),Z3206,Z3206⟩⟩,⟨⟨Z927,Z4466,Z927,Z927⟩,⟨(R u93 Z1530 93),(R Z5314 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),(R Z6290 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7245,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,Z7320,(R u65 Z25 65)⟩,⟨Z980,Z4550,Z980,Z980⟩,⟨Z1606,(R Z5345 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6392,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3765,(R Z7677 u64 64),Z263⟩,⟨Z1154,Z4802,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z6535,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z4977,Z1316,Z1316⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6010 u68 68),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),Z6704,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z688,(R Z4270 u20 20),Z688,Z688⟩,⟨(R u124 Z1452 124),(R Z5114 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6184,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3297 124),(R Z6876 u68 68),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7369 u64 64),(R u1 Z42 1)⟩,⟨Z1033,Z4655,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5384 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3845,(R Z7729 u64 64),(R Z298 u78 78)⟩,⟨Z1184,Z4833,Z1184,Z1184⟩,⟨Z1953,Z5696,Z1953,Z1953⟩,⟨(R Z2835 u120 120),Z6570,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z489,Z4088,Z489,Z489⟩,⟨Z1355,Z5007,Z1355,Z1355⟩,⟨(R Z2158 u44 44),Z6046,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3089 124),(R (R Z6763 u64 64) u68 68),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4334,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1484 93),(R Z5137 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6222,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,(R Z7030 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R Z7530 u64 64),(R u1 Z100 1)⟩,⟨Z1095,Z4738,Z1095,Z1095⟩,⟨(R Z1760 u100 100),Z5437,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2616 113),Z6462,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3880,(R Z7762 u64 64),Z353⟩,⟨(R u56 Z1217 56),(R Z4910 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z1978 39),Z5846,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6610,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4136 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1391,(R (R Z5073 u20 20) u78 78),Z1391,Z1391⟩,⟨(R (R Z2211 u44 44) u47 47),Z6092,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6820 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z883,Z4403,Z883,Z883⟩,⟨Z1500,(R Z5163 u78 78),Z1500,Z1500⟩,⟨(R u108 Z2472 108),Z6262,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3420,Z7180,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3716,Z7618,(R Z166 u20 20)⟩,⟨Z1128,(R (R Z4758 u78 78) u100 100),Z1128,Z1128⟩,⟨(R Z1817 u103 103),Z5493,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6498,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,Z3994,Z7804,Z382⟩,⟨(R Z1253 u120 120),(R Z4950 u20 20),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5974 u68 68),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2978,(R Z6672 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z568,(R Z4168 u78 78),Z568,Z568⟩,⟨(R Z1434 u20 20),(R (R Z5092 u78 78) u100 100),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6134,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3211,(R Z6844 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z933,Z4492,Z933,Z933⟩,⟨Z1553,(R Z5320 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7251,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7266,(R u1 Z8 1)⟩,⟨(R Z958 u20 20),Z4510,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5328 u20 20),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7641,(R u65 Z221 65)⟩,⟨Z1137,(R Z4766 u78 78),Z1137,Z1137⟩,⟨Z1825,Z5514,Z1825,Z1825⟩,⟨(R u56 Z2749 56),Z6512,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4007,Z7810,(R (R Z401 u68 68) u80 80)⟩,⟨(R u93 Z1281 93),Z4957,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5984 u68 68),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2987 124),Z6682,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4183 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,(R Z5100 u78 78),Z1440,Z1440⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6150,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3242,(R Z6852 u68 68),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z7341,(R u65 Z30 65)⟩,⟨Z986,(R Z4567 u100 100),Z986,Z986⟩,⟨Z1641,(R Z5356 u20 20),Z1641,Z1641⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z273,Z3794,(R Z7684 u64 64),Z273⟩,⟨Z1167,Z4814,Z1167,Z1167⟩,⟨Z1928,Z5603,Z1928,Z1928⟩,⟨Z2787,Z6548,Z2787,Z2787⟩⟩,⟨⟨Z465,(R Z4060 u20 20),Z465,Z465⟩,⟨Z1327,Z4982,Z1327,Z1327⟩,⟨(R u45 Z2095 45),(R Z6020 u68 68),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3038,(R Z6748 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4296 u20 20),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u124 Z1457 124),(R Z5120 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2324 109),Z6196,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3309 124),Z6908,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z7391 u64 64),(R u65 Z67 65)⟩,⟨(R Z1040 u68 68),Z4703,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5403 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z6442,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3857,Z7742,(R u39 Z310 39)⟩,⟨Z1197,(R Z4867 u100 100),Z1197,Z1197⟩,⟨Z1962,Z5733,Z1962,Z1962⟩,⟨(R u56 Z2841 56),Z6584,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4104,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨(R u108 Z2173 108),Z6060,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z6771 u68 68),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u16 Z795 16),Z4352,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1489 93),(R Z5143 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,(R Z7144 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,Z7542,(R u65 Z126 65)⟩,⟨Z1108,Z4744,Z1108,Z1108⟩,⟨(R u39 Z1770 39),Z5449,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2640 56),Z6476,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z359,Z3885,Z7772,Z359⟩,⟨Z1232,(R Z4916 u78 78),Z1232,Z1232⟩,⟨(R u39 Z1989 39),Z5935,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2927 113),Z6622,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,(R Z4146 u78 78),Z542,Z542⟩,⟨Z1406,(R (R (R Z5078 u20 20) u78 78) u100 100),Z1406,Z1406⟩,⟨(R u108 Z2223 108),Z6104,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3180 u64 64),(R Z6829 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z920,Z4427,Z920,Z920⟩,⟨(R u29 Z1506 29),(R Z5178 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z6276,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3455,Z7207,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7285,(R u1 Z18 1)⟩,⟨Z967,(R Z4516 u100 100),Z967,Z967⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5334 u20 20),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2523 49),Z6370,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3739,(R Z7651 u64 64),Z244⟩,⟨Z1142,(R Z4787 u20 20),Z1142,Z1142⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4016,Z7835,(R (R Z405 u68 68) u80 80)⟩,⟨(R u93 Z1293 93),Z4965,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2046 56),(R Z5992 u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2999,(R Z6688 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u108 Z595 108),(R Z4188 u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1445,(R Z5104 u78 78),Z1445,Z1445⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6166 u64 64),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3260,(R Z6859 u68 68),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7349,Z35⟩,⟨Z1019,(R Z4588 u100 100),Z1019,Z1019⟩,⟨Z1650,(R Z5362 u20 20),Z1650,Z1650⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3826,(R Z7696 u64 64),Z286⟩,⟨Z1172,Z4819,Z1172,Z1172⟩,⟨Z1943,Z5636,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6556,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z472,Z4071,Z472,Z472⟩,⟨Z1342,Z4991,Z1342,Z1342⟩,⟨Z2133,(R (R Z6028 u64 64) u68 68),Z2133,Z2133⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6755 u68 68),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4316,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1468 29),(R Z5126 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6204,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z6977,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,Z7503,(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z4708,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1723,(R Z5411 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6450,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3873,(R Z7747 u64 64),Z332⟩,⟨Z1201,Z4896,Z1201,Z1201⟩,⟨Z1969,(R Z5756 u100 100),Z1969,Z1969⟩,⟨(R u56 Z2847 56),Z6592,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4119,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1370,Z5036,Z1370,Z1370⟩,⟨(R u108 Z2178 108),Z6070,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6778 u64 64) u68 68),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4370,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5150 u78 78) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6248,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,Z7158,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7552,(R u65 Z130 65)⟩,⟨Z1116,Z4750,Z1116,Z1116⟩,⟨(R u39 Z1782 39),(R Z5466 u100 100),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6484,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z366,(R Z3978 u78 78),Z7783,Z366⟩,⟨Z1239,(R Z4938 u20 20),Z1239,Z1239⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5956 u68 68),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2952,Z6656,Z2952,Z2952⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4151 u78 78) u100 100),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1410,(R (R Z5083 u20 20) u78 78),Z1410,Z1410⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3195,(R Z6834 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z924,Z4452,Z924,Z924⟩,⟨(R u29 Z1510 29),(R Z5186 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7239,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7308,(R u65 Z22 65)⟩,⟨Z971,Z4536,Z971,Z971⟩,⟨(R u93 Z1590 93),(R Z5340 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6382,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z256,Z3759,Z7661,Z256⟩,⟨Z1146,Z4799,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5550 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2779,(R Z6530 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z429 u13 13),Z4032,(R Z7845 u64 64),(R Z429 u13 13)⟩,⟨Z1309,Z4972,Z1309,Z1309⟩,⟨Z2071,(R Z6000 u68 68),Z2071,Z2071⟩,⟨(R Z3023 u60 60),Z6696,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4262 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1449 124),(R Z5109 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6178,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3293,(R Z6870 u68 68),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7356,(R u1 Z39 1)⟩,⟨Z1026,Z4616,Z1026,Z1026⟩,⟨(R Z1656 u80 80),(R (R Z5376 u20 20) u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z3837,(R Z7711 u64 64),(R Z295 u78 78)⟩,⟨Z1180,Z4826,Z1180,Z1180⟩,⟨Z1948,(R Z5666 u100 100),Z1948,Z1948⟩,⟨Z2828,Z6564,Z2828,Z2828⟩⟩,⟨⟨Z483,Z4079,Z483,Z483⟩,⟨Z1351,Z5003,Z1351,Z1351⟩,⟨Z2155,Z6036,Z2155,Z2155⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z6760 u68 68),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4328,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1477 29),(R Z5131 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,(R Z7015 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R Z7511 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4735 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z5431,Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6456,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3877,(R Z7758 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨(R u56 Z1210 56),(R Z4907 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1974,Z5816,Z1974,Z1974⟩,⟨(R u56 Z2859 56),(R Z6600 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4131 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1383,Z5049,Z1383,Z1383⟩,⟨Z2204,Z6084,Z2204,Z2204⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6809 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4384 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5158 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6256,Z2435,Z2435⟩,⟨Z3410,(R Z7169 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z163,Z3708,Z7576,Z163⟩,⟨Z1120,(R Z4755 u78 78),Z1120,Z1120⟩,⟨(R (R Z1813 u100 100) u103 103),Z5479,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),(R Z6492 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3990,(R Z7793 u64 64),(R u16 Z370 16)⟩,⟨(R Z1250 u120 120),(R (R Z4942 u20 20) u100 100),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2030,(R Z5964 u68 68),Z2030,Z2030⟩,⟨(R u124 Z2973 124),Z6664,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z565,(R Z4163 u78 78),Z565,Z565⟩,⟨Z1414,(R Z5089 u78 78),Z1414,Z1414⟩,⟨(R u108 Z2272 108),Z6128,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3207,(R Z6839 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z930,Z4471,Z930,Z930⟩,⟨(R u93 Z1531 93),(R Z5315 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R Z6291 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,(R Z7247 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z7323,(R u65 Z26 65)⟩,⟨Z982,Z4551,Z982,Z982⟩,⟨(R u16 Z1618 16),(R Z5346 u20 20),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2531 49),Z6396,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3767,Z7678,Z267⟩,⟨Z1155,(R Z4803 u100 100),Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5587,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z6536,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4050 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z4978,Z1317,Z1317⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6012 u68 68),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3031 124),(R Z6708 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4280 u20 20),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1453,(R Z5115 u78 78),Z1453,Z1453⟩,⟨(R u109 Z2320 109),Z6186,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3300,(R (R Z6877 u64 64) u68 68),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z7371,(R u1 Z43 1)⟩,⟨(R Z1036 u68 68),Z4656,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5385 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3849,Z7733,(R Z299 u78 78)⟩,⟨Z1193,Z4844,Z1193,Z1193⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R (R Z2836 u103 103) u120 120),Z6572,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,⟨Z1356,Z5010,Z1356,Z1356⟩,⟨(R Z2159 u44 44),Z6050,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6766 u68 68),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4336,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1485 93),(R (R Z5138 u78 78) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6224,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,Z7531,(R u1 Z102 1)⟩,⟨Z1096,Z4739,Z1096,Z1096⟩,⟨(R Z1761 u100 100),Z5438,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2617 113),Z6464,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3881,(R Z7765 u64 64),Z354⟩,⟨(R Z1222 u20 20),(R (R Z4911 u78 78) u100 100),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z1981 39),Z5855,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6614,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z528,(R Z4138 u78 78),Z528,Z528⟩,⟨Z1392,(R (R Z5074 u20 20) u78 78),Z1392,Z1392⟩,⟨(R (R Z2212 u44 44) u47 47),Z6094,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6823 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z901,Z4404,Z901,Z901⟩,⟨(R u29 Z1501 29),(R Z5164 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2478 108),Z6264,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3422,Z7183,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3718,Z7625,(R Z167 u20 20)⟩,⟨Z1132,(R Z4759 u78 78),Z1132,Z1132⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z383,Z3996,Z7806,Z383⟩,⟨Z1254,(R Z4951 u20 20),Z1254,Z1254⟩,⟨(R u39 Z2034 39),(R Z5976 u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z570 16),(R Z4170 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5093 u78 78),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6138,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6846 u68 68),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z934,Z4494,Z934,Z934⟩,⟨(R u29 Z1554 29),(R Z5321 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6354,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7257,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7267,(R u1 Z12 1)⟩,⟨(R Z959 u20 20),Z4511,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5329 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6364,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7642 u64 64),(R u65 Z226 65)⟩,⟨Z1138,(R Z4767 u78 78),Z1138,Z1138⟩,⟨Z1828,(R Z5522 u100 100),Z1828,Z1828⟩,⟨(R u56 Z2750 56),Z6514,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z402 u68 68),Z4008,(R Z7811 u64 64),(R Z402 u68 68)⟩,⟨(R u93 Z1286 93),Z4960,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5986 u68 68),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2988 124),Z6683,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z579,(R Z4184 u78 78),Z579,Z579⟩,⟨Z1441,(R Z5101 u78 78),Z1441,Z1441⟩,⟨(R u45 Z2299 45),Z6154,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,(R (R Z6855 u64 64) u68 68),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z7342 u64 64),(R u65 Z31 65)⟩,⟨Z988,(R Z4568 u100 100),Z988,Z988⟩,⟨Z1643,(R Z5357 u20 20),Z1643,Z1643⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3799,(R Z7686 u64 64),Z276⟩,⟨Z1169,Z4815,Z1169,Z1169⟩,⟨Z1937,(R Z5608 u100 100),Z1937,Z1937⟩,⟨(R u56 Z2794 56),Z6550,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z466,Z4062,Z466,Z466⟩,⟨Z1328,Z4985,Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z6022 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3051,(R Z6750 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4306 u20 20),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u124 Z1458 124),(R Z5121 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),Z6198,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3314 u120 120),Z6947,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7396 u64 64),(R u65 Z68 65)⟩,⟨(R Z1041 u68 68),Z4704,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5406 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,Z7743,(R u15 Z314 15)⟩,⟨Z1198,Z4871,Z1198,Z1198⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u56 Z2843 56),Z6586,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4114,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,Z5024,Z1362,Z1362⟩,⟨(R u108 Z2174 108),Z6062,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6773 u68 68),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4362,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1490 93),(R Z5146 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,Z7147,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,Z7543,(R u65 Z127 65)⟩,⟨Z1111,Z4745,Z1111,Z1111⟩,⟨(R u39 Z1771 39),Z5455,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6478,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z360,Z3886,Z7774,Z360⟩,⟨Z1233,(R Z4919 u78 78),Z1233,Z1233⟩,⟨(R u39 Z1990 39),Z5939,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2933 113),Z6624,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,(R Z4147 u78 78),Z546,Z546⟩,⟨Z1407,(R (R Z5079 u20 20) u78 78),Z1407,Z1407⟩,⟨(R u108 Z2224 108),Z6106,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3181 u64 64),(R Z6830 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z921,Z4442,Z921,Z921⟩,⟨(R u29 Z1507 29),(R Z5181 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),Z6278,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3456,Z7233,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7286 u64 64),(R u65 Z19 65)⟩,⟨Z968,Z4518,Z968,Z968⟩,⟨(R u93 Z1580 93),(R Z5335 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6372,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3741,Z7652,Z247⟩,⟨Z1143,(R (R Z4789 u20 20) u100 100),Z1143,Z1143⟩,⟨Z1837,Z5531,Z1837,Z1837⟩,⟨Z2770,Z6522,Z2770,Z2770⟩⟩,⟨⟨Z406,Z4028,(R Z7836 u64 64),Z406⟩,⟨(R u93 Z1299 93),Z4966,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2047 56),(R Z5994 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3011,Z6690,Z3011,Z3011⟩⟩,⟨⟨(R u108 Z601 108),(R Z4254 u20 20),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1446 124),(R (R Z5105 u78 78) u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),(R Z6168 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3261,(R Z6861 u68 68),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R Z7352 u64 64),(R u1 Z36 1)⟩,⟨Z1020,Z4598,Z1020,Z1020⟩,⟨(R Z1653 u80 80),(R Z5366 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3827,(R Z7704 u64 64),Z289⟩,⟨Z1173,Z4821,Z1173,Z1173⟩,⟨Z1945,Z5645,Z1945,Z1945⟩,⟨(R u39 Z2801 39),Z6558,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z475,Z4074,Z475,Z475⟩,⟨Z1344,Z4997,Z1344,Z1344⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u124 Z3082 124),(R Z6756 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4318,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1469 29),(R Z5127 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6210,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z7008 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3641,Z7504,(R Z87 u68 68)⟩,⟨(R u93 Z1070 93),Z4730,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1734,Z5418,Z1734,Z1734⟩,⟨(R u113 Z2604 113),Z6451,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3874,Z7754,(R Z347 u79 79)⟩,⟨Z1203,Z4897,Z1203,Z1203⟩,⟨Z1971,(R Z5781 u100 100),Z1971,Z1971⟩,⟨(R u56 Z2850 56),Z6594,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,(R (R Z4126 u20 20) u78 78),Z512,Z512⟩,⟨Z1374,Z5040,Z1374,Z1374⟩,⟨Z2182,Z6078,Z2182,Z2182⟩,⟨(R u124 Z3100 124),(R Z6794 u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4374,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5152 u78 78) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z6250,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z7163,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3686,Z7559,(R Z139 u68 68)⟩,⟨Z1117,(R (R Z4752 u20 20) u78 78),Z1117,Z1117⟩,⟨(R u39 Z1783 39),(R Z5468 u100 100),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2681,Z6486,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z367 16),(R Z3979 u78 78),(R Z7786 u64 64),(R u16 Z367 16)⟩,⟨Z1241,(R Z4939 u20 20),Z1241,Z1241⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5958 u68 68),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2953,Z6658,Z2953,Z2953⟩⟩,⟨⟨Z562,(R (R Z4152 u78 78) u100 100),Z562,Z562⟩,⟨Z1411,(R (R Z5086 u20 20) u78 78),Z1411,Z1411⟩,⟨Z2241,Z6122,Z2241,Z2241⟩,⟨Z3201,(R Z6835 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z925,Z4462,Z925,Z925⟩,⟨(R u93 Z1527 93),(R Z5192 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6286,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7240,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7312,(R u65 Z23 65)⟩,⟨Z972,Z4546,Z972,Z972⟩,⟨(R u93 Z1592 93),(R Z5341 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6386,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3762,Z7662,Z261⟩,⟨Z1147,Z4800,Z1147,Z1147⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5572,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2780,(R Z6532 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z4042,Z7846,(R u65 Z434 65)⟩,⟨Z1311,Z4973,Z1311,Z1311⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6006 u68 68),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3026 124),(R Z6698 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4265 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,(R Z5110 u78 78),Z1450,Z1450⟩,⟨(R u109 Z2317 109),Z6180,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3294,(R Z6872 u68 68),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7357,(R u1 Z40 1)⟩,⟨Z1028,Z4650,Z1028,Z1028⟩,⟨(R Z1657 u80 80),(R (R Z5377 u20 20) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3842,Z7725,Z296⟩,⟨Z1181,Z4829,Z1181,Z1181⟩,⟨Z1950,(R Z5671 u100 100),Z1950,Z1950⟩,⟨Z2831,(R Z6566 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z485,Z4080,Z485,Z485⟩,⟨Z1353,Z5005,Z1353,Z1353⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R u124 Z3087 124),(R Z6761 u68 68),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4330 u100 100),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1481 29),(R Z5133 u78 78),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,Z7022,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7514,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4736,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,(R Z5433 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6458,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3878,Z7760,(R (R Z351 u79 79) u103 103)⟩,⟨(R u56 Z1211 56),(R Z4908 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1975,Z5842,Z1975,Z1975⟩,⟨(R (R u56 Z2861 56) u64 64),Z6606,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z522,(R Z4132 u78 78),Z522,Z522⟩,⟨Z1386,Z5050,Z1386,Z1386⟩,⟨Z2209,Z6086,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6818 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4388,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5159 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6258,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3413,Z7177,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3710,Z7597,(R Z164 u20 20)⟩,⟨Z1121,(R Z4756 u78 78),Z1121,Z1121⟩,⟨(R (R Z1814 u100 100) u103 103),Z5480,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),Z6494,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3991,(R Z7795 u64 64),(R u16 Z371 16)⟩,⟨(R Z1251 u120 120),(R Z4943 u20 20),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2031 39),(R Z5966 u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2975 124),Z6666,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4164 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1416,(R Z5090 u78 78),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6130,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3208,(R Z6840 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z931,(R Z4474 u100 100),Z931,Z931⟩,⟨(R u93 Z1533 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z6292 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3469,Z7248,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,Z7332,(R u65 Z27 65)⟩,⟨Z983,(R Z4553 u100 100),Z983,Z983⟩,⟨(R u16 Z1623 16),(R Z5347 u20 20),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2532 49),(R Z6398 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z268,Z3773,Z7680,Z268⟩,⟨Z1158,Z4804,Z1158,Z1158⟩,⟨(R u109 Z1917 109),Z5591,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u120 120),Z6538,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R Z4051 u78 78),Z455,Z455⟩,⟨Z1321,Z4979,Z1321,Z1321⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6014 u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u124 Z3032 124),(R Z6712 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4286 u20 20),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u124 Z1454 124),(R Z5116 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2321 109),Z6188,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3302 124),(R (R Z6880 u64 64) u68 68),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7372,(R u1 Z44 1)⟩,⟨Z1037,Z4687,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5388 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3854,Z7736,Z300⟩,⟨Z1194,Z4854,Z1194,Z1194⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),Z6578,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z500,Z4095,Z500,Z500⟩,⟨Z1357,Z5011,Z1357,Z1357⟩,⟨Z2161,Z6052,Z2161,Z2161⟩,⟨(R u124 Z3091 124),(R Z6768 u68 68),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4346,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1486 93),(R Z5139 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6228,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7114,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R Z7538 u64 64),(R u1 Z103 1)⟩,⟨Z1098,Z4740,Z1098,Z1098⟩,⟨(R Z1762 u100 100),Z5441,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2626,Z6470,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z355 16),Z3882,(R Z7767 u64 64),(R u16 Z355 16)⟩,⟨Z1228,(R Z4912 u78 78),Z1228,Z1228⟩,⟨(R u39 Z1983 39),Z5856,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z6616,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4142 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R (R Z5075 u20 20) u78 78),Z1394,Z1394⟩,⟨(R u108 Z2217 108),Z6096,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6824 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),Z4414,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1502 29),(R Z5173 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2485 u80 80),Z6270,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3427,Z7185,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z194,Z3719,(R Z7626 u64 64),Z194⟩,⟨Z1133,(R Z4761 u78 78),Z1133,Z1133⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨Z2734,Z6502,Z2734,Z2734⟩⟩,⟨⟨Z389,Z3998,(R Z7807 u64 64),Z389⟩,⟨(R u29 Z1255 29),Z4952,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),(R Z5978 u68 68),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2983 124),Z6676,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4171 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5095 u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2281 108),Z6140,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6847 u64 64) u68 68),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z936,Z4495,Z936,Z936⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5322 u20 20),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2515 113),Z6356,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7259,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33888 ok33888)
