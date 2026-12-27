import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 4362461225) (lf 139650862661696) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415255) (lf 698140414741495816) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 101164465307660) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739467) (lf 1080953531370700830) (lf 1006739467) (lf 1006739467)) (node (lf 1116998273120780456) (lf 8855337962174994251806) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8523603999) (lf 1044920335231418382) (lf 8523603999) (lf 8523603999)) (node (lf 9372058511608756486326) (lf 12349243412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 1144013272338382900) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575609) (lf 9297978762848117375020) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 138004280049768) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 972867685371641892) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 136350046027806) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 9150485880549023481910) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 1071986461069115419) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 118753162035268) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (node (lf 16308953267) (lf 136353804124246) (lf 16308953267) (lf 16308953267)) (node (lf 8120901705) (lf 1062934733338279944) (lf 8120901705) (lf 8120901705)) (node (lf 16980549875) (lf 1044912086343876620) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215988393071165446) (lf 900827139132686376) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056381) (lf 9372062969021915398174) (lf 2056381) (lf 2056381)) (node (lf 15101321433) (lf 85222218039318) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 8781388851895389683734) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 12027664485213765386246) (lf 9298167914032467279916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642313) (lf 129752774836292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 9076897052742051069988) (lf 3424537) (lf 3424537))) (node (node (lf 127555698237604) (lf 98967589650476) (lf 127555698237604) (lf 127555698237604)) (node (lf 16040648847) (lf 7527172407557188288576) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167084) (lf 675614716265152520) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490135) (lf 1062958370958999622) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 7379454321087469649950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 101165472776204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440377431) (lf 7969732108252646506510) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1171593) (lf 1008900885470511148) (lf 1171593) (lf 1171593)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1107975678689460260) (lf 1925351) (lf 1925351)) (node (lf 2056435) (lf 1071939182068793366) (lf 2056435) (lf 2056435))) (node (node (lf 1843393) (lf 1135019269370642508) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 7896107279136445759534) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 1071965573368102982) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227943) (lf 127550328799270) (lf 3227943) (lf 3227943))) (node (node (lf 4094009381) (lf 117659421818926) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 9150503904843137646664) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1098953083654275080) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178857) (lf 1071986461069115472) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 17046683715) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 8855220868584682405918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1098963530625744908) (lf 1810525) (lf 1810525)) (node (lf 140204444672215) (lf 8560181040999756775438) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147925125) (lf 963865983540813870) (lf 12147925125) (lf 12147925125)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 129752774836262) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678942) (lf 135249997512726) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413531813) (lf 1144046257687216240) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 9372062977818008420398) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 655387) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 972886383511928902) (lf 3440955) (lf 3440955))) (node (node (lf 7449468971) (lf 105565330604086) (lf 7449468971) (lf 7449468971)) (node (lf 134154915823764) (lf 9372026965513663807564) (lf 134154915823764) (lf 134154915823764)) (node (lf 7584211025) (lf 129751499767816) (lf 7584211025) (lf 7584211025)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 7583670313) (lf 131954818023496) (lf 7583670313) (lf 7583670313)) (node (lf 8191327264458147414166) (lf 101165472743432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 101164465651724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 1116979577060089886) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 9298077834343338311710) (lf 499739) (lf 499739)) (node (lf 1827031) (lf 1130534357884059662) (lf 1827031) (lf 1827031)) (node (lf 66528440295513) (lf 9932668948) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 963870386419851410) (lf 963870381587324982) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 581699) (lf 7896107278036934131756) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1507355) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 11006410788) (lf 3227913) (lf 3227913))) (node (node (lf 2751782921) (lf 95668786282536) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947140) (lf 8855355989767643299894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1108015261108060268) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342663) (lf 134148203872324) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (node (lf 33538661720085) (lf 136354475212896) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509769) (lf 1130537656016338952) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980582645) (lf 118756651761676) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222795) (lf 1116985077504344104) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 8855211866882985787432) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 1071941933532561430) (lf 876645) (lf 876645)) (node (lf 136904835801273) (lf 82467935797270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302559) (lf 1008916278633300040) (lf 1302559) (lf 1302559)) (node (lf 14430052551) (lf 8264952088618760306734) (lf 14430052551) (lf 14430052551)) (node (lf 108807751488355205487820872) (lf 134150821412932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 118759604551718) (lf 3408159) (lf 3408159))) (node (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 130855441318030) (lf 7896125303430559924288) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007367613317292) (lf 101164196872200) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3318163) (lf 13288210502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 90169483231246) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1543675923) (lf 1135001675037114412) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 9150449844055423057960) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 12349300774) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 108861718052886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 1117010366271782998) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 8855355985369596788782) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 16845946950) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178801) (lf 1071975465952673830) (lf 3178801) (lf 3178801))) (node (node (lf 59926403915789) (lf 138550143057966) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 9150548940839411433544) (lf 1728659) (lf 1728659)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791)) (node (lf 3342697) (lf 16509747280) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355901063) (lf 783715955963707422) (lf 13355901063) (lf 13355901063)) (node (lf 106115288719541) (lf 7379517371482252951582) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 698140415144149006) (lf 1843421) (lf 1843421)) (node (lf 136905775308983) (lf 1062927584633421838) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3691175955) (lf 1116988376039227438) (lf 3691175955) (lf 3691175955)) (node (lf 12953575607) (lf 8855446054063609479208) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 134150821412902) (lf 6778560549) (lf 6778560549)) (node (lf 9408965512754617893054) (lf 972867685371396132) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 1144052854756982908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557845983430) (lf 9150404814656219037748) (lf 127557845983430) (lf 127557845983430)) (node (lf 1941613) (lf 1071975468972752984) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 129754720993360) (lf 3375425) (lf 3375425))) (node (node (lf 25841409253391) (lf 123157516910646) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 9298167937122211463254) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 639588117464072204) (lf 7584161873) (lf 7584161873)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 13087522846) (lf 1597573) (lf 1597573)) (node (lf 1369155862459154472) (lf 117661435084876) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 66526963769431) (lf 891797947497889800) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329300533) (lf 1044912086343778316) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13758472331) (lf 1144001175226966046) (lf 13758472331) (lf 13758472331)) (node (lf 1007679) (lf 9150548917749667250206) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 138001058529300) (lf 1826975) (lf 1826975)) (node (lf 1693419988264583256) (lf 9932767252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675913) (lf 1116992774085738550) (lf 1543675913) (lf 1543675913)) (node (lf 1663171) (lf 7896125292435443646508) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 108862053597252) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 9076689887159191650340) (lf 3195149) (lf 3195149))) (node (node (lf 7046766629) (lf 109962437656616) (lf 7046766629) (lf 7046766629)) (node (lf 120960038027404) (lf 8265105215404137693238) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091597) (lf 16846274670) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178833) (lf 14496235588) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 13423108168) (lf 2483134469) (lf 2483134469)) (node (lf 101716973740197) (lf 138554572243056) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711950553) (lf 16845438984) (lf 16711950553) (lf 16711950553)) (node (lf 16712114357) (lf 6051198666989325418510) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745353871) (lf 878297596391964716) (lf 11745353871) (lf 11745353871)) (node (lf 1400987) (lf 7379481348182792060968) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 90170355662884) (lf 843811) (lf 843811)) (node (lf 9187586568371679461560) (lf 101165136740374) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399822) (lf 1117002671837872200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14430036103) (lf 8264961095818015064110) (lf 14430036103) (lf 14430036103)) (node (lf 108807751488355205353373736) (lf 2056260) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 1507366) (lf 3178789) (lf 3178789))) (node (node (lf 11745468587) (lf 136350985551916) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 101164197216264) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3473761) (lf 129755660517446) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (node (lf 11437260579116744491030) (lf 9150359766565317345310) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056415) (lf 972862741059141644) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 101164599869454) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 16980091053) (lf 8855337967672552390696) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 108862053597222) (lf 1990819) (lf 1990819)) (node (lf 1139548161054572732) (lf 1071939182068891670) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1400995) (lf 1144031966183538774) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 8855401021365870575662) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063144) (lf 138004279394384) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391797) (lf 15972810790) (lf 3391797) (lf 3391797))) (node (node (lf 846771849111306380) (lf 109963242962996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443449555) (lf 9372026963314640552008) (lf 16443449555) (lf 16443449555)) (node (lf 17114718383) (lf 1062924286098538504) (lf 17114718383) (lf 17114718383)) (node (lf 3162479) (lf 9076861061328427384936) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899282953) (lf 864780749256523806) (lf 4899282953) (lf 4899282953)) (node (lf 136902151184567) (lf 9150404802561591132190) (lf 136902151184567) (lf 136902151184567)) (node (lf 2072797) (lf 138001058480142) (lf 2072797) (lf 2072797)) (node (lf 140204310323383) (lf 127552879132686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5838921751) (lf 819754099167117364) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 9372062974519473537064) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 311323) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 11006165028) (lf 3219847) (lf 3219847))) (node (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983368) (lf 8855337974269622157364) (lf 127557845983368) (lf 127557845983368)) (node (lf 68727060930637) (lf 1062977065811017832) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 1108015263054217324) (lf 3522881) (lf 3522881))) (node (node (lf 130854635823274) (lf 139650191573046) (lf 130854635823274) (lf 130854635823274)) (node (lf 103367511432038939215151174) (lf 9372081019704308629600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 82472767504396) (lf 132507124990184) (lf 132507124990184)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 13087637548) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 138552156323916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901719) (lf 972862740790706184) (lf 8120901719) (lf 8120901719)) (node (lf 13724936103172250566708) (lf 8560181039900245147660) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112711552835717) (lf 878297596123529256) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564861) (lf 9150666011339979096094) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 1062934734143586324) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775554793) (lf 828752501456273430) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 153937533648916) (lf 1080969474624847936) (lf 153937533648916) (lf 153937533648916)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 118757658394692) (lf 16577781959) (lf 16577781959)) (node (lf 3244303) (lf 8781695104366632828964) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040681671) (lf 9371954895824997842998) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590573) (lf 630578719991365640) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342675) (lf 15838576708) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630814725) (lf 13690830915) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 698140415009931276) (lf 761939) (lf 761939)) (node (lf 16443547829) (lf 738668406764765198) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222791) (lf 900814494413422636) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 7084369471799921393704) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 972867689868099620) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 12349259798) (lf 1024123) (lf 1024123))) (node (node (lf 12819095695) (lf 1080976071694614604) (lf 12819095695) (lf 12819095695)) (node (lf 48933166964805) (lf 7896071250339426730030) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1044943975603830854) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 135247849619494) (lf 3309861) (lf 3309861))) (node (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256791060552) (lf 9150666030031676768320) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735783) (lf 12349145096) (lf 140203907735783) (lf 140203907735783)) (node (lf 3162467) (lf 1062977062656868432) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (node (lf 105015777091735) (lf 7084333437505344225310) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 140204444672243) (lf 78070694838286) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1220629) (lf 900815593925050414) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 7896125290236420390952) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 118757658394662) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529086) (lf 9076861016248450646038) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139809902597) (lf 1135030262339436640) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852041) (lf 9150666020136072118318) (lf 48933703852041) (lf 48933703852041)) (node (lf 9150666052578913616040) (lf 138004682096720) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424567) (lf 12348686404) (lf 3424567) (lf 3424567))) (node (node (lf 1062952877763625100) (lf 131953475846196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443449493) (lf 9150548943038434689100) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946257) (lf 118756383326216) (lf 62129856946257) (lf 62129856946257)) (node (lf 3285391) (lf 9076897093423981297774) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342520453) (lf 918841536971112478) (lf 11342520453) (lf 11342520453)) (node (lf 136901614280873) (lf 7896071241543333707806) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 738671705299648532) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171532435) (lf 1008905283517022260) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 16845832260) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1062950678135930916) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553314) (lf 112160789856286) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 8855301946572114755638) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 1099005862830047336) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227973) (lf 108857020432452) (lf 3227973) (lf 3227973))) (node (node (lf 1071961176664260750) (lf 123158187999296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 2056219) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175169768) (lf 7305649320498383061004) (lf 16175169768) (lf 16175169768)) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 7583686697) (lf 112163608428616) (lf 7583686697) (lf 7583686697)) (node (lf 135804116164759) (lf 738675560167014408) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 76970377658380) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1080950779504255006) (lf 9597722763) (lf 9597722763)) (node (lf 1116998273120764072) (lf 9150485867354883948574) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101321431) (lf 1130531059349127182) (lf 15101321431) (lf 15101321431)) (node (lf 2039929) (lf 891794094777991188) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145159) (lf 864791194952532022) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 9371765739143089799212) (lf 12953559225) (lf 12953559225)) (node (lf 7986864231) (lf 129754721378412) (lf 7986864231) (lf 7986864231)) (node (lf 3383707) (lf 1044925280483311652) (lf 3383707) (lf 3383707))) (node (node (lf 2751782949) (lf 138549069316126) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 1071986464089030764) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211591) (lf 127550328799300) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 138552827412566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272279) (lf 1130533257969762312) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576181) (lf 1062926485121794060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1215997189164187654) (lf 918826688060915747) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564851) (lf 9372080983420424912926) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 85222218137622) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238745) (lf 9076536757075279380502) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1302683) (lf 963880277192015907) (lf 1302683) (lf 1302683)) (node (lf 12027736542807803314182) (lf 9372026947921477763116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 138004547862596) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 134151425392676) (lf 3490073) (lf 3490073))) (node (node (lf 127554691563656) (lf 100067101294636) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040845455) (lf 7896107289032050409536) (lf 16040845455) (lf 16040845455)) (node (lf 8855504637150434525356) (lf 82472499068936) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539287) (lf 1071965570347958342) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 7527028273677414498334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 138001058463756) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 8560027918612425900046) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1155209) (lf 1080958479508570156) (lf 1155209) (lf 1155209)) (node (lf 8389107765) (lf 7527136365566029725736) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 11006148635) (lf 1990887) (lf 1990887)) (node (lf 2056427) (lf 10066886678) (lf 2056427) (lf 2056427))) (node (node (lf 15033958558) (lf 1144026468625399884) (lf 15033958558) (lf 15033958558)) (node (lf 44535120453641) (lf 8855337970971087274030) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899561) (lf 1107994370387132486) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 129749620490278) (lf 3309863) (lf 3309863))) (node (node (lf 3020201997) (lf 123156980039726) (lf 3020201997) (lf 3020201997)) (node (lf 12470512451469747699730) (lf 9298077857433082495048) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194287) (lf 1107960283043233800) (lf 16175194287) (lf 16175194287)) (node (lf 3211625) (lf 1108015258624950352) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (node (lf 1107986675685277846) (lf 9371729702649489375262) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321741) (lf 1130537656284774412) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 108861181181966) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 98966046916740) (lf 1008901984982138926) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228243487) (lf 9371864816135868874792) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 138004547862566) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443678910) (lf 101166075920420) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 95119098552453) (lf 1144046259834699888) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 9372080992216517935150) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 1269840) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 1044943977549987910) (lf 3506491) (lf 3506491))) (node (node (lf 3154436111) (lf 109963377180726) (lf 3154436111) (lf 3154436111)) (node (lf 134155184259220) (lf 9298276018015710412876) (lf 134155184259220) (lf 134155184259220)) (node (lf 62129722695761) (lf 130851011411976) (lf 62129722695761) (lf 62129722695761)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 100066497421366) (lf 1138821) (lf 1138821)) (node (lf 7583834157) (lf 136352864600136) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061571222) (lf 138001058430984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 12349177868) (lf 2007157) (lf 2007157))) (node (node (lf 1206988890263601156) (lf 1116999920575774750) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1007677) (lf 9371864810638310735902) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 16845488142) (lf 17114587351) (lf 17114587351)) (node (lf 66528306077785) (lf 891794095449096212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 963870385950048390) (lf 963877534855512118) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 8265042159511796252716) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1507483) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 7969885242734605287460) (lf 3293449) (lf 3293449))) (node (node (lf 7046766631) (lf 98967321215016) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 9150503894947532996662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 16846258284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375433) (lf 135247849717828) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483101701) (lf 12886237248) (lf 2483101701) (lf 2483101701)) (node (lf 64324987297813) (lf 138553498501216) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930391) (lf 1107970729612066824) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171595) (lf 1134999476013858856) (lf 1171595) (lf 1171595)) (node (lf 1466539) (lf 9297933724652820332584) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 1130538756467507222) (lf 942181) (lf 942181)) (node (lf 1121531563521933528) (lf 1107967979624382486) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551816850382935736334) (lf 1080973872671359048) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15503794375) (lf 9150395804158429397038) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 138005084799044) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 127555697704998) (lf 3440927) (lf 3440927))) (node (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 130856783528078) (lf 8855355995265201438784) (lf 130856783528078) (lf 130856783528078)) (node (lf 1957999) (lf 74772159709192) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 118760544075846) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258023) (lf 7379472335485979164702) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587)) (node (lf 66528440279127) (lf 78070694592526) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 3422740499) (lf 1135014320024813612) (lf 3422740499) (lf 3422740499)) (node (lf 16980123837) (lf 7527172394363048755240) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 16845832230) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 972859988790345750) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 1117010363385823299) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 9298077843139431333934) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789159081) (lf 118757658394704) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244337) (lf 14496235558) (lf 3244337) (lf 3244337))) (node (node (lf 130303739125925) (lf 139649654702126) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 9150593976835685220424) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 9002902895471056437256) (lf 17114718439) (lf 17114718439)) (node (lf 3195245) (lf 127557845188696) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1122313) (lf 878297595452440606) (lf 1122313) (lf 1122313)) (node (lf 101717107974313) (lf 7527091324072197799966) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421719) (lf 1071934784022380558) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5838659603) (lf 1135002774548742190) (lf 5838659603) (lf 5838659603)) (node (lf 12953575599) (lf 9298167911833444024360) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 138005084799014) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 1044925280483065892) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855906) (lf 92369580261406) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760746303624) (lf 7379562419573154644020) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930667) (lf 1130537661385048152) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 1507408) (lf 3408193) (lf 3408193))) (node (node (lf 61026049810471) (lf 131953610063926) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 78074720927756) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 11275624488) (lf 1138823) (lf 1138823)) (node (lf 1369155863667130408) (lf 123158993305676) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6510288983) (lf 1130512367248523272) (lf 6510288983) (lf 6510288983)) (node (lf 13724936103172250681444) (lf 1062926485121695756) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11610988677) (lf 1144021518340046878) (lf 11610988677) (lf 11610988677)) (node (lf 417835) (lf 9371909846634584522782) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 85222083821588) (lf 17114587295) (lf 17114587295)) (node (lf 13872496543863466164312) (lf 127553281785876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972877321) (lf 1135007172595253302) (lf 5972877321) (lf 5972877321)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 138001997414468) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301))) (node (node (lf 7046766601) (lf 112161460944936) (lf 7046766601) (lf 7046766601)) (node (lf 1062970472097464460) (lf 8855401025763917086774) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 16375832692) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211601) (lf 1108013059601662020) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 13422362691) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447589) (lf 139654083887216) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885001) (lf 698136016963354636) (lf 16711885001) (lf 16711885001)) (node (lf 16980549861) (lf 6051207674188580175886) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302671) (lf 810742501865848876) (lf 1302671) (lf 1302671)) (node (lf 2056363) (lf 7527055300772736909352) (lf 2056363) (lf 2056363)) (node (lf 942187) (lf 90170355908644) (lf 942187) (lf 942187)) (node (lf 1121531562716496056) (lf 972878684648833046) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 86441664369572064459407374) (lf 1144024267454660680) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486466154191170060422) (lf 8855256906177794457646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 108862053679174) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 5369266214) (lf 3195173) (lf 3195173))) (node (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 972878683709308936) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490145) (lf 135253218738246) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543626759) (lf 16644333688) (lf 1543626759) (lf 1543626759)) (node (lf 11437512784544503578662) (lf 9297933719155262193694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826971) (lf 1130522263121756172) (lf 1826971) (lf 1826971)) (node (lf 69826975162455) (lf 1107986672933322766) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9150485872852442087464) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 138001997414438) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548160517701820) (lf 10066984982) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 9298122879135705120814) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855486620552901755048) (lf 129752774836304) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424565) (lf 1108019656671526950) (lf 3424565) (lf 3424565))) (node (node (lf 1062952877763674276) (lf 112162266251316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564352149) (lf 9298276015816687157320) (lf 14564352149) (lf 14564352149)) (node (lf 9372026984762366017710) (lf 1098953083654373384) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211631) (lf 129757942218856) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205152082650513412) (lf 878307491057238046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297257) (lf 9297978755151535980574) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353229) (lf 85221681168398) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 9076861011850404134926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327059) (lf 900818892459933748) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292319) (lf 7527055302971760164908) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1269798) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 101166076166180) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 100066161770526) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 9150503893848021368884) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1130533264412213352) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 15839199340) (lf 3547567) (lf 3547567))) (node (node (lf 130853629149326) (lf 109964048269376) (lf 130853629149326) (lf 130853629149326)) (node (lf 103366625961301253300994070) (lf 9298276037806919712880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 738667307253137420) (lf 132507124990184) (lf 132507124990184)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 139651667968076) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 1130522262853320712) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028083) (lf 8707754992490189996044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918828891447050372) (lf 810740302842593320) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548467) (lf 9298239963929923944478) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 1071941933398343700) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554777) (lf 738672806824542230) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1261056275651919880) (lf 1116998271643877440) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11953940559313576148996) (lf 8855401020266358947884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365787996358) (lf 138003205521476) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3326223) (lf 9076843009546522525732) (lf 3326223) (lf 3326223))) (node (node (lf 128104447385737) (lf 136350717116456) (lf 128104447385737) (lf 128104447385737)) (node (lf 13624729743) (lf 9150666024534118629430) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 76974940848136) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359063) (lf 15972810820) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 13691805772) (lf 9463472261) (lf 9463472261)) (node (lf 134702322458773) (lf 6346436652957855711262) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 738675560435449868) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 828752500919402510) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745353871) (lf 918828892922937388) (lf 11745353871) (lf 11745353871)) (node (lf 4362575925) (lf 7379517376979811090472) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 891795194289618966) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 1080976073842098252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 8855301942174068244526) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 1130531063107223622) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 557094) (lf 3326245) (lf 3326245))) (node (node (lf 8633859947400709554314) (lf 105564793733166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271052884082760) (lf 9372026958916594040896) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194343) (lf 891787497708224520) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 1071984262045827152) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 7379481342685233922078) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 136905775538391) (lf 1044913185855406094) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3556941843) (lf 900827139535339566) (lf 3556941843) (lf 3556941843)) (node (lf 8523358271) (lf 8265060171711282511912) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 138003205521446) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 129752439291926) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1144037461594194016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 9298239972726016966702) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 134150821412944) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 127555697705028) (lf 3506487) (lf 3506487))) (node (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (node (lf 134155184308434) (lf 8855446073854818779212) (lf 134155184308434) (lf 134155184308434)) (node (lf 7584211053) (lf 9076842994153359736840) (lf 7584211053) (lf 7584211053)) (node (lf 3342703) (lf 135256305746036) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13490004101) (lf 963857187447529502) (lf 13490004101) (lf 13490004101)) (node (lf 136902151184553) (lf 8855301933377975222302) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510338079) (lf 85221681266702) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968232630) (lf 828752501322055700) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145171) (lf 1080962877555081268) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 9150395803058917769260) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 138001998348358) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 1107986674409717796) (lf 3416479) (lf 3416479))) (node (node (lf 88859811084653856798556166) (lf 117658348077086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925323) (lf 7527172402059630149686) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 1130537662458789992) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260741) (lf 1044943972181000260) (lf 3260741) (lf 3260741))) (node (node (lf 3154485289) (lf 131954281152576) (lf 3154485289) (lf 3154485289)) (node (lf 122610110881991) (lf 698134917183275016) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913395) (lf 7969732107153134878732) (lf 7986913395) (lf 7986913395)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 7583834159) (lf 117661166649416) (lf 7583834159) (lf 7583834159)) (node (lf 135804116066455) (lf 85221278269448) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 101164465553420) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 516157) (lf 9371846796239801221150) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 1062934733740933134) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 81369229721620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 819742003734659206) (lf 900819991971561526) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624304824) (lf 7379562415175108132908) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 138004548485228) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 1071946878650187812) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 1099008061853302892) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227975) (lf 129749620490308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1071941932593037320) (lf 14564384969) (lf 14564384969)) (node (lf 16443662517) (lf 9395896332) (lf 16443662517) (lf 16443662517))) (node (node (lf 1215997190170861574) (lf 918841537642201128) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564843) (lf 6420241649148895789096) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 137998776270870) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905641238713) (lf 90170020102166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269907) (lf 963880277192015939) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 130852286480452) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 12348588070) (lf 3522841) (lf 3522841))) (node (node (lf 127555698237576) (lf 105564659515436) (lf 127555698237576) (lf 127555698237576)) (node (lf 130856783528134) (lf 8855337980866691924032) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007368015970476) (lf 828752500516749320) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359067) (lf 1098987168514834502) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 9297915704756752678942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 85221546950668) (lf 1810643) (lf 1810643)) (node (lf 69827109511271) (lf 8781388847497343172622) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 9530605704) (lf 1080971124496269356) (lf 9530605704) (lf 9530605704)) (node (lf 8389107757) (lf 7896071247040891846696) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 11007123492) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 891795194960723990) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1080981569252753494) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 9150485876150976970798) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474212521) (lf 13288824902) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326247) (lf 130849266335782) (lf 3326247) (lf 3326247))) (node (node (lf 7315234853) (lf 131953073193006) (lf 7315234853) (lf 7315234853)) (node (lf 1761491) (lf 8265105225299742343240) (lf 1761491) (lf 1761491)) (node (lf 17114718443) (lf 9127362568) (lf 17114718443) (lf 17114718443)) (node (lf 3228009) (lf 15838576720) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10134610055) (lf 756694358199435294) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974287310998) (lf 7084360459103108497438) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389402717) (lf 1130538755796418572) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 972855590743834638) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 9150548923247225389096) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 130852286480422) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443547838) (lf 90164517191716) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99517413499013) (lf 1135043456478969976) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 7084369478396991160372) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 2056272) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 13289062470) (lf 3522875) (lf 3522875))) (node (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 134155184308372) (lf 9372062994310682837068) (lf 134155184308372) (lf 134155184308372)) (node (lf 7584194665) (lf 135249057988616) (lf 7584194665) (lf 7584194665)) (lf 3277175)))) (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (node (lf 7583834153) (lf 138551887888456) (lf 7583834153) (lf 7583834153)) (node (lf 9076798001593970114710) (lf 85221278515208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 891789696731480076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887797121270128132100) (lf 1134996726899245086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 738675560972320788) (lf 14967038111) (lf 14967038111)) (node (lf 13872496543863466164312) (lf 8560181044298291658772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963870386419851398) (lf 1008906383028650038) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 680003) (lf 9298059827641410191404) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1507451) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 100066832859176) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 9298077847537477845046) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 1108016360619688046) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539273) (lf 655428) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630585349) (lf 12885450816) (lf 4630585349) (lf 4630585349)) (node (lf 11363464594523139899412) (lf 139653010145376) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136903762043081) (lf 1130538755527983112) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114405) (lf 9076861010750892507148) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222791) (lf 1144006675268616232) (lf 11745222791) (lf 11745222791)) (node (lf 1466523) (lf 6715398561528040243240) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 10403102742) (lf 876647) (lf 876647)) (node (lf 1121531563521933496) (lf 10066640918) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 7084369475098456277038) (lf 13490512007) (lf 13490512007)) (node (lf 108807751456828358694338600) (lf 138005219033156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 134152767569958) (lf 3490079) (lf 3490079))) (node (node (lf 3020251147) (lf 123156845821996) (lf 3020251147) (lf 3020251147)) (node (lf 130856783495310) (lf 9150503900445091135552) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826572574767) (lf 9127116808) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408225) (lf 127556637229126) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543577607) (lf 16107462768) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 85221547048972) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 9529769998) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5570224147) (lf 1144008874291871788) (lf 5570224147) (lf 5570224147)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 10402431014) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 1044917583902015510) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 1117010368419266646) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 9371864819434403758126) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 138003205521488) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277107) (lf 15570108454) (lf 3277107) (lf 3277107))) (node (node (lf 130304812884133) (lf 100067638165556) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 9150666034429723279432) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 108860778528776) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244397) (lf 9076861052532334362712) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4899020807) (lf 810737553727979550) (lf 4899020807) (lf 4899020807)) (node (lf 136901614297269) (lf 8264961087021922041886) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980386013) (lf 85221680922638) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 9530114062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3691241495) (lf 1135014320159031342) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 9150666016837537234984) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 135250333057062) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 1071946878649942052) (lf 3187075) (lf 3187075))) (node (node (lf 8412490009117514285188) (lf 94568603549726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839325832) (lf 8855301945472603127860) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478797) (lf 14496522328) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440961) (lf 14497022040) (lf 3440961) (lf 3440961))) (node (node (lf 61026049777679) (lf 136351656640566) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 9372026971011221946454) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 6051207673089068548108) (lf 132507192107241) (lf 132507192107241)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 11544059948) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 85221278613512) (lf 66526426882121) (lf 66526426882121)) (node (lf 13724936103172250681396) (lf 9395798028) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13758472325) (lf 774711505823563816) (lf 13758472325) (lf 13758472325)) (node (lf 417819) (lf 8855446048566051340318) (lf 417819) (lf 417819)) (node (lf 1843297) (lf 85222083919892) (lf 1843297) (lf 1843297)) (node (lf 1693419988264484952) (lf 9076861015148939018260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5972860937) (lf 1144014371850010678) (lf 5972860937) (lf 5972860937)) (node (lf 11953940561512800755778) (lf 8855355984270085161004) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577847527) (lf 10402529348) (lf 16577847527) (lf 16577847527)) (node (lf 3162383) (lf 11006509092) (lf 3162383) (lf 3162383))) (node (node (lf 10920940888539839889416) (lf 117659019165736) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1062970472097464460) (lf 9298122883533751631926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 16846323828) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244369) (lf 15570108484) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (node (lf 101716973625493) (lf 138555109113976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570696) (lf 698139315498287116) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664461493) (lf 828744804337893390) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1433743) (lf 819749701120606252) (lf 1433743) (lf 1433743)) (node (lf 2056347) (lf 8264925063722461151272) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121530463204868280) (lf 1044936278686892054) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12819095703) (lf 1144024269602144328) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 9150404811357684154414) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 138001997496390) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 127550328700966) (lf 3227941) (lf 3227941))) (node (node (lf 15772000427) (lf 139649520484396) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 9150548936441364922432) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 1044936277747367944) (lf 16175194347) (lf 16175194347)) (node (lf 3514795) (lf 1062968266563715152) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544503578646) (lf 9371720695450234617886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 12349194254) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 9298059825442386935848) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 10402529318) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 118757322850326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 138004547862608) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359031) (lf 16375513126) (lf 3359031) (lf 3359031))) (node (node (lf 1062944631225090188) (lf 117659824472116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443482329) (lf 9372062992111659581512) (lf 16443482329) (lf 16443482329)) (node (lf 1974385) (lf 1107960283043332104) (lf 1974385) (lf 1974385)) (node (lf 3244399) (lf 9076870070726705397868) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11342520455) (lf 900809546275553310) (lf 11342520455) (lf 11342520455)) (node (lf 106115288703145) (lf 9371765731446508404766) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 137998239301646) (lf 1826911) (lf 1826911)) (node (lf 135805189939383) (lf 130851414065166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 918833290969448500) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 8264925065921484406828) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 2056230) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 891813892295540772) (lf 3318163) (lf 3318163))) (node (node (lf 30239321546759) (lf 105563719991326) (lf 30239321546759) (lf 30239321546759)) (node (lf 1679563) (lf 9298167918430513791028) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 1071984265065775208) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178821) (lf 15973417070) (lf 3178821) (lf 3178821))) (node (node (lf 1071961176664260750) (lf 112163071557696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175186156) (lf 828752500785184780) (lf 16175186156) (lf 16175186156)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 11677491246) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 1044920334828765192) (lf 6510288969) (lf 6510288969)) (node (lf 16712114419) (lf 108861046964236) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 819747502097350696) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 9372026940224896368670) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 85222217793558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775456473) (lf 7305649325995941199894) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 153937533648904) (lf 1144019869408149568) (lf 153937533648904) (lf 153937533648904)) (node (lf 11953940561512599404548) (lf 9298122878036193493036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 127553751547972) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 127554355527716) (lf 3375385) (lf 3375385))) (node (node (lf 128105521160329) (lf 139649252048936) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040681615) (lf 9298239977124063477814) (lf 16040681615) (lf 16040681615)) (node (lf 139104127393965) (lf 78074452492296) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408215) (lf 16509747268) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000343173) (lf 14362001443) (lf 10000343173) (lf 10000343173)) (node (lf 6936804533563976614036) (lf 6420223629252828135454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778267) (lf 85221546704908) (lf 778267) (lf 778267)) (node (lf 2023543) (lf 738668408778031118) (lf 2023543) (lf 2023543))) (node (node (lf 9597722761) (lf 918841537910636588) (lf 9597722761) (lf 9597722761)) (node (lf 4362575917) (lf 7896026211044618059816) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1062939682415673380) (lf 1876163) (lf 1876163)) (node (lf 2072827) (lf 82468741349398) (lf 2072827) (lf 2072827))) (node (node (lf 1581215) (lf 1117004868713644108) (lf 1581215) (lf 1581215)) (node (lf 40136939708425) (lf 9371810776238875213870) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 1062958374113345606) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162407) (lf 108857020432422) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 109962840309806) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756684) (lf 9298276011418640646208) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192058031) (lf 74772159954952) (lf 132507192058031) (lf 132507192058031)) (node (lf 3260771) (lf 1108013059601662032) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (node (lf 855785096552530070) (lf 7527055295275178770462) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 136905775538359) (lf 9530015758) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3556941829) (lf 918841538044854318) (lf 3556941829) (lf 3556941829)) (node (lf 4228309039) (lf 8855355982071061905448) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 127553751547942) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 130851950936086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414891845003001860) (lf 1117024659922944112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877828) (lf 9372026949020989390894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 138005084799056) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 1507396) (lf 3359035) (lf 3359035))) (node (node (lf 3154468903) (lf 138550545711156) (lf 3154468903) (lf 3154468903)) (node (lf 120960776290452) (lf 9298167931624653324364) (lf 120960776290452) (lf 120960776290452)) (node (lf 62129856913489) (lf 127552476479496) (lf 62129856913489) (lf 62129856913489)) (lf 3457393))) (node (node (node (lf 13490266249) (lf 963857187447791646) (lf 13490266249) (lf 13490266249)) (node (lf 1116998273120780468) (lf 7527172388865490616350) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523604055) (lf 137998239399950) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 7305649324896429572116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488007) (lf 1116991674574110772) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 12349300816) (lf 7986815079) (lf 7986815079)) (node (lf 3449251) (lf 12349374500) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120682653817520134) (lf 123155906297886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663115) (lf 7896107283534492270646) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 1130538761970434152) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293509) (lf 1098987168514752580) (lf 3293509) (lf 3293509))) (node (node (lf 4362461229) (lf 136352327729216) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415303) (lf 1130480481410842632) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896979) (lf 8560027917512914272268) (lf 7986896979) (lf 7986896979)) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362444841) (lf 123158724870216) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061571270) (lf 137997836402696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 891813890684928012) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 1116982328389730334) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499763) (lf 7896125284738862252062) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 1071941932995690510) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393817) (lf 1044916484390289428) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963857191810515078) (lf 900827140072210486) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 7527172396562072010796) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 130854233006190) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 1107975676206022692) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1130537662727225452) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293511) (lf 130849266335812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 131956428636256) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 1130534357481406472) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028069) (lf 8707836057283482812428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671480971) (lf 1008898686447255592) (lf 10671480971) (lf 10671480971)) (node (lf 1564827) (lf 7527046293573482151976) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1062934734277804054) (lf 843877) (lf 843877)) (node (lf 136905641107641) (lf 101165136396310) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 12027736550504384708614) (lf 7084360467899201519662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500509225) (lf 138004682096708) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 12348686374) (lf 3359007) (lf 3359007))) (node (node (lf 1044936279962452104) (lf 109962706092076) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122059348295822) (lf 9150485886046581620800) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298226494919463764140) (lf 90169080578056) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391835) (lf 1107994367903793222) (lf 3391835) (lf 3391835)))) (node (node (node (lf 738671712145571973) (lf 15033720928) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 137998105083916) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 9076536752677232869390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1204243) (lf 1116987276527599660) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 8855301938875533361192) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 16845668388) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 8560181045397803286550) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 1080981565829988419) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 9298059828740921819182) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 13288562758) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506473) (lf 655398) (lf 3506473) (lf 3506473))) (node (node (lf 7315234829) (lf 136351119769646) (lf 7315234829) (lf 7315234829)) (node (lf 1990867) (lf 8855401035659521736776) (lf 1990867) (lf 1990867)) (node (lf 140203773485231) (lf 891787498379329544) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309929) (lf 15972810832) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161174) (lf 9371756724247253647390) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369933) (lf 16845471756) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 1044913185855504398) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 2080563219) (lf 1080971124630487086) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 9371909852132142661672) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 138004682096678) (lf 7852564517) (lf 7852564517)) (node (lf 1148555359906676926) (lf 891802890870767652) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125906229502117) (lf 1144050655733727352) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906121) (lf 8855256909476329340980) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1062968269717995608) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 127555697705040) (lf 3350935) (lf 3350935))) (node (node (lf 7449468943) (lf 117659958689846) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 6051171644292049518604) (lf 7584194641) (lf 7584194641)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 10603749406) (lf 1335429) (lf 1335429)) (node (lf 11216124835161132335144) (lf 139651399532616) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1777753) (lf 137997836648456) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 972854491232108556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11610988683) (lf 1144003926154002462) (lf 11610988683) (lf 11610988683)) (node (lf 516123) (lf 8855401012569777553438) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 85222083575828) (lf 2089183) (lf 2089183)) (node (lf 1693419988264583272) (lf 1062930883168305172) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7896026205551422750854) (lf 1080963977066709046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630403) (lf 9371846803936382615596) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 2056376) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 8707755005684329529380) (lf 3178765) (lf 3178765))) (node (node (lf 2751766537) (lf 105564391079976) (lf 2751766537) (lf 2751766537)) (node (lf 129757137707210) (lf 9371864823832450269238) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823917) (lf 1130538762373087342) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391821) (lf 1062968266563715140) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 13087801408) (lf 1409392645) (lf 1409392645)) (node (lf 11363716799950764785700) (lf 136355548954736) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272265) (lf 10402988040) (lf 15101272265) (lf 15101272265)) (node (lf 136905641205941) (lf 129751768203276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171591) (lf 783720904101576748) (lf 1171591) (lf 1171591)) (node (lf 2056371) (lf 7084333443002902364200) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 16845553686) (lf 843843) (lf 843843)) (node (lf 1121531563521802424) (lf 891813891356016662) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960982613777399830) (lf 1117002669690388552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503909063) (lf 7527091332868290822190) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487591464) (lf 1269828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522847) (lf 135252279214118) (lf 3522847) (lf 3522847))) (node (node (lf 7181017131) (lf 131952938975276) (lf 7181017131) (lf 7181017131)) (node (lf 1071978770662473870) (lf 9298077853035035983936) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 101164197117960) (lf 69826438324271) (lf 69826438324271)) (node (lf 3440993) (lf 9076861042636729712710) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 8264916051025648255006) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 137998105182220) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 101164599771150) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 8265042157312772997160) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 16844881958) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 1062931982679932950) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 1144031961552699459) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 8265105211006091182126) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063176) (lf 127553751547984) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375413) (lf 1108015258624950310) (lf 3375413) (lf 3375413))) (node (node (lf 130303739076749) (lf 105565196386356) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 9298239987019668127816) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 1044909887320621064) (lf 16040911023) (lf 16040911023)) (node (lf 3309933) (lf 8781713156148537688168) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4899020805) (lf 819744752982736926) (lf 4899020805) (lf 4899020805)) (node (lf 106115288719529) (lf 8855256897381701435422) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810637) (lf 137998239055886) (lf 1810637) (lf 1810637)) (node (lf 140204310323415) (lf 118756785979406) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5838725143) (lf 1144009973803499566) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 9298239969427482083368) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 138005219033126) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 1107975676205776932) (lf 3195139) (lf 3195139))) (node (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874296258696) (lf 9150449850652492824628) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478765) (lf 16846094424) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506497) (lf 15570763880) (lf 3506497) (lf 3506497))) (node (node (lf 104465350082702) (lf 138550679928886) (lf 104465350082702) (lf 104465350082702)) (node (lf 65426780905495) (lf 9298240000213807661152) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 828744804203675660) (lf 132507124990184) (lf 132507124990184)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 11543273516) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 136353133035596) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 137997836746760) (lf 5973401673) (lf 5973401673)) (node (lf 13724918087124272316468) (lf 891789697402585100) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13758734477) (lf 783718705078321192) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558540946620442) (lf 9298167906335885885470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988130267224) (lf 738672804811276310) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 153933104447496) (lf 900825489529700416) (lf 153933104447496) (lf 153933104447496)) (node (lf 11953832472922519257092) (lf 9150503889449974857772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911047) (lf 16844980292) (lf 16040911047) (lf 16040911047)) (node (lf 3211535) (lf 8560262117887677497380) (lf 3211535) (lf 3211535))) (node (node (lf 101716168319113) (lf 123156577386536) (lf 101716168319113) (lf 101716168319113)) (node (lf 129757137707148) (lf 9298167919530025418806) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590605) (lf 16846340214) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342673) (lf 1108015258624950340) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 13691543628) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025317) (lf 139654620758136) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 1130484879725854732) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 675618013994729486) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671480967) (lf 864785697394393132) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150015983770) (lf 7084360464600666636328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 1107986673470193686) (lf 2056315) (lf 2056315))) (node (node (lf 14966579351) (lf 963882483530252364) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 972886381565771846) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260709) (lf 129749620391974) (lf 3260709) (lf 3260709))) (node (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 9298167925027583557696) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 1062950676256882696) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539297) (lf 14496235600) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764852231) (lf 16644595832) (lf 4764852231) (lf 4764852231)) (node (lf 101717107957911) (lf 6715398556030482104350) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 113038991888536552793096246) (lf 891790796243107854) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 9371846801737359360040) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 16844980262) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 127553416003606) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29140078370853) (lf 1117015863829921888) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333810761) (lf 9371954891426951331886) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150666052579047833768) (lf 130852286480464) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408183) (lf 108863999754308) (lf 3408183) (lf 3408183))) (node (node (lf 1062952877763674252) (lf 123157382692916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832836757) (lf 9372081006510169096264) (lf 14832836757) (lf 14832836757)) (node (lf 62129856946281) (lf 9127460872) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260783) (lf 9076897092324469669996) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13490004103) (lf 900827138461597726) (lf 13490004103) (lf 13490004103)) (node (lf 136902151184565) (lf 7527136360068471586846) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363734) (lf 828744804740546580) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985488019) (lf 963877534721294388) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 9150368781461153497132) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 12349300804) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326211) (lf 1044936279626416164) (lf 3326211) (lf 3326211))) (node (node (lf 88858040197222780681601030) (lf 109961766567966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 9150666023434607001652) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 1130534363923857512) (lf 68726792429645) (lf 68726792429645)) (node (lf 3195205) (lf 16376070260) (lf 3195205) (lf 3195205))) (node (node (lf 130854635823246) (lf 117660629778496) (lf 130854635823246) (lf 130854635823246)) (node (lf 103367511432038939215052822) (lf 9372081028500401651824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175186152) (lf 738667309266403340) (lf 16175186152) (lf 16175186152)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 13087653934) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 131955757547606) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 1130531058946473992) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320629) (lf 972854491232206860) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961448981879698046982) (lf 900812295390167080) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 9298275992726942973982) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 101165137092630) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456441) (lf 8560027923010472411158) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 153937533632520) (lf 1144021520621748288) (lf 153937533632520) (lf 153937533632520)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 138004279394372) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 9076861023945032040484) (lf 3408153) (lf 3408153))) (node (node (lf 101166412497032) (lf 95669054717996) (lf 101166412497032) (lf 101166412497032)) (node (lf 14966907023) (lf 9372026953419035902006) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167116) (lf 666607517010395144) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424599) (lf 1044943972181082182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 14362632278) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759972) (lf 7084306415907579953182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 137998104838156) (lf 680011) (lf 680011)) (node (lf 69827109511283) (lf 7305649321597894688782) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1171597) (lf 963864889196724268) (lf 1171597) (lf 1171597)) (node (lf 8389140541) (lf 9150404808059149271080) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131)) (node (lf 2089211) (lf 1044917583901917206) (lf 2089211) (lf 2089211))) (node (node (lf 1843359) (lf 1117004870861127756) (lf 1843359) (lf 1843359)) (node (lf 48933703852103) (lf 7527172397661583638574) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388457) (lf 1130533262130511942) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211559) (lf 118753162035238) (lf 3211559) (lf 3211559))) (node (node (lf 3020251173) (lf 112161863598126) (lf 3020251173) (lf 3020251173)) (node (lf 1513271053890756680) (lf 8855355999663247949896) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114734831) (lf 1044909887320522760) (lf 17114734831) (lf 17114734831)) (node (lf 3342691) (lf 15570108496) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597689991) (lf 17046986878) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974287311026) (lf 8264925058224903012382) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956932425629850) (lf 1130534357749841932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672231) (lf 891790796914212878) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12147925139) (lf 963865988708352046) (lf 12147925139) (lf 12147925139)) (node (lf 4228309023) (lf 9150503887250951602216) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 138004279394342) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 134150485868566) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044026257412) (lf 1135039060579942512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877768) (lf 9298276001523035996206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 135250333057104) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 108863999836230) (lf 3391803) (lf 3391803))) (node (node (lf 3154468879) (lf 139650057355316) (lf 3154468879) (lf 3154468879)) (node (lf 1098999269854691476) (lf 9150666036628746534988) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7584211049) (lf 9076861008551869251592) (lf 7584211049) (lf 7584211049)) (lf 3277173))) (node (node (node (lf 900812293645844612) (lf 1008895937332641822) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1116994424628740264) (lf 7896107270340352737310) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6376054815) (lf 972862741193359374) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957162926262) (lf 81368424169492) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118208171532423) (lf 1135006073083625524) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223028284) (lf 9150404810258172526636) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 16845832272) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 891802890871013412) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 131951999451166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8855337975369133785142) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 16846225512) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342661) (lf 13288128580) (lf 3342661) (lf 3342661))) (node (node (lf 7583686701) (lf 138551351017536) (lf 7583686701) (lf 7583686701)) (node (lf 119311441649815) (lf 698136016694919176) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 90169349013516) (lf 16577896691) (lf 16577896691)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p30628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a289dc081014542260c59088a2730d8c18783fd04c944de2af859e9fef0bc47fb508781820ea23a2c7670e89410e0c5814920860794843513586ea0e4a844c14903ca177c8445133a10a14aa7eec55f1fb944ae01b912b20d944c6842852ca25f435c295512d86ea0e9218dc30709b60c6a891c309224544ae3e190cd860e136c86650ed860e136c8765129829205f2893c4ff06454496254852aa2470fac19250d582924352890c50121cd447e26d84fb0bbe14aa86cc4ff21b144762b0845ea2371f1c385c7a90e1601ca3e4c70d0f9214aa88cc7c90e1941162e89044a16f01a485b43d387a6117a1cfc39f08bd445e1878069080a0cca824c47920911f2e3f887ca875b0dd422f43a98752113c1d651158252041a38ac7ef0e291f563f187d4a227071c270838721fd444639e821084270524109510f807a01fa3edc5b10e8a1d9c3ed475d90021d7414b439788de0e5a886c33500fd439e0a4818921cd442e24284a4a21317fc33b510789d6157c2f685a2a20b129c19143e5a172028a1f0c3e1088a0f92879c0a30e321e123bbc455089e101a3a4c7770fe20174879421382f6084c39ec7490e79440e200825b021144061ba83aaa1ff15742be50b78a260c3c1b090b684af095c15b50c98612093c86490e921bf437c3c350fd8912117a87dc4a1086943e6183831aa07b0c3c2888361207943de2828322a1eb196426947bb894e42023bec7f10f7612d237ac6f50ef943ce3c19090a1e3143484050ef860e43b6016831aa117422c3bb50eb805a434a874c1490a1a05f2873c1e302f54396184850907d20c92871c3c50819438680a8782a19b1fc486650df8f521d0a86ec44f071d1e063c08774a1b713242e950d98646435e83b87c0a1ab07940bd50d3860e139418d432186120c82868c3c50815433e18387f1005a43363bb831aa197093c12350c98a120fbc19250c7826e427a862c7a90e15430e030807e84cb1464031833284c7098c1518264a18313b43518554a17f13b43528554848f052412350bd807e018c03f50bb813e42e63a087198fc61c6285bc3ff066542d60068009020942ce0048106848f140402c817c8487091c14d8242a163048435d847905ce1b6c7f1812ea15f12241948406a03f123c2df86e0821b0be480f4109821a005408450ad8cc640fa855c14f008605a22d4c375074d169606780e2897316a425c85a4a15313fc29650a784b60682852c5ff0c75428e178825ca1431344011509f819e041a84ec4b70972174a3e4c7670f911e063f787810645056e0a380310392056a33fc55f0b4d19ee33d84c30cfd41ee14b907b0fe5426e1759024a13320243b2c2970ee61d9284bc2550fd320143acc7e90eb142561e38608a12705440d98022a103014484050918a1a0c8e1848322a11f0c2402e83248e6f1cdc3efc7d90fbd42363b887048e6701cc399908b8fe21c1a3a5c7e30e954226295908782f642163b887c08e931fbc3a45083a0ee1e42840c309064601cc3c087ef0e0941fe0d881eea0fb134c360860308bd41ee400875c8feb051c808815e8df71fd437d87ad09311f9e3fc86910dfb1bf43f34319860e0c6283cc73120ef1fbc3c05075889611741c85073828e056a363c6b90d8d41be360906ea0e30c1c26d834d06311c4e3898734a0df180422f506d89b60d44296506b8c6e1b42834c49305f61b9a833c46f0721419635f848b0ce61b92831c12105be03b409750618a8e17e282fc6330c42134a82ec6bb0c8e1b5a82dc2c50af61b2a82cc7b30f6a1dba369c6bf05de121c3728515059611b4369855f2099415e24390558d7e0bbc373505387ea41463cf872aa09f11cc369504d8d7a1b4436985ff09e2134a378c14f007e13d411b819702dd1bbe00386f10ddd412e35f86590dca1134304504989361b74823c7ff0f551c863f48720a08b0be437450438bbe13ec297504189ba056a81fc2f50dc540f61fe8332a07713b42a8503984420ada358c6310d6140de10d825ea06b033c08546e98d7e1ba2819c3c508bd322606a810a8fc311bc22f47d18fde1f4237ac6f50fc1321e6448c8708bd40c63d4877c8e771fc439946f98df21cea043c127010d40a61ba83908e4f40a4393502f8b5607d2381c7270e061eac24d502d89e6168a069c0d3020940ae05d81f4a05320043d55027899218ea812c1b103e9408e23783dca043404c24d501f8d7e123c2e886e6a03b0f141f1501b8ef21c4e3f187128f9b1f8c3e65019859e405e35e86d2a02b1fc43bb479b90021e6a809cfe90f591e863da87a08f3f1bf43cf50118efa1ea439c500f8592400a371c6bf0dc540363bb87f10f85402e30782c30d9140262af85a08ea71d4c3f487f88ab306c40f845578aae12dc2ac47dd8a2a19e237fc6ff0fb9401e3ff87f283f3099c15581f8a00b05440a982b6a00706c40eb50018d7a0b442ce86d49fff0b547f64ffd9fde0bfa7fdc161059a07423a8c7f70ea13fe6188831308bd3fde10d8ff29feb0afc5064ff383620b3415b4ff181b204627f7cfe90ed53fb610b82548f731cc43b8c7ef0e791c0638087708ddb1bb43dc84b49fd7033c01143df878a0f7a7f4c7f70fe93f9e3b48fe590021c9a7f1c8070e5b1ed439647ff90021ffa7f0c2cd03a5127e090847b05b204ba24ec49f086e12727efc5670562117a7eec37b0749) (ReplayFast.packedGroup 6 0x18c3f84f11892604ea65bc379010d32d665a8cb708bd07e617881f884b70aac13341d99e2a01840ec800d004a00ec8a68107021604a4124825b1e22379c71e83832283450471c914f212214343c287890ec61d141dd820302fd3c468a98f10a20b0e0c18c4f1180ae37cc77291130102028438b8719202a1e1473ed1050631096e0ec800d00c2041c094810b1cfa1fc401d8e3f1bf202041248ee71dea01540f1825b013e3c4438c850b228d45360308e7d0fe23c5478983371e11431e71f83371c7939f678a81d9001a00ec8a680251cfa390c6f38e3d0706452c776c7790ec617a41dd4e7da18e01840ec800d0216092408381291dda3c5401d914d004a12442d48e7ca2ab0ed45684e7d9cfa42e402b91531be63b947758081229644ac050515380ae42443c2871903c6029285ccf0d03163b9a73ece7d1596453c8894eed9e2a0764006803b218e4534030833322c613e4083810b02520bcc24883ab03ee0dd47768e431bce38f471c838303162b2a776d0b922a6444c77681e7167d454e0c581e31e0637f41c18b3ea1732b2c85c9112a29b01848af8e311cf2020419984f922ba0154083810b02520924050871903c6451e3a0817ea22737cc1c18ee4a18f01e40ec5085a01a45927efd08522c939e68a38f0d069a3bfa718cdfd069a37da6fdc35706963c0a644d16509b600dc5a0c7c304b3405487c41d980c201fc03081d90fe206040ce8ee31c763bd428681e300aa05ec3a08719014602040618df483b301840358f1500fe030c8a681d9030239f48ab825916821254341843522892d068ab841f04b3096472185e9222509668a08fdf20ba444c77541d981ca3c541878333222e458c27c84c70342454486381d9081e32240a0813f0bee2a045e38ba5023a11fc16c871d1fca04ba0ecc18103422d0412c8e411c8638c4723868903b238f25a0cee91dd639e4777868903b23b9212cc18100aa078c85c817b02521d04084871904b209cc05181f701022d045a284191bf54536030807f0302030c78a915322c239f41a091411dd645346fe515380c20c3c1999163098e454c863c0cf218e008c1be83aaa2a73c5403080c300fe060419984f922a606848b19151191204fc2fb810904b207dc8ae89c503c6457a644c43522b609cc6445153a2aa454c02a81e302f61d0438c80a3010237f41ab8dfaa2af45a47218e3f1c7217a48ab9090a2d33f7c1df87910ee241dc8b48f0d21223baa8b4d0411dce4504893504180aa078c280817a9fbf41042f48eeb0a1a42e47ef914ea2cf1d8c1df516589b614aa8b1c5170665458672183411c7d457e721834d1c794576775834d1dc9456e21a82730d4e042424883ab088e0f8a8acc4ff0bd20c8c8abd083077d455672083571c85454e77483571dd542e602a81e302f642e405251518bd2178478c514fa122437e86f90e8a29b078c040850d20ad39f671f8df901023b9c0f180551cfa028c067871902161d041248176a2970e0c83851498d6a17fc359514786820cdc7815145a282390482e8ee8a28700bc1c18316a243015c82e5043a0864242889c4ff0a5e1f043e290770ec60c8c1dd80571bce439e1c18e3ca193150c34e86a30c12134a844c44d08aa0e9a835c2f104bd39f671f8ee71cfa37e40a481e300aa00bc04080a30e2e1c643a0817702f60924257810b018e1bba82ed0910a1a078c821505b83c6084a82bc0a3217205ea821c7890e8a05ea785d0431e160cdc780504386960cfc77f47ef88861fba1f2c3e502fd41062f48f0ca01712142d44fdf8252200612481088fef1f542d847f18a260cca3f7c447074d1f9628090888fc7140482147d98d863f7a3dfc04b22411ef62ed91128f6b013c87347b380ba43223d4c14720811e9e35c905a8f4b1af483546d38da6415a3ccc47d20b904ae090812a82630484098415f828e057a0aec14702b90c561838314862f0c1c18b431d860e0c72099c121026504be090812e825b0484096417f829205fa0bbc14902ed0c96184832482f705240bd4179829205e236cc6bb0db11b7e35d86de8db71aec36d46d78d761b5a3b9c6b920151b2635c86c8864f0c2419346cb8d721b2a36ec6bb0db91cbe3b9872e8e4b1dcc39247678f6a1eca391c7b50e451bde3b386f68e371d9c38d470d8ece1c32379c7a90de51e1e3d487868ebf1fdc3af46eb8fee1baa3c7c7f70f1d110640084408eab20043aa42198fb208623cac7d90fc91d8e3f187948e231fc438840078fde001a25ac7bf09691d863de84b488831e94220475f8f4e11021e1c79907850a5e3b182968e9b1d8414b46eb8ebe0a5a10cc74d0431001e37580068de71bcc00346f78dee001a87bc05721ed43a602e90e884cb0c3c13250958d8242520adc4e302b5407e35f901ea1230174848504f8d7a413a06bc12501ad18263608608837705440dd46e18d7e1b82372c6bf0dc91b9e35f86e682e3053c0b8416f829e05ba0b5c14f02d505b60a7816c8acf1b0c2b346d18d7a1b42367c6bd0d9d1b3635e86cc86670c3c199422382a6088a0b4c14f02d104ee091813a8dab1af436a5045891e411288bc519222d419617a9064a0d31afc834500188e640028a0c05700ba38e2898c2ab054a097a895c7150ee9029e053802283b30d44895417d8a020524898817c83ab075414e81d8a27f111c1d5513d8bae)) (q (ReplayFast.packedGroup 6 0x432c7218f1f007e38b43a4816f059a431a3a4cfcd1f5e39247e8834509fe1d247218f1f007e13d47cb8fd70066434c3ba90771d3e430c76c50c7a196400c7e68faf1c923f441a287491e9e42e40c581e3156139267d78fcd1c920cfc7e14e49a1723f0c7218f1f033613bc3a48faf0186015c71680811c923f5428785530baa431a865cfaf1c863c7c01f8fcd0182030c7398fc31c5a015c19f90cb1fa2066c873c4ef02d9432e2f490c79d2e3e5a3a4cfaf00fa390c78f803f06d213bc7a7816f1ee23e5c19a8e431e3e1bc411a8fd71d2a139401b8748a173030473950858e761f0c295505788de0dd40618392a0370f1487e4e439f2e00e42748fcd0182030c7398fc31c5a0d2c0e183830102390a7efc19d00fd3c660c18f4e9dff0cd41b28f971fa23f0c0c58efe9e0307947808fae9e1b13a4839901121f13c2e15281d69e07122488047498e9243e2780c3a11fa93bfe28080bd1c5a17a47724ef59f863e5c0c587471ce53bbe01c90f88e8f14043a34eeb8a0206340bd4ee98a1a01740f290429dcf40a41ba844307493b9684281d887a70f5c1e94e9f80b6448a74ec12902850efe20f83be9d370ba41824e9780660e0c4004e7d89321d7c3d6480187761e4c3c8901520ee39f20f6c081070607b2254c4a91001392602b90f703ce43ca723c221212938c62268455075537de806852e9be7114c22e83a69003079c2d847f78982167a3c0c49102750fae0ec83831c6102960528e48832b107c6fb40a5832a0cd478a87f700ae02941f58ee906ce3bac27f880106450fae78a80a50fee015c0ca83350f023a5c1f5832110031e0c3c287110e321d8c06188009bdb038c534c63107b520067728df32226020401983bb011a07fc0514781866a01840618df300ae3b94889803314d20c5c2588780814b1fdc02b8195066a42443c487450a1a078c0bf87850e32029407687f700ae065419a90910f121d1428681e30f0a1c6405180811bda200405247f7832a0cd478a87f71dce0d9477580c31dca17a48898df307763c040ec4e4589c2020401981c71c87023480d83189bef104c5f547f79e2a06546fb8eff066a1fdc6fec1e300aa390a6fbc33506ca030c02a8dfd0a02062c2f4904120ae1dc404087c122ca37da6fec1e300aa3c0c6fe8e43810200cc1c180a30e2e1c5480a87110f220c6404683bb094e082482b4e3f825238f624a8142900304a4400817e9c73143c27585ed0aa138ce1c090709c633c041dd4dfb88de379e1ba838e978f0bd415b4ba388da1b32294c4d70bc614a253fc23907b529a61838081070629a43ba831694d31c5400380a1018e4452491c46907b91d1e82085e91fbd177619185dd225d1c8e83b90908a630dd483341ed814644ac18b40d781be035a0ecc033229506560ca81ed228e38fc71c81d91c6637ec78a90910f0a1d8c7188bc70186379c873914107760924078820d0a6204f45d1419583da14746fd81d900d629a453f830900ae38f474b8bc7018637cc04081950e8e1c8c49180a10e2e1c643c28323064212c41f580eb0dde00bc08f49238102015c18480e701de248c19087830dde00cc7724e3d94fe015c0ec8dfb0a1a42443c487451c7a454c0768e9e9c8317541dd4e3da1221e1438c805703c6028c0408ded818637b253fc1ed228e3c4a534c181033a29a48908ee294d3451c0ce8ef48fef030c6fc453184ca29fc0768b7c84cb03c40778a6883db37ec0ec8f1503da38cc71c8e4300b214042f4818b04ca38fc3fb8acd148203c41f5813f2252390421a87710d0614c23fbc1ed03b238e46fd8e430fee3c525bfd00d0629099603182648fef062c2f485011c6601d41328e3f212241dc3e091651c7909960c5850100b209948b18e471c8a432c0f287e50e8212a43fb41ed9bf6076478a81ed16fe030c74e8053178e42e474d8eeb09fe17a419187850ec6444c1dd4e9b80a63a6c84891530f1203b43a28e9f83c605fa5bfc1ed1bf6076478a8e9d00a606840c080c316fe3a7c7778eeb1be63c2c7724eefa29e03b48a94e9f80a60fbc1f591451d3e3bac77784ff0d4217a419184350f0a12548b34e9fa29e03d48a94b7f9e1a3b9c6fc85011e0907b66fd81d91e2a018c8b1833309f22dfc0f64bc7978e3c1c52041ed9d3e3a5c0c581ec94832b340778a40978f2b340788aba96ff45442fb8bc701e203bc5bf8a811e0f1244750c2f3027539e60f1817a83db3a7c74b8ea100aa07b42ee817b0e821dc43ea87c1224a16c26fdcdfb1e2a457c8a390c69c63067471d4dfb9bf6076478a8e311cf23c1c0618ea500a63c4c19b8f190d5210d40a08281049237dc0408ee507cb14340f183e49e370a641334f199e2a38c48a64f079cf2067477e4e799c6239e478a4f058102415a74dc5010a1a3c32718c1d91e2a018c13287f122c60ccc27c8e9b00a645a403f803b22ba38c40408f0503da458478d834d1e0d3c1678c834d1e0945a678a81d900c61fc419984f91d36014c0c080c31c6202048ae905783c6415a6fdcdfb1e29458612783e4a2b7144434f8554a2af00dc8694e9d9d2e015474e8e9f031641728a6cef5066e3bca884c5110d32442277bcef703163b8a78bc4a706313a6e74f834d1d353c2e01984ff229643841924f018ec61de26fdcf0b00c61fc46fd8f01069a3c5a298c7c10a5f14c4253852ea28f) (ReplayFast.packedGroup 6 0x5aa2c1c5830b1a134a8f9c4f107b547c62328ffd0d9547be3ac876ca3db1b0c2b2845ea3d705440f751e981c218c41f051e781f203fc01151e586220e3a31ac58b0b02134a311c6230c6a134a8f1c4791f5e411c24c4faf85c23eba8f0c7270939477e22a844f0815477609891db8e4e12621d7c7ff1fca0b9c8db81310b5602741d751d9878a12241948425215e102431e80e52161475e7c18dcf067a3e7a8eac34f069a37728e9cf8d1b8a0d6c7ca51d1815e0cc41d451cf89ea05c28e6c5d103e507de330848b0dc907ce0fb82a503e5472e05a85c303e94726330901ea38f16441c751c58b8247028e1d13103e1470617c86e6a37f11943b951bd866216a28ddc2cb202d46e62d691b785ce120436e51b58a461a5a8d9c4f302d9436e26190daa363119c36551af8d76192410b90990db546b60df822ca3571b7c7f18132a05f027481751a989e605aa8d3c6630dc91d4e375875704a108be3a9822ea34b085c1174faf88f23eba3d3c4670f4d468e14981bf045d46862a481a6a33f18ac368519d86fa02ac043519b8b1e1614269518188fa46028ccc2db0db5465e3d083f48fd71d9c3f5518785a2461a8c8c093232146560d880b50ba20be40fa51938b5a1b728c8c08f0045463e0b0819ea31b086c120518b889e0e4a7e1c4811f851fa612a87e90db546263ac872aa30f11b48bc51858ffe1b72056c0ad03dd460e38087eca303191c36d517f82c208fa8bec3c5081145ee19784d2a2f3164c80b51778b2a025c0eb517585ca0b9c52d517385ce1b6c8b8cfe302612fae324865517d545be7f48772a2db091415581d2a2d70f141ed5151854a074a8a7c57b1461451e80386c8a28b1a44897c6fd10093fae1e8845e9fa3195436d4fcd81e209527e1c2e11f5f192436d4f97842e1d723d0c7a1100d3dc627a816a82d301140b44f4f81ca18f41304f1f89d23a7a6efc4ef0e9300fc0b644a986ca451a18dc0651fd506163a48ddf228a3c7c254818507423ebc3a48ddf1f860d0c18d91509e3f12a40c283a11f5e1d246ef8fc306861c1483b90911e9d3bfe3998e9e9ddb129c0bd431b895206143a48ddf00a20c6a76cc02b0e66457a74ac50109ba17a42954e73890e1b9218dc3a11f5d06163a48ddf1e9e0c6c73981851d2a011478f4e739dfe1d246ef8e7300963e5c01680730e0a1dc47a78e791dfe1d246ef8e7300963e5c01680730e0e405425390f89d2b0c6c7a787491bbe06140c68f1f1ee244bc7e8431b86363dc2385c02906a643e218dce951ce61c2c7e887491bbe00a40258f4f031a453c0398707202a0c6a385c7491bbe00a47a78e7300961c2c78f81851db23ebc2868e790e86431477680728e17066427784a90a1e1d246ef80291e9e39cc02581891db204547d78fcd0a1a1aa43da85550e860cd43855169808a44ba8b3c4e91ddd458602284f5047605ba8a5c4db2295457e26e8e9ea2bb136c8a9c0732297096438351258e960842842c4ff069200ac26e87c89fab137427d85df210a3a7a721c027009601ca18dc31b1f2d12a625487050ee23f5472187491bbe3d3c716c04f21a912a63a48ddf229644943a48ddf095238b401391519c8601ca3e4c7c900e544968928fd1229f1d248a78dde87f30fec1fc845e895344947e887491bbe12a48a7c35b1f851f461bf83188953453c72187491bbe02fc739804b00e602fc7398fd5224a3f4427d8e430e0a43143e887c70bbe12a4295514f8e9245146ef45dd89f617728a6c4e921f144963a48ddf224a452e0278f4ea283070c10851259f861d246ef9141224a45160168f96a2831d246ef834f1f2d44967ea8fc30bc2390c3a48ddf00e61c243b19141224a38b28a0c3bb07063e5a1cfc39b073d435628390d4a24b02fc7ea87491bbe39cc8a08771224a3d3a8a0cf7122821d246ef804b1c861c140398eff9f2e1d2477f8ddea2831d246ef8025005600a478f8e95225f0664277912b846a05ba892c5070f69448e1bf912189d20c6288ac33d0645444e2749104a21b14140139080a1fb086c13050f780e642340bd50f38a0a420285cd015062d3c663c383229e0b144c35483610aa93b663a48ddf0222045476c90b71f993bfe1a78fc29ddb0d0c7e14e438e92377c0c48f4e8e93030c3a481811ee23d3c7768ed900b206747e88501032e3c7c716803103861ea439887711cf239cc0bd81e51faa1cec3e18e4307423ebc7e18dfd8bd20d0429547499f8638b47768ed91f2e0c1c01983830e920304739808100a63bfc0318faf1e9e0cdc6fe4eff9dda3b64716910f00fe3a5401f80c91e3e051c0e180070e1e02323a4c749066a0d8c1b38faf1fa2016c2f488009ddb38b43a48f971dfe0cd41b38fc31fa20e0c77681d89e031d8c1dd4eff9c5a3bfc7cb90c3007e3c7c0ea8f1903863f0c1c18397154d3bfe7b88181032e067478f8fd11e9e13740e185011d3e1cc439a873b0ee21d2c3e190411ce63f0c2f4852b04220d047804ef580aa3c1274fc031038641ca724c367007e066c8614e4389b63e5a3a4cf4f0e92390c85c8fd11d3e3bfc77a4e438e92018c7248e431e3e432e01f807ea18f0b3480150b99c921d240318e431e3e00fc1b2807e9faf025c1cb4e9f9c921d240318e431e3e00fc8864e499c863c7c0cb8f708e933f347d78e491fa20d14061874903023d3c89090b88e93))) (q (q (ReplayFast.packedGroup 6 0x47de26085a6a17301cc85c8706a3eb003c00884eb055a1164864c5ed0abe153c8648552a0bb0d0c8404d838e861e1c1934c9989ea0f8a0afc15f23ea1ce23fac7f50631236e04e8df282d7114c1d3415b82b6236c0b58c21007e0a7c15881d71a42316482e8d53089611741ca8383135105ae0ad88db1a42316401291f7197a01140b58d7103260d5464c920d1a7a0e846c185df09f63b946a9520d86aa480e0c991fc9933056c46d8d21004a31648fb8cbd008a05ac6b88355032632147218707202a07646a9416b9a4236140b58c989b0b06246704c999a4247dc65e8c9924061c1c382901520ee434c6c2920d1a7a4244670520d89de144c90586a306c215540cc8d02a407045408880731ace329c02890b71a7947de0c78f1f0e7240c40b591131aa505ae1a78d5282b70a7c15881d711b6056c0b591f708ba112c1ca81c7240226a28fbc02517f600fc01e8c4520ba30ec9018c550a1e47dc905836721820674620520b889611641ee520789da1a8c2a7520383221ea439c90311c6631320b5c16b24063124035839302b5480e0b588db1e32480c1a18c4ca407009402880730e0e40540128c4509c2480418c4d379a6e3c660c48c3c9a6f42042868c3c8f9301442f284d703260d2427f87c882d701ac0ad8d3702d60e146998393874203120b5cd3708ba112c1c9816b00d6056c14f82b103ae031490181c700d63bfc58383a106d93bfe1ad83a11a7134de22e844b072605ac0e3806b053e0ac40eb831f24023bfc1a18d369dff0c7c0358d4f069234de1b68b0682d7056c46d802502d6138c0c78d3700a23bfc19e83431a2934de03580c50742063c2718e9f0e7240c40128f191a210d1e1a38d3306b234da1a3c343068e352a901c3a11a6505ae0e3829f0562075c22e844b02d633140cc839513520e1c67b51f7889611641f151dda11601ca0b5ccc511b60a7c15881d708ba112c22c804509de0e548ee816b07c547760e38cc919ee06249014e45870e3912579c06b01891f6e3e790310631056e15882a702b602d40fa415b91b60a7c15881d70fb641748fb85db15e6056c60191ff23f632c2716c47b23b9056e57987db23fe38b414f82b103ae236c3ed91f70aba41742ed84e302b61cd43e6857d070a1d2c90582109c5b2bcc14f82b103ae236c3ed91f720ba009461d8bfb09c6063c83987310ee238b461e4af3853e0ac40eb88db0fb647dc82e8af31876481c0c18c3ca40f138c2ed855d004a48348394af38896117446d8395053e0ac40eb87db23ee176c2ae905d15e6481c271815b241b1cd43e692010af9481e659838700f22a9a579d20719660e1c57981e51961481e0c189a9070e33328fbd05d08ba112c62e8cbf23ee0e546928387154e060c6725203870e2a9a8fbc4e318ba06040ad8739206231740128d251e330e1c18e47db853e0ac40eb845d08960e543ed8d2518ba0e1c0e389a88fb7112c22e839511b600fc012829f0562075c2ae85db1e3247dc5fd8c3d03121f6a8fbc1c723ee0e1c27087bd15e61f3c0f29031063230141a78cd4a3ef071c6068ccd03ca06245524f198bb600fc01281811e32071c8fb8c0d199a47ee0f28507009e084439e817aa3ef0e1c27087bd0f9e47d6818831c9e3306042ed855d007e2fec61e87db83ca141c02787db02f5236e14f82b103ae049415381271e3247d40a7920700460c3c90691fb038e31746228c49187a47dc0f885db03ca3154473819b0a962fec19e88daa3f70ac41538d8303e233840f2881ea3eb3c6414f82b103ae0a9c8fd81f120ba22c48fa92031b06079467052039162480c1c28d572417079466a51f5916231740f28c3ca0bb41748fa8c58a0bb070c0e38cbc990f321c0f381e319c9321e22e84530896116463681e5190d3c6614f82b103ae117409282a70896049c78c920b03de483c908814f240e008c1ca830f242e30f46198c451892015482e833b067a31540cd8bfaa42f071c90b88b0a4230a9c14f82b103ae482c0f78f1908ba112c90881c711620e5490bd203070e485666681e318e5484661e8c331876078c0e288b0a41b0a7c15881d71e32117422583932419483e22e844b24220e4c907521388a60c3c1d35207824a049c903521183024842905cf19053e0ac40eb845d08960e4c9058181241e484661e8183031630ec8738c54a417482c907c1c72419482e62685e7241630ec0e2920da402480a905c3a1189231340928127029e008c6229201066e229449d892100fa152c1b65209a11a01ca903c16d029e12f4011520585b20bfa901c125024e22ec45e8022a40348041c283811889480662683871a2947fe8ff8183031e30128ffccb10312300a8fcd1f90322062c65851f99976060c66e4f19824a049c78c802323f234828fdc45d08960e4a8fcc29f0562075c0a78cbd18b2070c22e844b072a47e445d4f19853e0ac40eb8c5908ba112c1ca8d211e3247ec65e4f1999c20c3c69e850d1a4200cc25e816d03023c646b8819b18420cf48404f19830233841878d3d00ba1434690833b09b63c6428687c71bfa354a8fec4ff210147ee0e188bd23f30e0c6a951f798ba316426b829f0562075c09282a7024e30f40f881e51162071461d814f004631141878c4900ba0cec3f248b1824a049c45888af004547d60e28c3a825b03bc09647a588e20b3c3d2416b846e) (ReplayFast.packedGroup 6 0x114c06083a6811b023460a82131a66409c1df8bfb19a90efe109808d1a66305419e8d14811b084c04683bf204e30e438883831a2233345fdc18921e11c4669b8c48877f02345fd8383181902361df8c2e800b0cdc01983bb1d2e1e4c002871101192cbe22e9067220d264e14f844b0a9e154c651819e8f7713ac3dd43bf84260efc1a1834f1a211eee2af85ed0a1e32842d043bf84260efc6248f1900a2409c62280730e0e40543dd8318877f0efc1098b2f02b61174158829f0896009c4c98155031e186c0e883911a22441c8868d249327084c22e8453089611644c98cb523fe014401380730e0a41dc62e4993804e084c22e844b0722318468889930302334402790b89327264c0c48cd098c3009c0288c610f121c34039818919e531861df8213165e01440138c6118d242441918f17199931a68b480510efe1c340398189024a048c6478111022a327466c9103020e33b41f3850916813186028802718c206246644c61a17233da62ed091196130260288fd4965f315460e8d4f1a722cbc1a1845d08960e441b68a02965f0e0c68e461b869e444c634454b8a9634641a78d4a8a970d4c1ac8d14872712048b9421385620a9c8428213180a152c1c981f1184a07946028c1517f61174153844b055a0e44606834b0706306481e90b71856099c600824f165d152e1c9861b0426301460a908505620a9c0f88c2503ca178460a8bfb08ba112c1c88c0d07062acc59f854b1691186e109908502b613ac2258459030247fc60491691e0a0f72109c15b210a13ac1098181031247fc66491691e0a323c2adc11519b1084e842851302b613ac187845d0562049414f844b024e084c61e804f0ab60e448138c4500e61c1c38290150ee2435462e855f0bda168c2cf81d1029e434c01184d318c2058c30d8e388fab01cc84690d48ab7084c626834f1889084e8428513061e43b419a815b08ba112c1c8915d22be480c02781e521aa1cfc3a0873b0e96084c2ad834f18d23c522adcd15196617848a04213809e43543a087d50e96141c0f2833509d6049414f84530896049c091814f0046483c2ea82130b62084417e855b037a050c2d384a50da243040cc8cfd069e34ba907c33509d6154c0b185a30972156c65085b10bc2352c1a98d14a40733541a78ccca2bf355c1a78d24a2bb056c27582b1024a0a7c093855f0bda168c2a981d102c6053c01150eda10a144c0ad84eb061e11741588125053e112c093839121da157c2f685a30b3e07440a7802309a6058c71c91438c361b42876c027061e049409390ed029e008c022915d009e01cc3838705202a1dc486a8d571a4a450c64d515da1da049c092830f029e008c022914b991e044408a8c9d216e3362876c02721da33546668cb11e3e444e8089112a1db009c02780730e0e1c1439d877121aa32fc78f8d24a10b0efc62a8c1d1a9e337484283931ae942160278189004e43543a190c500e60d3c68e5027804e00b46224ed9a04e1682389c7130119328e35286d099430a7c225920e98ff00ac0138c3a98d3063c78f4c518332302261ccd2f067a35121dfc3bf07d70fac1aa835b1a290fae60a834d18190efe6178193077e0fac6288c4d0bd230e21f5cc2f0326009c1f58ca30bd234cc68a805122b90fae1c9845d089631fc1c88c2f18d20efc28e83eb0bd2328468c837107062efa650c3bf185e31fc1f585e919410fae6a58d571a2a177c1f54c7f985e0efc8768ed9210a457c63f5085985e064c78a85e9210a32fc27d8ee51965421661790ed07263b62634cc2f077e17548a58c6919453b660c9845d08a6112c22c8cb51db23f560278cd09abf34448428cb29947009c0c9851d08ba112c1c8836d1946356e8fe8d109947009c6518d3309fe014488d4ca38706280a634cc2f077e452c092844b08b2049c1878c6918fe32e40a78023008a0f7263fc1931db23f540258d69074231fa634c15b077e30bc8a5851d18d217da650c30f024a049c0a78023008a0fac6498c95a432044465043eb861e064c1f587c3202a32540ec81112432328a1f5d11f07d6355a634c5d522be0c3c01381930abe145c6348707218a40543e38cc5029e13cc2698d2f03b2459486984fd1ab617fc6af4c95824a049c0a78023008a32540ec8c9298d3009c7218073009a4864634515f83263b647ea804b009a48646548c69874231a28a5c5d50326314461cd14b22be30ec0158c390e0e40546228c3b0056137487c4c3980e6013461c515f8326452c1878125024e053c0118045186a044461cd2191871452e62484ff00a23114016911ba2364592876c0272405421602890848a5f117422983a48a3f06448af43bf9a5e30bc0c9852f005a452c8768775202a41dc3e1911f077e45942f4851f243e334420c8b408a3f013c03943bf8a5e452c87690150f86447c3bc876309fe140428f8cd1077e487a8a5c02d22952d0602883248a5f2d040c992210e0e431480a87c7243a14ba910cb410326136c87690150f8614bc88f906d215217a42808cd1243f31346ab8e43074231ea5a0cbfb1682062c6024b41968214046024b418066136c5a0852ca43b136c2f490ef182929fe092844b08b229fc071521b89fa1a242965219824a048c1ff8106a42f05940e850a1824a049c26790a0a42307643bc876307060d341dd520fa40e1b42906c6290da1)) (q (ReplayFast.packedGroup 6 0x1c1c80a914c8ab73474274802d02b6049c03982110e0e06f480a87d1013508d611a855b005a34522adc23518121efc11a815b0ab51efe66a804f02b60e8463d92090f7d315602787e48ab701ac6ab84fb0bbe33540278ca2846b1ecc62a8041001208d4604815b18b201cc027804d191e327490c855a98b31ecc62a8043001e08d4604815b218a1f1c62e8c61218a1f1c3839015061e056c0448ccd18b217a42af851721a6459467484fd09e233b42ff84d298c3056c86287c71d2931766598cb109b617a4280852a98ab08d4604830f02b604940938c5506fe317463080730e0e1c1480a877120e232cc666814f0f7e008c0338c7298c304940938049009e008c0a78cb098bb1ecc11a8c5502b631741bf815b0e0e431480a87c720e23a546664c55981208d43d9815b024e026c0de8c550f521ce48628c5d80e6013c02580bf18d9315604481270136073c0de815b196217a40278501187601cc65f8705218a1dc43e387bf22ca315211ac7b300d60224012802d005600a411a4c55874231ca11accb3192613cc3a581cf02e208d40d24c098f66056c044852f1812009401680291a2a17a46af8c9309e6073c0b8823519ed30266048c551a653026604815b18ba1c1c0398051009602fc63b4c5d82b6022422e84530896116409390150e763174838837f013606f40e787a918aa32d262ec15b1ab53026044855f01260254021804102b631743838c0900e531760ad80890e7643346498d5f1966175426e815d0b4608ac2788d2898ab056c8fe4c3d837a026a3eac02521011ece0ad8c21194e31843d98c3d19a2443467247b382b631746538c2118c21f54813808d0092056c03987050ee23bac0f2808d0092056c28080730e0a1dc4894824920ee0a9c03284531a8232a464387b3064a36341f38d070d421b9c33d47d5811a012462a8cdd1aea009c3ea4ca798ba30846538cbd1a72315466e802717f532f60ad8c2118ba329c65e84ff204e420265ecc211a89329e66c8d4f069234ca642d04d08a60a9c37247b58a1a1ed2630cc6106920d0c6a74c619a720d6c6994c5d984237ca62cccdd19ca447c6664c2180d6023403380c4954b4084365415b811206040ad8c610e97010c3a5415b82b647fa46dc67304cd1d2e27981cf02d91cce092812715491c26092812709961334011415b82b612be061808c82b71174229805f18b902260448d5281e7010404d408982b632f469084e90072112c22e838f01e632140448c590e1230841a7804b095e454a384c2b1053e049c01d81d3013512be0ad818f1979084627480390e6641ca0adc08918b20494093814f008633840ad8211004634841878d3d095e02f4610861b805a2fea257c08918b2049c021845d024a08440a79213004508460448c590422236c05f8c84842301240ad8ce101123164021845d0896049c031806718423214690838f005a026c0de81e303121d1c0398d710e0a1c2427785130ee21d2c0bd82110a1617546c48d030d3e06642a8415b895e186c031815a8c37022462c8043029e04940938023061e056e69083371a7903ce04480bf18b102266888ce119e630840c4861b19e630840798c85011234dc6b8815b004e013c039870520ee1dc4091806700ca34f46538d030a1a43a4192819901ea25aa69bccf31842009c02780730e0e40540ec8d208c3732f430d8d209a2333cc257c4af1841186e6798c21004e186a679c0f3190a022467940f388ba02240798c2108a602741d3806302b503ce670818901e612be1a78d2081e702040258ce1095e329c0138e430e0a078c07944af99c2009c0258d851a22390c3838705202a34dc3b89129049212ba69bc4a7220a3482688c34306b60d6469e8d71216e359a257c70520ee049409190911a7a01a408240f382921c543b8817b02ee027c25780f3000d33f6240813099e7017c0ad4cd986863bfa664c4d7031a14aa651c3eb22363452650cd5721aa3352643cca9022635a2635cfe705fd318622e8453011a318462e80c498d30d048ac4c61815e023262ec063074d313622e8453075531162408fc31fc6418a619c08d186602bc5ff4c3b83ca444486a42ad89d6005c00c82ad08b2143c8644c33813a0312597c50d064d2ac62ef892c916300e427488b11e3d2a9625e84bf004522c680883188e6b147c388d1250e6900161c18004811b313414f82b118ba0744388815b186602346438b2f077e22c428f87392062076490a48b19902078c66e43bf9962078c635408d854e0ac40f7881b0e2230cc15382b103de0efc14f8c5d03a202340ad845d024a112c0938391156222c40118c3b23f22a940e18cb3069a32ea552c079154930ee22e845318752ac638882a7056207bc1df829f18ba0744046815b08ba0494229844b024e0e444588023156247e461dd10707552ac603d8079156130ce158829f18ba0744388815b08ba114c2258c3d186630ec0c183ab0722311463091070e8e3152630c45d08960e446229107069a31520b5c45d063e05aa62ec08d08ba04942298127029e00fc011830f074e3136060808c91630c3c0468c491a220e0c060830f19a20ac415381ef18ee078c46e4711811a049409383bf1a660c3c388814f007e008a388ccd5189a0234158829f054e074478a81c3030603040f78c7b03c62a9403c88b0877f0c7c046821388ba) (ReplayFast.packedGroup 6 0x5360a68218978b12045e24a7f85c229fa60cc48522011f4624287d08a970b3c2a54453891e114a60ac35321d53046030909e981b062c82049938922264a604c19b1bbd30161738fe50ffe12045e2812f0c7a03942054c0388c60ed424d4c0189021fcc7f287ff02622ffe0f391b6978b0b9c36d4a7f88fa3f424c9c2f7017604ea44cc47909311f560808f068fa311ac25247bfa0a604ba3ddc2a50532074a3d9c47f01de04ba3a0c47b0d76126c82487ab0b563f9484d809d02611c2624c90470db51c0e17881ee8bbb124c17d86e48ab7416424d454b8c561b3a297c5bf20d1129e155829b02c2074a229c5cb0cbe1b82225c59d209d0fae3818130877f15a42fa43478cbe43d2156c2fb092641a437285b921e9096617d8f10846b40548b341cf89ae44f20bdc46f06ea406a0bcc5110d3a15520b5c0612069056e210841f08322f12093c4fd0d0a14b2087c05d0bb902e601c8258813344cc0bd404b81121174158812508a60a9c093804b021e05e460c81cf17fe305411a816b18220c3c606834b180a07bc0f182ad0132236405c80228133012c0bc81cf02d6304418782350112049409382ad0132053c1a340998096043c0bc816b182208d404481cf17fe30140f182ad2416056c19682a7056207bc04c8a7f033d0d1e1968022855b1174229855b075505ae0e7816a846b043c02581791832305460e8357039e2ffc0ad8c050e8e30320e7c04b02f2073a109c4e9068d043e08781798426018c257410f8096056c11a8213181a0d8460e84db182a17a419a8c050a021d1c8b28bff0f821dc41d08067180a140419a8125024630943f281e500b205e41948c010492043a11ac04b1866022411a8c1d055a300c628874a855b012c61980bf009602241098235183a11742298bff055a1eec1d542ada16e30040298089181a00e4274815b037a41cc3988c050ee239e486a850b184a30ac156903c846b0fac0258c33042602241df8c1d017e1174229844b046a0eaa225cbff061e1174158812508a60a9c0938c0503de078c46c8023055a0eaa1dfc04b18663054606815b180a02fc3a38bfe8427084c02587d118650d1e01c87d4839f02fc6194171807213a48394099824a049c44b88990045012e0448171009602641a3833509d601ac0e785ed0a1e30e43dd85530a9e1efc04641cf8a5e02660b8808908ba0ac422982a70132023403381ef01731d041d54099817e012c04481710a260ac422982a703de31342af85ed0e82174c2a5903d0dc9012e02587d10171012e05c80bf0132013c0258c6c81330c3c04c8127024a073c011814f0e12428405c81710112056c22585ed1a5e053c04c815b005a01cc3838705202a1dc425387b306fe448418c83bf1dd91ece0ad809902e202240a784a7005a01cc3828771054e0ac40f7851309d601ac093809b0b3e06f44c9821106520efc44b817b02ee153428582490cfa3302253c1271962129c3d98210839f02e40b880890132056c15882a7024e012403381ef0e82112c3a581cf0332026c1bf8cf7005a42e23a0c0170a260c3c275855f0bda174c269832d1812153a225c74108963454650802d24111d060938cbf1a4a00ac1088073037a1c1c04d90152245112e09385e1089606f404d837f094e43547808740894f32c4666802b23ba4482225cc3b1962084466640b99842056c225808d20ea012400b8019011205c42758c49004e01cc382877119a243546a0855f0bda143c05c859e889705c422580270052129c63f8c3522d23102225c44b094f0c7c3e8444b863e02240b8808d0032005c253855f0bda143c62c80b98172157c14f844b190931660448171094e13ac2af85ed20ea167a253c15b17f6129a61cc017003213ac2af85ed0a1e134c2a780b91813114c15386590dc902e622e84530172174a3eac319202241ca3e8c45d08a602fc1d340b981720e9a3dfc6a9039e067a3d9c37f1879156e2898009011a0ac415387b3074207ba08ac0bf0119026604c811500120234044817102b60ac4153855b0a1e1ecc385c0b503dd156e6668cd1067a0094253d0f319c90266027811500120234012808902e2056c61c84a70a1e1ecc0ed80990ab6350c28590f68ab7143482140998112056c08a81711872129c2f6850f001e13ac008855f0012023404c829f08964132253c025009e01cc382877120ee43548488d40846b143c8fa4115801202340b8808908ba114c289855b022a0d848fa8234822b013c289804300820094004808902b6152c08a84a7191a01cc10887070e0a06f480a8771224243541bf91071935129e2a5804f008600940ad808900e61c1c38290150ee24354253870b063232e46b4837f042206f488344a78086056c04484a709d205ec65f81db0f67003c00884eb053e112c2af85ed0ba6321404cc59f013216822adc17100120234020914a846b02fc1d541159926045464a8d1882e301ac0b883eb02e234741a78d4e82e3056c11a8cdd0f7e34e40b8850d0fa905c611a8cdd009e1ecc68e802d00d6056c044855b00e632ec38384f30e96073c0b89015034a08dc8698d788f7f08d466e804f0f663474016815b0112049c3df800900ce156c640807319761c1c38281cf202a1dc404d8e7906fe3c5a3dfc30f046a1ecc09281270f7e32ec0a7804300451efe11a8cdd02b6013c68e802d00e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba290cc5870b32320277fc2fb0d7e048c80290170b0e3bfa7cbc2dd1f2d485628e806b0345330620c8cc0a427123c2698c810b961ba2303c04101c50f36177918a8447181c1e682229fcf0b9c7f3520f85e235d289fc443227d43161788558a12f0b6c86246df85c21b7c32a80f1212d47ae17b80bb23d548367f287ff19c9482e16492098b2611c480b5203836202ec38151fd8a9a10cc1b851f98576469a36fc47d0dbd47d63149000a3e30b0c63051dd829e06828e7c2710609470e238920ca36312dc2e9514d81e245328d3c2db05fd468e3b487ff23010e4e324839297330b5416d8b98a32703bc08c5151834245440d2439385c204842408393235e02740d481eea31709ec182518985d209bc182517f8a26134a8bdc4730b2244d28b9c6290d9945c6238904ca2cf11c4368515f85e209bc8af872d100e2f148db863d0b56470a8afc26f05ce120467e812f013a03948acd1590e05457616f8fe5025602740f751598556428a149c2f50525454601f91cea29b0b8432a909714fd3b662788ed8a27b13cc89e404383a6010c277816ea29708848a0c61d212944f601f816ea2673f943ff8cf7055633927bac5ad1ee9449627781d4a2470f148914ce585ce3392891c63d081531ce16f8c72a243183c7bb511f85ee414a12ac0f508fe09548c4812ea23713b431d461985d60c1230ac62d09a512ae30c84ab0c2932162e38c84a22b0b3c00886230482011411f511389020b9c0975111859e18dc3674cfd85ce33f2886c0e120454416237839508aa0f8a7f3c2ff1fce357a881c5c322012f6e2bd8bdaa1eb0dd42e883aaa1e313bc2768242a1db0ca46adc4891ab5434e05d90d2951b03c40768a8ca1d716ac04e81f2a1a7170c0f944c98992130433e50cd884a0f1481150c989e21682862cd190db942e61bd901aa14346dc173848122e11b7e32a86de8b9317242e784d2a13f0f14212909b88de0f6a846c17b09714216275855109821682840c0fd01ee008a829c0bb03dd09361708481178a0934097504f945227a43248a2ca06711bc8194235846a1f0a824c259080a0ea2821c3750b7e0eaa7e6c64d1f9941063d083f0a07b0f3422f50358e561c8408c502f87560ea41bd917aa04f1fcc3654cf789020b9c7f287ff19ed409617a91a6a04308f427a8240a02318f42064ffd80d2042a783c3751e0d31de10d8c769fe71cb414b4955847e13cc4aa41178e561c8408b4fe388e6164436a4fd5a302201c39687b283d70b743ff875503d61d727e8c48d02753c7e24891009e33146433c4f1785de0c12788c5490bf13c3617780b69e0f0eac2dd8583071d3c1622b844907b939e62878e788f7f11fc3df47c58f9a1f12780c05f03dd3bfe35e85dd20d2124c28a8d289ddb4544182403b859a059401d4eeb891e1b9c37285c51901341e31e80e51a0d3b960c981891e5532c6658872a8d1f201437e868e997b182c11f461f8796196c30f8cbc9967466c65984d29a070b9c2408d03236d371e19d8dc69aeb0b9c6ba40a7814e1e0274bc631047d3a5629b84d29cf314443744e43865212241d24b5796622d3c5ab8a5f1c7311fc1738a7f01ea340a6fec2e52301354e6a980610215377e28a90db0cf100ee01d81d09b1b18f436f4d898b5646dc6c2c8070e5a357a6bac1b103de156404e85ab1aea33f26bccfe3185535d67f191b69ae3198c2ee4d438362350a6b4c2f71fe5350e17b8d429acf03b412a4d5f8902418a6add0890811355e16a82fe8e6f1cdc30b4d53843a033c11e4d4f857e1b226a5c5bf0dd110f621e86da9a87170c8154d41857a26b268ec5930a951b662d58d1c83d707ac36c4d3d8c7a16ac36f4d3982c2075269bc59503a90ab683485b305590cae195836a9a670ca41b54d299ff2413205bc5bf016d349624791009a4316448274d1d813a440268ccc7b1011344619483a89a0f2f14681cfe3025d33de5e28f4f025d33ce24885c301764402676c1b105f217040f84ce98b8241a2672d1b7205e33f2670c443231532e62e88cb899bb1b0c0da82b68c5f0b340b3862f047d33662d5809d1e0533562d585f28527198c65f40b7891e1b9a053c0b7014d094e2a48161034107ae14981eb04a533467f486ca999b182c3484cc985b231ac3d94cc181e2046265fc48f0dc92e46155829d047d29b65c880ef14d932f610f860892ab08fc120804502d9254e4a9895509a52c4e2b98b129977119c5094cb985f232d605d902499670dec2b34c6d88de31b41ed4cb18e420472640c671190132a6237838e994f418c4be4ca38e4a1fb2650c161034532761878368993712ec25b867c992b0adc80281b509a5324e0b381d4991f31ac83146038c06134a253c4a71fe506ee0728254810b02140dd4c8d82ca0752118c231056d321e24982fb0dd132162e684d2990319b42694c7f85aa3ff263dc70105fd31de17982b698e703d423f812e98db11541c74c618ae246c262ec16d007e0dc262cc21b1841199e32e866709a5085610a82408b6b16d42dd84d298a312241d545b78b6e16f426943e580ba0f92626c6bb2091043e1a0810e989314046644c41857e47c261cc2c1234530d627f8dfc98670d347724747869a1d1a615c2e52325073e27d81ce824f13640934c2580a24452096c47f02593086166917e983b00e478643c380aa39e210cc30d0785) (ReplayFast.packedGroup 6 0x4f4038841d082e2fa454b86690cc20f845cb8bf101b2045a77cc6cf02822fbc77c841d18db01c46d94b07a5562c1c275853b09de150434f86990d3a2bac3678c6d22d6050458f516b9eda10745044ef987c200f403f8015007a2c4c0714eed88aa111c1ed4db7889a1292589c2c724da0c12585c41d1f692c266db818f1df12c1e34f84eb1ee61a7458386990a8213bc2758eed0ae62ba49548b131616104c8b58b089627107420b916b16312c1e77684eb0a7613bc2a0869f255605042b9857116262bac20e8b0696272bac58952ab89d61a7c7b94eed8d3e1a747b64aeb85923bb256dc69d0d321a7c2a0853b09d6150c5758c6d15b52ba604b81d495b7050456d8ad125562ba256dcadb0ae23dca56dcacb25562b6a575c69909d6150c2a0869f0d3a05043678ad515d64aae20e8f6c955715d455552a988d64374252516b88de45aa367c2cb0d9d4a9e20f849ca3e703b416f823287bf11a421183dea23b47cc2cf86c32239453610b914ca54b0b6c63d849aa5470afc950c89918f731ec3db529f8b222bd294dd29b05fd4a761658d20a53744cc3b7529985f21b8a2cbc5970c661b5294bc2e723014a5615d82fea1331aec0d590991855104623b841109314a4e172870884a709e41294cb585ee32d2634c05718d11d1e0c587468c4f0b443134cbb88ca32ea948c2b1009615a414f81d6a51f00ac78a474185ce1d021d7c481075d46be17091ae90030cdc4004aa588ca2a92946c41d13e54a2e16a8c4098030b5c600518588f2461424c528987fe49d2943c2db05ae0b5459b5201892202cc880441b88364802942c2c50d914a0e232885ca5031e9c4d2527f924e241c49a8e3910ed49f6009800901353c9679281891b5d2a4e23c847b08ee2a4a93dc451074d49e616c87b2a4ef1224204527580d20cca393c727093549ce20f841d17a932ce26981b5196549c616786d4a30b46143d5526f88f24662936c2a3053208fa930c14f24c149ae16d8c4ca4d30c3c933c45108b60e9206bc3c901ad4996038811c9fd7087c7f54c77824631da931c593222149860a881d2a4bf13cc2d3525d8f2a195a92dc5690095106e20d8980a4b31e9c4e45257838a070c7114bc1883e2f022adc4790ab5495632489e69dcb118c8f14a4988862922384c4790e1136a67729255031636a292acee51b69494e239838ea4a30b8c119524f829e067a10ec0950045035e10e80d6a49b12fc26685a68e9313cc3a451f7896e47da925c46508c628627f5c62521292f2620f8413083a2f2211dc3dd04760f6a1eac3d51fd532561668c94a403107c5055171803e0412044d201011145b6166916c947f45c451f5249857e0bfa8edc2bd057e26ca393c727025d08ce23d91db025d08c61198230978f1afc10d8bc695a7107c20e8ad2a48f13ec295524588ca353a5d7c46508c62eba7a4c1e703c63d2252cc1731e4d292622383a4947f28fc52c81fb1491490e7f487a6a2e70b8c7165171a2e228f40fe8a3aa2e308041038a46a2671d9c24e508d883e1a52672c413083e2ed2653c4cf098a19f25a7c7ff1fca06c41788ce483d30b8c09081e88c2b187430a4afd8756117c1e385c895eb11c48b94a4f85c61eca3adca4f0eb6289c57a82eb15f92bd657a899695fb02d483f4af58406270a527ca270eb6293a546c47120be1b4252fc5cf03e5293e4cb820913591d6e4eb813d15ea123c17786e520aa172c2e2810d144e2d3c527875b0596212c42391708eb728ac4e1897d0c7a0b8c4f48a291ace1d5c3ad8fe90e5a1dcc21b8ca6949f18f417781f7079a0b2452f81ff15fa2a345274b4f821a289c8c482c9169d3dd620c8b5781de40d43d94af5945a2bd409e827b04de3dd45ab504f85c248a45144f7592fa36148278bc496af09bc4f44af5a2662bd451682cb060a0bac09e8f75144d2bd6513813d211a0a6414e829f05922bd405a81f50b5628b44be91b709022d5a57acaf51459423618282eb1eea28b20f4cfe50eaa1d7409581e904a13dd64be848116ae30ac4e14b57900e1cb483189e895eb25f457a8b5703fe2d5257ac48115ea2bf46c28c2a96af15cc7ba908d16ad44ce8c482e9053a0b243859132a483401c3655133944e2d3e4d681ff13852cc610b9224965313ac27886ac94bf2ca452f8b3122662d3a546c21704aa2c62536ca8d14d9489e16f9226a47f13d431d51a984e644c4381410b85f635c40fb810a8c073fe4301845e8c4f166431386cea2bb03940995133842e095616f8254a25f04844be5009a25e1a527bacf7520123dca882c0ed22b942ae16891c29ee30bc489941699ee246a48558169220948f67b891a90d9d045e170848101da045c097523b8596473e17491cea4730b2c8e152238ae6488a91bc489180910f6080899283d71ffc35d843d03d548d615f86caa45b196c91652338796117a918c65b0796101a917c65b0cca466a916c6650b0548ae0ee8250a0fb146483e52299abe1924913c72b0eb2359a912c1ab05821baa911c60f0d8d359e10b8d669fab0b9c7ea51b19fd23182683c2f105ce12048518d0704bd4236687908d1ee54026804855f23612f6e33484270d5d2c7e5898bdd164215d45f74b13963e15c45894b1f97b62c7a225c2d10895450e1689142a4430b4415b4e958a7e3a5290fc1e90eb94876279859e8dd30bd424792130b8a)) (q (ReplayFast.packedGroup 6 0x313c107c6bf1afa19ec1078cde80032fa40cb8c9122c2115c22483db19961ee4130826500020e0418a90150f8635fc55dc4ff0bc64592000c19722c2098413287b9157633ac2798d73186a1f0c3e0901520ee000255dc1971a0a1d2c621426589b613946bd4261832e458418f8c4f04c2316c60b874b09ca361a130d16909de1ee40cb845105521afc157845706ce392456b910f02f2103402f8261159a04ec55d82650caa32aa60bc7b9032e316c3a58c171845313e27787b9032e1b0c36086bf029e0e0456588a515c610cc21284d315be2b64288893097d332445f48d5122d233fa60bc051005a454a5f4cc911a56355427f819722c2357427287b90bca14ac3e1901521de2fa46278c169a57065c2798ceb1a1d313e0618c4e97d300cc5f44d1b8b3e17b49334c5b89de1ee436186bd17fa316c016859f0bda43cc62f4d17863e499a648c44908ae0f8c7828237192132762a38c9c800343e4000912699f3347c8ab877520ee424466f4cef8892115c1f14ceb808a44aa66bc68519ae35aa66dcd7f0d0a365263ecc7d19af065c8b08f04982b062467a47b9982a1ee466b8343067a345a66bcc17066e303a3dccc150f72304c689834f1a69332e0cb8ccb0e96116c224838e9997116c2248390982b305402f84510f72116c1d34c15866a065c86547b9866a1ee460a819721791ee63dc8b751a3e1ee41ad8d168d4f1a0c3428cf90d4e34aa2ebc55d0bae15f260acc0f0f731ee41a68355066a065c85e8c168f73065c5ba87b9183e0cd485e4b75829e13bc68d461b8d821afc28c8b7489b300b47194197832e0604687861b09b2301c667812719a6332c3e190151829332e26d8c3519ad305626c861b032e301c6658cce824f0d5460a8cdb046e33ac2968cef1a5a049a296c6c10d7e1a842964c15861e0d54361845b056a1144224814f1ab233bc83e84f309ea338c67585e5182a1a2c6fb4d5986aa136c90d8d2d8f8640546654c7d8892115c1ed47058d821afc78c46a78d821af438244d9832e1364618452d8a320ff433b44d989b21cfc80a861b199634c226cc04f0c36060426c835b0692303486a8d591a6a0e8463e42378d821af411b86a7247d136630d8d0f03021364698802d1df1136630d852d09b2013c0c0861b0f8243546068d2718ea0e843918d1289b3186c29687c3202a1364877452d89b2060402790d50a0244a4124852b0a5a17a43418d5d024e34b401684ab219e1c1a696c6c10d7e34b43ee8d269df3136c36086bd046e48fc34190f9201a1fd2774c52b223212aa382c237247d186e687819919be065c60f8d1f005a186c3dc84ab061e065c60f804f03021b0c360814f0e0e1c1480a877121aa35dc28b84d309aa43ba3dcc34f1aa1186e60f8d1f19be34ec3dc861a9d3f3ba46bb4e418bb630ea705c6c10d7e19dc33c83e704923532498c6471b2d241e4988649120d353686f84b29a371b0c360830f22fd33ee1a4805121b1332e26d835521dd31c6361845b056a11442248d2d1a2631b6187907c97e314740d24be9870e0c625bac3fd0d01065e0cb8b7517d231b45f883571a360d346a64bf1a2722fc21abc35106ae345a636cbe916ea065c0c080c3018231b46968ccf188e31d427e8ef498db0d3467f4bf199f60d0467f4be98336065c6804b75832e066c5ba8d00972f112422b8b2096eb03040cb8b750ee2332c6068c7096eb1f040cb819b03022c346804b6b89be0e0418a4b2189ea0f6a586cccb19f214045869164962713fc2808cd2961b17a467f47b99a76347c19e8c1e89b3136c26c8d2a878714340c183c30f7205c2583c1c520e5026602a818b03c60262575c2770c312b561da857115491fd6280852c8fc3016c1f783268fb70cdc1c084e10646000418c46998d32429204cc50101311ef644c877ba0b2355a39ec2db08ca4a8a37cc5ad18991bd62ca85f48c2711ec5524607859e11b48cf457f85de1b9219fc3750fc1057e274815e841f09248744117822e3ea47bf834b1f55056602e81e521aa1cf4107411782b2045c7c84159863e0cfc0ac454183c63952068c69f1eba1a747b686991eee03446dc8c150efe1c340168aeb1e6212ae027818900e50e5602283e081a32bac34f86991eee3d7427280d10a223dac0618e0b07060c543ba87790efe41dc3b186f9072a12ac2a08f6506ca39042a945419e6212ce286908e89570f9c2548f6521223cc21cac18103363a7c77e4339870e00cc3ed87bc84270d2c19f8f7e82b33e3419c8fa8822f0cdc7db40d195d603442a184eb0a82045c57a8ad4822f1a7c2778efd0d321a7c27780d1022e05640ab80d109d6135434f86990d063ddc7ae8f7321f21de43bd87cd0fbe184c259857f07023daa08bc4d50d063ddc7ae8efd007212ac37a90f881a31a7c27784eb160e03447ae8f731dfa15c42b9821281a32c1c34e86990d3e150427784eb022e1fd41068b6b1eee3dcc77e857104562e847408eed08de0f6c1ca80d10c0d1fd611284d51eba3dcc77e85710ae600e43fa4b078a8214ec5048aeb8d3a1a7c7b68f5d06963daa56dc2990536445c12e41178a8613ac29d84ef0a821a7c34c869d15b62c1c08b4a9788f6126c8238bc4822f1b3c5758117179e082458641179df2045c636814115d61b3c82b8b13152e0edc7db4a9796422dd45ee815707663c5208bc6cf0282) (ReplayFast.packedGroup 6 0x13cc5ba800500021ee468f81d918e2333c353804f0fc5073e0b68ccb032e0acc154820f03b216ac0e781f1199e0794559420f82da2dd4187800519961ee4360814f005a0c546b982650006466c27c851719be35dc0f2820e862b0014016806b02da2dd46b2831506e2332c3dc81970d7e136c8388775202a1dc43e181cf15c60eec13283390baa491a1ddc4db039e05b400287b919c6140402787f522520924324861b03090c5666587b9032e2b2c0e7c16d16ea00140c9818919bd05b6002806b1aca332c00087b9032e344c0e78d3b06da05b469f874b18960e0c0c98aca82db000468981cf1a763594002806b06da332c3dc819707022b2c0c68cd2800b00040b68004839f00040b6cb751a9100160008005182635940008d131a76073c69f816d1896334c3a380bd18f105b62f1816c839f00046898d651996065c3a58265189617540b6ccd316260c52002cd651996065c0b68005039e308c607874b04ca0ce45fe85d509f60c5460341cf839e31f219cc30f1aca332c0cb86c30d82053c3a584f304ca134c2ea84f90a2e317c6738315831630ca0ecc30f0d861b040a78d231a4e13cc28b84d2839f018c01f819703b100160b6830f1aca332c3dc81970d860acc36082a90892115c0a78d731a3e307c3a584f318ae134c1c18cdf0a2e35dc0f881e5167e0d8c680800507b505b63dc816d039e0c5468f80c11906030c7228c56862b018c01f8197062a349c0ec814f0d821b0c1878517172e134a18acd650702178c2b4830f1996065c36186c10892115c0a783150a2e134c27a83db00c6112422b8363221e0f8a18acce70be6062c56e41d986c601fa0e7c16d061e35943dc86c30d82053c60f8c27181e135c28b838109a613d461481cf03b22dfc29441d9983e140460341cf8d0a1a2c6168c1b0a5a302a0b6cd6502da303c1c085d90b5615a466582b305520eec2f981f1169105b66b285d90b5615a466587b9032e14e426b85f303b20e0419c8bbf06c60c5405e816d18a613d40e78c62862b2b742d582b3055207d45a481e70629076626b85d903b202f463a8099199d07662b482b30542075c6238385038e2c520e7c4ad16d505b601f819702da06f426b8d6500021ee40a781d918e2311c3538385039e1f142eb41d9807e065c0b681bd08a20c3c0a784490d86116c15a907d09f6135c0318d650f720e042eb87cf0f9640c43e181d91c6614a463280370d12335c61b8363221d14e66b285d90ad2347c1c085ab19961ee422484570be62efc1b18b210f72332c5df85ab032e0aa462e8cdf0ab207945a44005832e458400244ada02a1a2c3e181ce877707946034237a11612aa107c189009e43da002c2371e09000e36186bd24bd00066b280050002332c18f87b9032e1b0c22d86c108a21afc0a78d17041e13bc28784d30022439c18b80030ba6098605a83a680070acc15085d503ae09841c080031916305405e8c3084c309846718189017a308a18bc6c30d7a17b42cf420f800a065c107838107060c5c6b9874b18ad0c5e002820f070615aa107cd7f19960c5c1328005063e1ee4107853903b21dd43bc90770ec642441dd85e319c5000e2708057077620043c9879100061f2c80a90770e2a1f6c05184ad03f615f22b5c31f08b611441d38539800214e42b58193017a301a2b5c18b000114e60c58c3e862f17e4279800119ea062467a80010316307c00087b9032e062c68086f119d635ec67c8c96862b320c0c58c6e84cb1b0c35e921c800b332c18f86c30d7a001468f84ef04ca346c69142659a2e09842b480051a3e13bc0cb86c305661b04150814f0a1e134c008816d03ae333c0008189017a303a130c31f041f116c93d40058002062c66740019a62332c18487b9032e1b0c36086bd0d7e053c0008037000a138410784ef04c20e045658ae1114a228c571831909a61dd427c85390a1e144429a8adf15ba17642b58d8f0c7e1bb2130c00101b20984782823719fd098606c8cee841f000406c844908ae326400284e1000200dc66583090f72065c36186c10d7a1afc0a7820f04c235441c08ae1114a228c571831915ba15ac26987750bb213e43b88d770dda145466f8d7d0ca243a2130c4ff000a00043dc85e51911083e00087b90baa083c2ea800509c2000401b8ccb063e1ee40cb86c1029e35441c08acb114a0c641b68779007e1f340b681bd21fe16d46bb4005800a3592107c4ff1911001600080d91e0a000406c8ccb063e1ee40cb86c308b61b04228844908ae053c1f184f5041e09941308005159610cc56f400588a2116c18f83a5029e1144360845b0d86065c3dc831f09ea09941308237000a10cc2188314800b065c15486bf055e00145728af10c7a195412f8abe862b228456785b522a90996212842311422b2c56784d3076a2b442dd83a484c31a0c11b819705521afc15780050c7a0984573864904be2af2130c63d05521afc15786470c9a097c560400589ea1ee40cb86c30d7a09843a5859f0b4e17540de8265000a3192132c6c10d7e442433b8cdf0a2a3a7a130c6bf1ae644240c2420f89fe17a4644400199961ee40cb84490d7e115c648916107b62fa4000803307062b2c4528ae3062e10cc2128775202a2b7c56c87710f86191c130831504ca30d410743158d861b0435e814f09de134c28885350b3e0612130c7b91576))) (q (q (ReplayFast.packedGroup 6 0x4c4097809d01ca356c11b44ad90760ce400e85ab0b8612b443c886b08c60b948c2840f193a107c44544ad907611e419c801d0b560c3c18891b705ce201c3968131013a0e9c24484ad230a118c57344ad881e327425648439f1a3ea419e8dd6907700741dd8862804300742d587ab0ffe0082400c2c7100120be0e28dfe90333c740c58ef08e4711e436b46ed85c2313219cc311067232a230dc09d21410ce618a801d0b2a15a437683bb0b560ce21c7c5c310d50ce6431885d1032204423282c504c349048db40218dba0b6c17285c311ad007618a801d0c36204200ec2610672212c00e8021081e0c3c188848f0ba20e9c18a892d013a20ec1da838e8c37098419c884b0d7e0084207830f091e17442d4809d103e0b8c71684611ff2496c8f2438f910a45cc473401d803a0e3c40c882f041621422ebc61b12be232c2ba8940803b1c8c13086bf00420074189847124b646ea00ec38f099612f42d08021081e175c234846f003a212a2ebc5d70282212a2ebc38f0042103c1888ca90bad1c8e24782608baf132c25e85a3237600721d1c7230e62175a1c7c31504c217441308339109623dc42880210b56131425e830f0622123c1d3838f0a9e03045678834871f212c247838f081e12742478311061e0e9c1d180c111d90e8e3d886ff0f563f9404e88f7098a12f428e85510bd615a47eb881105de11ec09882e305be2374469826f07b90e3e188830f074e0274425840f093a1eac7f28ab308f604c416c8adc86730984010848706220c3c1d38019017e128c046833884c3098426284cb0ba62bac25e830f06220e8c05a87ef074e0e441c78485012e168491c814287472bac1878311016a0e9c244885710c620447ea884284c3131426585d3061e0c441d1848504c1247e00081d287470e8c4258abd098a132c2e98aeb0042103c2d5881110c621ce17391848fb73e347d4833b1f7d1a6e1db83b11275127e8ea91d28747132c26287db090a212c1d1848908ea110c2e98aeb004216ac20784cb097a247c43991c305a2168c49686cd0d36127a48fc4cb097a0bac8dd907f0b4521ce26284cf0cee127c231894310f224fc7ea8936893f0c3c24c87ab1fca1ffc43989631286127c1da8fa890e746148db8872893f258c48f89431126254424f83b507de3f22578c2cf233d1f6e26284cb0ba60c44187826086270c4418983d307aa1f6a439c2db10e51a1623c847b11250f76165830480431a14353884b0996131447b85d3061e0c4c05a87ef00420f72575c30f0622124405d83a695cf1ecc49b4021804200441898dec91db0c3c1b648dd91ba15c447648f7862a23da572c2bf18c12b8e15d8d5695bb0b8c46b4ab3910a21ac102887291ef23dc71e490b88ca47ca47bc811021a0a4c47b82df156523de23d848f0afe18f417781f715ba1cac7f287590f3e1eac56f88f7082603bc1fa8439093123de4858d6711ed2b7e163894c95bb418c3d9890a95af46c43b54acf861e2b3c8eb833b15a30d246de469d8d3a1772567c30f1ef213847cf4acd85fa050a565c41301de08ca560c2fb03ed2afe8b787ac957b1194231894095770bbc82a86e30916329a559c2e311a5253613b83048a5709a429543bb861e0c4424783ba925b118c41d49278c920612462c2d122f11bb623986ec917b047c390876d05fd22c693c80ef2069229680391b691473fbc90248a1857633223e6c2db0f9920061348e9a8fcb0afc664477b858e18c43bd47e3858e1dea3f0c2cf04811f6e23883e28f9f16fc2fa47cd85761f2e8d191a68f8b085c32682548f7319240b98f2e8ef7086c1348240803b20ec42e84cb097a004400e809b0b4e20643d3857b0ff63e647178767070612723bcc2bf1aad1dd616b82fe8ec7086c13482e904b91d2e49083b512591d1e172918489af135c21788348e4f0b6c38447159a620cdc6b246f1a08e125a376c311238d05be0cd816e8d4f121408b830f06220e9c060836b10691a1634284c5097a0c3c2a7855100fa0daa352c46d0d17121c2524685861e0da4328c1171069186e30d893b0af6231230dc5710ae622f22f1c2eb20fd138e2718b068bb3120c25245d7838a05c22bec1c5078515ae89987fa8a7314243f0452b858e3c5a0afc03902bd14a6247857e8a0302d48d444fb88f60b7c39344f9857e1dec24e44d789f20c3c1888313022e135c25084a3066e35146a4845e822f0c3c08b44f9861e045c25084a31a6234bc7fc44f583860f0a270c3551b8d136e05f83a8879b0b241e644d9858e2baa26bc4a10946358c6b28ff8898303041b54315861e0c442488314895b107c209894c877716fc1d243398d7e121c7fc431581660e9a132c6bf02f508de2098926841f1a9431d41f58abe158c0fa41d9896e13042d141cf89ba14aa0cbc2c50ae61194365418d870622c20b6c665080d049e13686b08133013c0c48e40800b107c39e4001800205b45ba80051aca1ee40c685e309ae049c6678099009e31d43f283a11a4d049e6b280010f7200140b68b75031a178c26c90150f8631240c981271619063668f8cdf005a13841c08237063100060b68b75000a35943dc80011a4635cc01684db19c6000e0c685010bd23ba2000c1cf02da2dd418780051aca332c3dc81970d82053c3a582650006466c28b80010706315c62f8c3f09b63152000c14f02da) (ReplayFast.packedGroup 6 0x442c143178022188a157c011232108d600890928423004482f41cf80221b4a0c6c0112099061e00884d280470044011416f807e05ba0bec46508f2135a089c2bf18fe353a087c011249e3a5205cc5bb0a350266921876a809b219443481fb10cd00ae0e2809880071bd40018d490e2a33d40088d0f000635240268d7f005605f436186c10d7e02e46c8850f021e134c089893282fb1a7c3548d9707d235ba089c3e70d821afc33b8931125d043e0008cc709d634c41d18d8a8173000c2d592668057000c9338011009a35fc0018d491a1e000466386c30d82143c015889f09a6135469880b90f0612cc67a402b8002331c0ce8cf5186212cc01580738f121c34255404d8002331c0c88cf5000635240268d910002331c26e810e809b000c6a4804d1ade33d41a28001198e13740c3805d00e6365c90d90d721c901ce02e8001198e061c1a284ff09ba145470586830fea05f43e0824920ee0c92026c0031a9201cc68781130d4233d40268001198e13740018d491c1614546c8810f821e3592089c0031a92044c61883490002331c0158d97009a13fc26e851d0612051c35e86bf19ea33ec85481cf19b608442ea8249031a43a46a68d8b0e7e1d1432386410e7612d45eb856f0f5108460018d4906920004663802b09fe137435f8211055e193411a8b4120f241ca157cd4d0c8e2e1211ac1bd0a3a336c34183490002331c01584ff09ba0c240a386bd0c9a190c5a087830f0e1cec3be87c702ba15bc0e782251b16175476c42118d7a1afc5eb8649170506360008cc70d861af486481bd183a34c2089c04d031a000c6a4807386823592026c0010322331a001c6f5055e30c411a8001198e34c42748039022635bc0018d7f216e32bc026807304221c1c0e290151b160c641bf81131ade343c35485130d861af4275854f062e169c2ea8cf51b2206f461d4003855e30c46b282350002331c69884e90072000c67a42af846a06366988d650002331c0c68680846b34c411a8d7f069a359211acd31046a30c41a78d64846b144c0898d6f1a1e112422b8063033a443c86083e28227044c6cb845105520abc22b840f1a6208d4657840b07da33d4133824f16fa0d441a98d7f095230c211acd31046a0d2c6b24235802201a40898d97046a35fc289840f0d861b04228844909fa134c252835689fb103c224845709da0f6a11ac001198e34c427e868906a208d48364357803e343c44f8929083e24bc139854904f60414495891723d6081446c41139a1e14b428c9117195e0d5c6bf8d6f1a1e1c140ce811318611c162248457217e0f6a1abcd0f0a5a35bc1ab874b186233d40008cc7030e137438287f50f861cec39a47058002331c67a818709ba445c65786830e0a0924123873f202a3bbc698474ba22e32bc687852d022635ba39ac51f0d03030c63343258a2a1b0435f87dd0d020f9c192834501a235fa37cc4b70ced1bd600086f1998e060c67a46a7878a108c1ed468585560a7411e46518322070c39a421d8022024410e45d7801a42ca18ac3150bae387c1c08e0e8baf0e141c38f80862b3ed471383831f1d08de3b492048023004418a823702850e9617b902a8623121c370430f8a8e17ca00ec2f50dcd00460088851061e00741d480b5013a0c441d2848f08ea04f44088863103e35e467e43dd85ce1ecc20991e087770ba42eb433984d240da109c4791855056617286f8822f0bbc1ee40199fb207947a94011822e0b2432891cf046e212c1dd801d061e006400883110dea04f449686850d4e12b403f8159074a0ea4244809d24fe0ec4109833910f1056608b85d5037a0bf400e830f1bae3ea47e38f4703120562353c651003a15242fb46a381da13ea34dc6f11f5d194611b884b0ca20eec00e830f10ae218c23c841f250612643d58fe507520c5404e883a8ca3482c08b45d784d243f226dc2e70f65133e13d91a08997119494244c59dee06440c18f2a89830b9484c44bd85de1b8a189c0b503e5045e08b801d061e0c4c77344ad8a8e17da189c01d061e136a08bc2371096007426584bd061e0c442608117074a292424483130d4e12b42d382cb0da219443518434895b08dc42584c1022e2174189c69b0e95045e260801d098a12f44358117062617d42a943138bae045c7c2830f1f4221ac260801d098a133c189819d04f609bc6e88abb0cf20cf449a890703090c4e2eb8f69022f08dc26584bd0b46169c43588770a92130441a81170bae012c256843509120c4a43bc4c110d6132c25e85a7106a045c165801d098a0c3c8608a490da121ae26584bd10d61a9c2d1486b8bae130400e830f1f423f047c28fb906761a9c55845d78bae15a442ec01d0be9175e2b4801d061e175c52491ba8673126471687ab05ce3f9419c44c1861e00741d4809d06220e94248848f08ea390c260840f046e212c49684990f563f9419c883b99fa2042353c01d0bed130600e830f09820ea226bc6fb0d9512b600e926885670acc48f438f86820d6c6dd4339912604b44a8401d803a212c11bc4d70d4d008677181891b490076010801d067224b411b883b0b56313417382e5027a0e3a010c339125a08dc41d84790042126a11bc31510760ce42d584ad046e248443c811705ce103c4969184846f007425685c3107611e42d5830f08c60ec443b9175236e4614403840f0e5a)) (q (ReplayFast.packedGroup 6 0x51448088cd122a23bc16181ab042e1bac3949062828b06fc010814505d20bac46882ed002e007c08280ed06023ae20a2c82f037e11ec23281850d06008417482ed05a6051400b801f05521b6c8db8c2b0bf6140c2d585af106a1844082887f10161d84565925c90ff07940768eac90db079c0f28e4c906b06fc4178465030a008417488f111f612b4479841d23e50aa60df802105d2361441341bf905e119435c87c100420bac17482ef05da0b4c0a7886710da223c4378869058a11e410b81ab055220d43f986cb0ad206fc36e8803244a071466148358ffe1d7436e81e519e10aa6434888f10ce133426384bf0b42174c44082a90b5a15cc6c044c1858a1ae448a896111de085c0cb81ab20f50aa610b82c50d720b4c15482a703564894260875d10061fcc53f888502f62512417c18510c6008417582e905de0bb416988c112b621fc48688e30de223e23e0d23903091bc610b81210d7648943948d5e830b0614010860b0532459a35bc96103fe23ba22ec1ff11f5061601082eb05d20bbc1768835030a493422e82ef05d20bac17686b70c1e208a35bc7c1024220bc16288fd0d6e259a0c2c2ed05de0ba4175818505a6379c378482f9222183c47847c1910e183c43646b791d206ac35c82d305520a9c30782170eca202453f817b129106162378469112606144b4896511fe223448988eb08f20b04090820e830b134426386790d6e15ec0c287c110a51bc626884c70cf2117435c82c50d6e119c2bd81850f8223f4443891111d2048410b81ab0de11f0630789010c9223c235bc8cb11e912be217910a88bb25a44b288ff111a244c47582c102421204107c1ab235d06fe2d585f48043008410781bf003e003c07184bf09a21af431d8cee837f0084257827b037e117444a41bf8042083c43184af04f609c422e86b70d7a1afc0a7889b115622b4453889d0586119410b82e117f2331c0df81c50de31d7481344af80420a84182420f80420a844a680210542083c13a8304841f008415083050042083c010845d829e1bc2107c269041e22a2181c27523b9083e44e84d10d7e131c33c88ad0c92365a017c41f23e500860a8815300420b2c15b804b0ad2003c00d8017011a026c22e9252804300bc0108151002e054c18184ae805f00840178569105e083c46487c1118615c482b88ba8f831f0416384bf09a2227c31d88351eed227e2a48547113d1f060a787c09197183c49e489f801e005c03f482f82a2005c0a984af895e0ada107c021005e030c0a781c7105d0086017820f0606493c1638021112a232c4594021a49e204c0a781c50041184e0e28f22898b369c0c48ef0841f00bc25f815109a2054c0a782b7060a47fc2628813034609d4107814f198a364c0e28834898b09ec409402f809600bc80241ed829e2062017c2c7001e005c30981810606131446980c1018601fc19a801f001e038c44f814f1e2a38ec73d8ee31bea3bcc0f18055005e07b2469c2c70c260c0c26288cb8606053c010889f82ae2052262c8b3029e13140a881fb0412233c47d81ef03e203042f68b088c27227c40982c70572133425f84d106064774309863b10c615242a685a1108e213446588308c27184c8ee48cb876e3f12309c82310b201f409e814110622034423912110a6152442683b70c25227e0a788130606067a449c95711f2183c4ac488b82a641aa442c8c30f4e24e243cd1c9107d21de218910a90d70b6416d888e90c7050409f88231056203421882bb10ae2176664883e90af11a42ec422988d210c425241dd8a92477209cc84b1046007c007884b01c6342c09c882b03ba343c80241dd842e005c00f814f05a60bb417582ef020a203440d885f024203b46af86bb1cee3a9c74c8729045207743754139803e342c0a8801702a6343c15b813910be0bec17c8105101a206c0768ea702e6204c10291dd0a92213209cc2bb1fce203415d821705ee0bec09c881b10be215c8e1885890af1aec16a87791a123cc472a921f0ed11fa620384090c7a03943f448518ffa1c0494a484b82a6053c74b483b898e13440a9825d04c60bd433b4835918e22cc30788c8903f121c8e248118ce641122b3c65f0cb20d1457a44478b02111c3738443089e405c14e8566888f0a641529017088e159a3fac3e9207d1ba633786e88f8f058c0cf47c3858e18623e0c1a1098a22523d4c489065216a23c3cc6b025d1d2e2d58c4c8e93104c24c47358c821b9238ac66f0cd6061a386c5d120924112383c4730b2e1af40918491067e0f1c1ba83ab0b5218d46544705865249da37ac3c5215d1ba624586e08da740d409745c5890e11b437286410dcd07362e585c5030d072e0e581cd056d01ce286807316811a2684490ae8d03062486a40838106010400846678e920e5a321c2d12286189c80b8587030d190628a90170abe063231ac55f0a2e061a18dd1c315ea0a6c14c904b0dc616e41a2401180220c6a311c011192918560088cb28b93004454645b780222bf22dac0110c29160e00892188adf0044840452d8022484a28dc011245913f6008922e89af004437444d380221722259c011190912ae0088f0688a300448174449802216d2053c011014d0fb60088eea855b004415643e9802232021a3c011068d0e8e008919a86af00442db43518022199a1a4c01123cd0d160088634864b) (q (ReplayFast.packedGroup 6 0x77417f876910be1ffc23c86dc83bb054416981ef250d06160c28846837f005c00f814f0216177412c869f0182068a0c2c2bd23d64a1c17f87690ffe206c426821310bd04de2b48c40826b3bb4833410f8d7e0bec802410585f205448e5401ba49e0064082801b00fa245a00dc13500360414087924f23ba131c25f815100fa03042a7892f03fa23640f9888b03de170448282f71266311443a413580360414087924f23ba131c25f807d0182153c09a81fd11b104d60a884d103e61c0c2e087dc821f493c03e88b8820b006c00c8815249e030403591dd02a2054c08780e510560af4082813f026a07bc09b825f03ba108408e87210eda07f46ab88d0826f039428e863d03fa23a44718421211a328c08e4105857a039492780170182054400f8153020e0414381818504be19cc4358137037d061617a8185037f07f4434418585a60af409bc1fd11de12043c341339962444a087d24f0182030c8ee810f1056098c26384bf066a153c28e814f057a06142108137037e04cc0f080ed03fa21a42e081f283c3098c26384bf0a9e050c40f81fd11a104ce41380ed111e192409941bf82a207f440d82f703dd06161318151029e24440fe813711d203b40f782f7110d043e92780c10186477428e815102a618f40c2870304ba20ec33982d305e606fc08781dd83fa23a2087c2bd0842043c17f41bf8c7a147448d891d10e210848048bc4830b18f426384d1029e19e412c8185120606fc4384185829e06144438911037f03b409b4185857a108409941379d32070c6f741338d2a1fb43808d57240a21ba087d1830d29006e8ee8549249e00640a8814f0182043c00d81ef05ee49b44318142823704dc2d4410f8c620064431814323d6006a026c47b00430b1456a401b803622bc46a820b11c9006e00d88b7040a230a00dc1fd03fe246200cc01b003209dc01082991095006e00d801900420bac17482ef05da0b4c14c84c709a219e402688cd11de259c44781210356054c0a781fb115a09d4927807d047a01ac099893301b203b42108ea71d323adc64f811b04960704390874c809b134401082ef05d2131c33c801b00320bac17682d3002e007c0878275020a01342408185112e22a432480ed1d56078c0f291aa830b053c0c2864901da3a8c0c18eaa830b231c0fd88e88267005c8b8410f8042134417782e9098e19e400d82eb021e051409988c70f7222520a2c14f11d2225c3248f2f03063bea099c1fb1025043e0a78021053200640a9823f0c16006c17682d306061474406848110a6192434786da8037008417488268033008417582e90032043c00c802105d60bbc00d81bf1199006e25f84d100361b14099863b00420bbc17484c70cf200640a282eb05da053c0c288af119e23a444b81570c923c820c2c4bf09a21b1431d818510ca2254454889b02421204162820e830b05cc7a981fb0c92231a099c01b0d72051401082eb05de0bb416988630266061446688b310ce22bc46082c3042e048424084650d921fcc3ff875d03c21b720c2c01900420bac1778185037f23bc0fd88ac830b006c162813310c600640a2802105d60614467889711c6085c0ab822f099506160fd8133003200841768865030a226a099c01900420bac174810f916a23440fd889c8033008417582e9003222d4468810f037e07fc487410f80420ba4175801911a20bbc48a88b5021e006c3628145097e134431d82c5029e3d5430981e5114a1b1a00cc01b0d8a051401082eb05d20bbc26384bf09a200640df86790c76077409982a911d104ce08781dd090212fc268801b0d8a00640df863b0d72051401082d308ba23f4463821702424894394875701da09440f1813288bb134417782e9098e06fc33c82a98c923f6a0eec02105de217a00cc01b0d8a051401082eb05d20bbc26684c7097e13442e981dd0cf218ec00c86b71199006626684bf0d8a168400c88af11ca23a42b989268033006432488c703fe25720eec10f0242006c0a2802105d60ba417782d310c609ec15491dd0902153426081dd1166230446182c3185611948a341dd83ba1172260c02105d622bc47188e511b20b142b983b715490aa64ad8901098223320eec21705861ae426684c7097e13440d592250eca200c3fe84cb1856254a0dfc27b03b9061601082d30de1043e01082ed1019006e010830100420bb40c282eb10d2219c0a282e910de07ec43282ef111e07fc44084c709a2477408785490cf2221c00d86491ca506160c2802105de0bac47788cd028a07ec0ff88ad12c206fc180810f899a13448ee80c1021d06fe17782eb11de23340ff896105d22454076801f002e0bb40828299060238d409c801a830b051401082eb030a22bc17482eb11a2233c35d812101da06fc3949112837f0ba417588d1042e0b04169875118721baa0c2c02105d206140df8827003e0ba400b82ed020a134417784c70cf20b4c15488fd0c9203b41808eb685531aec0908217244a48a446341bf830a1aec090802105d20b4c0df923911922cc447f41bfa472244a0c2c48100420b4c4018729030a04c200dc00f097e13440a7801b03c63cb440a863b253a026c77181c31c01061604e82d310da1b720a2c02105d60ba417782ed05a61f040a288c912d223fc44689130de223aa0a2c82f00420bac17482ef05a61ae40df812108f6) (ReplayFast.packedGroup 6 0x53e00d814f0306063c6d6414f8036053c262401f803e1f9e3f380188fdb006c0a78efd03063cc209cc01b040e04e2082c01b0302131c25f813903da081c0fd8551020a23520f7c91d11aa47ac438801b03020a0417881ee8037204c00d87e7837a04e23eec661190d00c60408030893f474c24f8fbf06aa375a3e5c4250c191f062df8d248f7b0b345e347b981ca40423b6c3c50846102a3b2c3c5084e1224197816c8eaf170c189474d8bee157c2fc45538192014c003436582de3024277814f0952144c1b285530aaa187c30a471189c6071438846af8c621aba39ec4710c522bd42c585810da21aac14d8533212a061a19fc3c7067d1cd6232860f0fce1dca38ac4710e2713b427586cc8e0b049415792908deb104c8c246118ade264a2b3c2f120fd0c6e2b386290635072e2278610800300040e54699824635a201bc037063913861a684e0895f11a42574681809e1a0219cc2e90671165e2398596856713b434c416f89de05ba150c2a105651bc635e8d2883d70b740f544518912114230ac4490c291b9e16092228a5b0bd429646a7801e4452118c00104611a3e16f8d668d170b4477f43ed85ea0fb233cc17b1be60494198821d20e9184e24587150dc9134624584cd85960bbc22e44b5878a1094382445d8e6a41521efc48922050c0617781f6856f31ec24c415385a2184a0a8c0971a6d04e622e84cd098e05440a9814f096a1a2c164926103a215a402582b707be164c35385d306020ba409c80bf028b21b473a81e31ea104e616492610ad2012c15b8151029e074426384d111de23440618139249e19e40a243df8d1e0b24930856900960adc373880110a604f41ef42b782a2054c35f82ef056d1b9e164827710951a3e42c8151029e0b240e892610ad2208c1618097106e119c36587f30ff63f943b3868f10a60504423813d047a2032347c2c910c6473c09e8847104e0614406468b88ba1a2c93082d1003f007c415468b896a1174415868f0d16206a353c6bd24411a3e2c9801e896b1a3c22e8151029e20ac16484b50bc51a3e22e81db02a2054c8f5801f0d7a0b44930856900960adc17c868e8c370bc438544b5817e074222ec019116e006c44a820d0402230c45791eb08b907be0a881ee88bb006445b810510d623344338151096a231c22e82f103df07c40f785ab0c3512d637388bf0902054c3538fe70f0e22d4072866909691b9e3538cc88d6f2ffc67e403180621c4c83946a7857a2052347c81b101a217c17880b5104e36240f9468b840a21320f6c1ed0d13060c0c88f4c8c27164c930461188aa0e64203460d86521a2225ac2f104cd0c0e3038862837f16b4681410b8c22183425a410188d2442a00fc859057e007c429810b10be0b6c08087cb107d0406080810b078a120c42f885908460afc16d82ff0ed2301409f880c8217042c41f810f020104de2b48fd6821f11a4211868a8217216415f810b19922032085c13f0203216400f8853057e211c2328101107e3324208880d0f6e1c0417f82d723d6206a080c859003e214c423841f0e7a217c15f81530216209c08082f50ce6203413382d901ca184a085c859003e214c423810b1046107c39e885f0d7e11943bc91f30ed620347f48123021e0b3440a87a702f620da085c41f0e7a217c232877306061ff4406870102021de4413401f90b204dc426868f108e007c42f810b104e06fc207841d082620c441f83c50cd242ba0dfc2db08ca0afc0a8814f113205f43db81bf0ad21c047f092951045042e23c8465057e1de43de8769081e107420987ff106220fc8cc83c50c7a42ba00fc847002e007c353880d05f617740858d7103ee209c41f80f108263ae43508ed48d4f0bf474e468f8d1e11ac43b468f90c60afc0a8814f106e119c09f880d0d1e217c353881b18021e9c91a88150ad23f82353c6930ed213067f287ff09811a4e15f92048d1f332443c4137826e218c10681bf10260b3413c884a826f216415f814f108e08140df881b23d6203416c847b15aa20dc04b813703a919de33086f4837f06fc40a461388f61e1a181c465057e228c3b941dda02610420dfc2070036204a0c2c47b20c5006e0c281bf0c16006c00c84bf09a21a0c0ee863b04d60c0c415860b23b60b6417f87690ed63f947f48815104e2164831843725090c0e181882a8997107c8f14303a3b6203409f8815104e355c3b58fe910b2132c423425d88321934348410f8246043a0eec25d101a0774181861304ba00640df860b102a007c00b8107028619dc17a82f103fa23bc7ea88de8cef1a0c26384d102a6053c133863d0cee121c373820b03fa1a3c93c80ef08321cac39086fd023a4854349468f928a170446f4303837e006c34180190605184e12e80190496050a260ccfd21d646da22ec8b510ce311446643df901a209c622885e84bb006412e882a860718dc13e41bf83ba06fc12ed1eb04b90aa605987d484bb20540fe881a82030bcc0a9810111b506160c28852837f06fc406424b8846215a11ec47b083e08be2328498837f00640a181bf0f4a07748ed8cc9107e083e23486a683c3106445841bf83ba06fc00f800f01c600640a183df10b9077600c882a830b00644158185003609e44318019028506fe15d82bd1165061640a801b037e0af413c886304e6053c0c28549034603042fb85ab108e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc26f926f0dba1a1c2fd85030aba16c43e987d70ec21e540a5887b049a195a415ca1f032e26aa414c4650936404c3d348279442495451248258ae215cc58847df8a921ab230bc6170fbe1bca3bec6c120710cfe360833e8aa7001c39841f983f2154a085c1f902151bde0fc86f6800f07e4003476183f21df2379c1f90ec11bbe0fc86f28c8707e437746118592473a021c4d905d60b242ca81b10c22190c02185f8816f0bd405b472589d61c9231ac4330c69208e2d590968d631524358481d903a288240fc2c315a920763b989d4902f119455f823c901f1ca439586eb0eb248aa3fac2d109a51fa691390628df71bec3b947e78bb649aa32cc5470fe1114e80f85bf0cb2114c0f684c70a7617ba126c2e70d7604847f287ff049a1d723ecc21b04d6341a080c43102011e8e1e48ffc88fb103c23e478d8c62427a3c5c2cb097d1db629e85f88ebf11c408286cc8e7b12ac356853b2296006a374c00f0b161604332865b003519061e292368b07158480b44478b66111a266c37b0b0e1f62186c0b304b10a263ff844083f307e41448848861712340c6813a852b214491a4083878a1ea41ba90230106419a144c289081e107420f84131066215442083c5052a1fb4430429588f21aec144841310820f1420f8855083a20cc207830d0616122419490af22fa18f433480e510520b842208803100a1d647f688250c621f9c231875f052a1fa223ed1df18a1110619486dd0db616ac31e87f4814f0bec0534309a0b21de2148c39f08190a2e21281ca851307e4424828908ca216c35e846310720a2c2ec8840851f02d42c1428983f2212414884790d760c341858289051e04f4416428983f22124148847905110a3e147880e85230a2c42081f910920c34184830b10c2122c220880f024211ec148882d05de11f43728e7d1a8e0ff46b6447d83f221242308465099a216a148c1f910922184220880f05162104411884f0522216c05b85bf0532111c37484be852311ec1484441888214bc4274441827a207c416429182420c2c18686b908ca1d7c3d6822e851f048473e428b88fa03bc07880e50f150a26186830b09320a3c3d5828b051211020eec46503ba1dca147c30d06160adc14782911cf911f63c6864106120c3423b83f30f3e1ebc1f3876d105a08bc42d873d10c211f444c885508c618a441c9001253e205c105884e8e7b11dc184830d07e61e7c3d7876d105a08bc42d8471101e1cf440f884e8e7b33a4345881d03fa205a397c47109991906184830d08ee0fcc3d1872f02421cf4097911305221904231846510c220b441c885b08bb123c22e4815891e13323c6c1f9109119e613686788f17203c414849101663a820fcc1f9028220b2346c5210d190fc631e83f08edb04f44074641861a0c24320447d90c211f442047259cf2153a1f8c4830ed90d7631b900083f307e441c881507e212bc392835c87e311a41f84725800617660bd8583015e04521f8c40f0bb212bc420841710650c1e392878c83f311a48858423060e07e44a7840f0e7a04fc448435d8e7a21020fcc1f90846103c420873d0a5e203a0fcc1f9081e108c4a3813f0e7a220a183c40f060e10c4211813f111211f443e43078862108c1f841f9895e20544118101081e10c4211830706121cf4492894b07663114290890906ba1e2c7f287ff19fa444c8db8bc52372027407285ab0c7a07e4470473d88fe1cf482892789047218440fc205041620748ca881690370a9c14f84d2902b04fc407447d85b611f23cec2871f9911f6186830908fa191c82091808c8319043ce83f2902703948be43f190821aec1f888548feb1ddc72143f1861210641f887f4901b01f48fe478785b21e1a405c06300311fd6090830d061611fc20c875f0f3a1cf23f6c661215d1f9e84d88388f43193416f80f50f7d0fc61f887a1252d1f8617a84d28e7b0c3418480ef07e51cde08c8f4f0d211c1e2478d4a8e0b144c1d446f18856176235bcfe50ffe1ada33cc21b0fc1190e164918a8c830c2c186875e87e310e421b864707e118d62a383708c2b019c3f8461388e21342308c595201d180e27585548b9316fc2c985f488bb0bbc165847308b905de05881f280ab078c02a817682bb08ac39b815c832306440ae400f801e1cf218dc00f06351716007870488bb003c22e44cd801e1332268c00f09a116de00786128b6b003c3084583801e19e2041c00f010515be00787068a5b003c3fa451b801e18d20e6c00f039913f6007864089af003c32144d3801e171210ec00f043900460078010898f003c30a44c5801e180a25fc00f0b9112ce00785b68957003c2da4451801e31b2224c00f0b050fb6007856e87d3003c29643a3801e146a1abc00f09f90d4600784d68693003c2694347801e12ca1a2c00f09550c960078450862f003c22440a7801e029a181c00f07d90ab600782ac855f003c1f44211801e1bc20f7c00f068d07b600783a2839f003c1ab418f801e0d420c6c00f0691061e007834482a7003c192414f801e0c5a09cc00f055d041600782108047003c0e7401f801e063200dc00f030d00660078022802f15a466a400f8272007c263800f0036060425f81ed0aa20c0c3f38919028647ac10188d4801f003c00f8153003204e445b801b03f604140f787ec801f053c00d8181001e005c03f854703d9) (ReplayFast.packedGroup 6 0x2cc005924b0422229415f88b70612227451b883f05fe1dbc3b3849d083a283a184d24b01661f5418487ed08f2126c3db870111691fb61028b9f0ef21dbc3b3849d083a1fb45e8430985ae0afc45b88a708f2056424d83091735229e5f28bf50ae23102452c2111147002c9258403016639b40f3926b147122061028a308fdb1d94430439581260e540ea47dd884e1d941e28c51227e0dec27cc4ab07b508d673581e31e890846005840305ae02cc3ea82fb114e08d43f682bf116e08448e48661078a109c3ee90af040a13e494a8881141113e65b88b67083a13e2108c0b304b20bec65f84010a5e084420e8503040a2f323f6c0b305f6229c11a87d50fda472433083c5084e42bc45a8a0d11031dbc20e91328fdb02cc12c82fb197e1004108841d083e140c5e947dd884e47a2201c40313751c1e2df90490e0d100e3f687dd0166100c0058baf084e20fc50082e5189a16ac9468880913f39b442dc1e31e8d1fb63ee800b175e228a3eec403001647244fa87dd09720f1421387ed13fe27ec0ff857116162c123eec0b30fba0bec45382350b5647241e284270fda27fc4fd885b251a127242dc5710f5a1ec47f486ff18c217ac42d82030a3a273c4c780791941100e00580b30faa100c5d7889a880702cc005848d02460bec12c8cbf080610042978211083a107c5d38bad177a2ee41ab8571223a3f12281c07b1a65084644f8e6e8017212c005821101661f544e589c7083e26fc77289b8801708440058503114a1ba445888b908c622ee4d4820b142922e60ac81fd135d22c60fe89b4914b42ac281c0b30faa002c1088503114a07f44d848a5883e07f44da89a91346118c34d450381661f54108800b0a06164c4528a37142e118c44e48a585ae107c45b8201093a0aec3d587b70ffe1c044588faf114922c63ea89cd131a34e40b087bb0126023c1854503916228dc5178503142d22c620f88b1040a118c51991e313d52276935885783ca079c7254211842214bc00588af158202cc3ea89c7254e1edc380885711590846005852f04221a2e0fe8205135d0846238868a801726ec108800b01661f5444e89f513c228044d289cf08c60b7435d847903560b0410b849b0f5635843ae489d81661f5400589f508c6228c44e889a8423002c05987d5042221044fa8463114508464fa84631135002e4dd852f00160842266c41f13f908464fd81ff1349002e17d8ac1091a048c45380b304b21f5411a80e510ae09f40058211093a22e45b28a59156d0846168840f099a11c443a866f042122e63d5875513c2263c0b9c2dd02e5215e45382fb016608d40b28856801701e4005485783aa166442b48b7883e4a6a45ac20514621de44f548b393921de44dc48a585ae4a544ef8201133a34e40b08093011e1eec45248b1840a2852457c9c50416267a456c9b915c626da455d28113fd22a64ff89fd237e273a453c2fb0126023c452c0bf0615228e4fd81591401226e44d8a00913f177404e825908023eda374c4270dd22bd244ec54b0c3e2bc42c58317227d226e4f089fd112f107c34dc4790d35225659185711649005e00b9096912743c42a84891a13a146a447c86f0bf122360f28f46911716ac6884889807e00f4342803a910f3cc40c48db8910b16b43a348838d8642e2430c3291be621820dac01b0b6206d2440cf491cc9218619484891a220d5c84488608b6f16cc2db487f8a4e423239aca390e6a277a43ec41d083e2d1243dc53f0035174e2af850f0bda174a43cce911da604446eb45b785de16da118d0631669019603280d283a308c40e848758d7a11c480d47238c7a16ac3914871947a061455642358f0203e4185837d046921be27591248f8f110c86e421f843e16c23bbc5110eed1aae3e389c68017002c35590b48f8f27243b989b68d571f1c185435786521fba0b6c3c50bee0d5c28b816c86af17e43a6835709561aaa3cac7951d711fde25b87f68bbf17947dc85df1f8117962ed85e51f7521ae0b08b911ff521a6244842d0a8e0ca42fb85f9246216ec0f6486790da3132432cdd903123d2a431c2a51ff5062e6d5818b1b9d21868f685d28987143c261832483af075c27981d090bf3d1c0c48dd690bb1df42c4445b88b6390c001440b88ca118c5a542238446101c205833101a5216e16189fe90b30f142138a6890af41a42ee866b039921562fb85f50a6607b2429c317065e44b2358c2790d610dbe28c851106dd214631c909a909f0f14203806921a1213620f8be48b071d9426342118b060842425c42710930f14238862907b5211e23289fe9083164c57a483f884e0da6194854706d11b667f287ff19fa1b648db44cd88e20f14244840707b60cbc3198621020a0734266483b87320fe241cc33d1f1920de092903c836b06d40eb48359b62062479343eb88f60faa2cdc21b04cd16262cd8589003520ce8eb84e115a23de211ac0ff031a08d40434609a11220ca1e5c3cb0c1120ce93b840d081e18f439348318b26400a417c425088120b6216844082e7085c0b982508faf16ec2fb47d38c7a1fa23cac1111d011d860e785f48d0f10bc1b5462784d619ea2b0c56107550d161ba906f068907be31381ee8cbf0aec4ea44d78c4e135c8a183470cbe4a6232bc463142116c62cc858700351576139862b18b1140e231815889bf2fb45f58b928297)) (q (ReplayFast.packedGroup 6 0x1e2e005813d0e3613f4231874b0eef0b8c42d83ea8e97118c39bd1f3137113f624e87ad1fd21eac005801f05d241948c4826f10020a6c16480cd097204f438d8cf71ee613f444a471b8e6e2612367c41f083a2a0c27d8b80846b215c11a45fd8f563f9443845238a4a148c5a24369858625c20f3c5fd08c60b8c716849d0f621bfc8f989eb03fe0da44d381e715fd19de03c80c48bfb25fc0ff896c89fb3fa43d381ff14610dee2b8857514a50da62b885751601033623186aa803f002c06682cb0d7a007c2078471202e1b442b485810b1618843c5804b20360c5c19787770bed007e005801f06d20dec1d889bd141e04f423182e5230a21b404e8e2d12ed0dee1bd800b019a0da41658463027a11c436884cd130a0b8c1f5809d06491336231838b85ca22348c2437b80160da44e5849d0f5604f46b1887506f61e2c19783af12dd03360059239003e0da4231800b019a0dcc1b7c13d06dd0dce1d883b5083e2f321b7d273081e11e424d87ab0c8221f40ac841d1501033600f84cd08c60dbc005813d019a27144bf821988f2126435b87aa819b04f4165873708c6056423c84990f563f9435d83e7024221cc54b87b9222633f41978053013a0e2c1b98219019a39f21c5c5ab18a10866238846309321eb43c7837306f639f408285fd0daa08642b4871b22760e2a1b7c36913960da400f836f1ac621d44468fc7073a227a0f3c52103ce17aa1b7c3b1076a2f4200fc01f2472002a00fc00b05960dbc33b840f08e20f1480b90af0b0213f400f85358a6a17da33bc00b08c60da436783290cee11e424c87ab075e1d2c172896e8e9711e424c87ab0ffe20ba33bc9cb08c60b2c33b89848d9f04f400545b185ca1d2c2d843af8ffe3f9424483af22261b3c5e247b988f2126c3d58fe509120ebc54b91130d9f11543dc436f86d2002c09e836f0d9e0ed43ee840f0fde2182367c479027a118c24d87ab081a1b3a3f7c09d0fde0b941738a608fdf103c23c8441100e107c3968cfd15311f761da8479027a118c24c87ab0ffe103453082e5105d1cde23186cf92fe05644b7436f801604f41b482cb08c60dbc1da8bf5153a2d7420f867686df358c212840f10c211c41e28883018242bc1b7878a884b10947db467786520b8c39b8e2d013a1fba0f2c1e51e9516c64468fc6874f49f4062436b94c247cc59943698c26002a145c5b1199a1b3a11bc41d1781002e00583a7107e0a2c11b83690cee0dac458924b05fe1dbc3b38a031436107444c43a786d60a2c11b83691432286c0028a1686d3002c24a83090285002e71e823700161834005823701660da41d3860c86d71f74374836a81071094041423786fe08da2f2d0db112113762f385e4832313740c8480985a220c201bc4e5006d0d960cd83648fbb08dc005860d06d610b4424436b892a0dac0a147cb85a2164c36a43258c4218cc192436b846e285c145823706d602cc29786770faa26fc50d89e503fa3ebc4d4880924c61c0494a89d286d7002c11b836b0c1b280c1db8a1486d70dac71e450385ae0b6452e436b846e1f2c50b4369884a218211bc00b05160dac1b48503099a1f7430684270762208c3208ff5046d208e1d889768c1b472430647dd86d6002c1b486e90999140e1b4836b00160a2c28186e90a5e18341d880b308f21f747fa88228c1b0ec4507450386d2002c266c3b5076228221b4c36b00160a2c216860d099a0da4281842d08c60ed4430809d1096230423d81310e523f943968fe90ed2201c94a844116ba2fdc0fe82010ef2156a460c42d153a2a6c23c8441057e3462306c42d107e228c33080b30c19228e05988619a22218428a860c8a070b5c16d82d914c50dae71e850300160ec41b5852f01661f545058463083e283c8f189e286d7140c145852f08c60dac51b87cb883e1094451450380160ed41d88a0901661f5468887cb074f1774194848901660e9c12c837d0802140c0c647cb9bbe1f2a45fc2d513d5182607284b486d70ca416d8489016634441d386090b560df40c6918500f6103c1b548a788ca229a45cc4651165005e00b8294916b0b6445248b3857e0ada458c2bf1431229e15f88a5883e0ada33bc2d705b62d3223ec47b10061ca43d68bc5236e444c67e84990c7a16ac072809d08f90a2e4fa800b05160ec44f9428b892a0a2c0a144cd885a19da145c4cd001620fc560828a899b12542668142881b0b9c20644cd884a1334451c489065202cc1d3837d066a3eac876818d1e96009403d8bfb1bb122761da89fa8e6f38b4119809d01ca1cda206c32909123f943ff8131025e02740728d11211216ac6c6840c911738b48c2809d11151fb620f9184851712343f68bab076e2e84059832910c234441d3851505151fb624683b1076a118c5d28bbb01660ca43ea88611a220e9c5bc85150396103c21691e317711cde24483291a22422427e840c8e0f15c491a455d88c626fa2adca39133a26d44f889df1a9e058413c821b059a32f2205c99d136a15744f844038d0a182c06c8736864b0c5c192400b801638f2108c4271cca078c79f400b880602cc3ea82110016102c38388b30ab6272a383c0b313920c243ea89bf057e22cc56b89c48423100c10887070fda02cc232889d11611fb645187078422100c00591db06122b0416b88b7040a28ba184c2fb01661c1a108c40305ae) (ReplayFast.packedGroup 6 0x1e9c09e87f30ff629841d7876716ba08f41808b588263007c06981e7004e0ed4231800b06de04f40988bf715360c042068bf2826304f41da83b108c61e9c3f987fb1fca1d9c1e5830117a204c454e436f83ce034c01383b50762007c00582e5027a160c23c8463058a1e9c2bd87f31fd205f43ff847d081e110454041e780160e2c0f3838b0016034c01383b1003e04f41b7883f168e45d420d436f827a06f423184cd08fa0b9c7f4816d084a0dba1c5c00b01a6009c1d8801f07163c34291883f141d148e7868523027a118c3d387f30ff63f943b3853d130a04c623d82e3026204bc24c809d01ca17aa29eca85047a2f521c5c00b01a6009c1d8801f05ca04f41c5841b107e283220dc47908c61e9c3f98fe90ffe11f44168976871704f41728463071605b623c8463058a1e9c2bd87f31fd205f43ff847d081e110420d40d3804e0ed40b689c502da002c06981e79e1a272a069c00b02da009c1d8813d03ce034c523886914b5034e005802702da079c09e82e701a5079e0f384cc884b10945a341e78762118c17389c7084a26f20b6c027076a002c0b681e7060228cc0b680270a7a002a2c1cbcf23b22a6a29ec13d076a25fc1da83b109fb476450441e782da009c00581e70795103620f91f320ca2e721e5c13d076a088c4bf83b50796107c51743cb876a118c8f9906513d5088e1da8a3283cf05b4013800b027a0b941da83b108c610344bf888b141105b6013801f0016079c0b683010762088c41f8b0e84470c041d88869141d05b6005813d05ca002c00f802703ce034e005802709fa034c4b6840f091218440b6853b0b06187c32d861d04460f2a069c3b101a620fc4d340d3881e1224308886913c603b468190b10b5618f4868884f10aa034c8a044fd88f20ec42318499230a1eac2d58fe5095a269c4bb86111abe278a0f3c3b108c6079c27e85239e1a28e227ec13d0715109620f888a871710941c591d9083e2f4a212c98305ca222c50641e783ce04f427e841f084913f62128f0d130a3c34231847b24a2126407287ad1fd246fc1b5876313bd10967868a3683cf079c09e840d883e26041d883eba3b2282a0f3c3b1027a118c23c84990f5a3fa43d587ff07d63ebc8df840d12e6079c4b8440d88f212643d58fe505ca46142d592930c7a494467e80e5013a34444f183bb13a10fae505840d13010e2e20f8a9e86df2d7c3d38af6851326c434d89a284230df41e94027804e0844266800a804f002c14483010422009c09e842d08c60dbc24d847913090dbe3d587ff130a11e4172844085130844005836f027a107c4c0423193060da4630897e84230844231847b09361eac7f2823108f6418c4dc4231842208c400f800b1002148a108c211004d08c6013801f00160a2411884cc8513002c00f80270462118c14483010b620faa144c00b003e009c118846306de0a2409e840f0716122c82a85b70a7a227c06083708717107c5504289881e11e4172849b05121eaa1b7c425004d08c6231847b09361eac3ff821104620c0425685ab236e272a118c38b042208c4786841f16c108c61c5821108c611ec24d87ab1fca0dbc23d841f04610dbe3d587ff178a18f47f2911301ca0eec1b7438b8716084427e89cb20ca1d2a27ec2110e96118c23d849b0f561ffc5e2863d1fca444c07282110f5a0eec27e45eb881e43b21c5c42d1f6d0846231847b09361eac7f282e30c1204ba013c00b003e009c108838a8a4711ec4e289c9103e26da1c5c38b099b04f44b7438b8602118c23d849b0f561eb47f28fe907162d8c3d3906315f2184459b438b88c611ec24d87ab1fca0e2c6af89b887170ba413891cf053633da108c00b004e118c10883010eee16c409e841d15090846005802708c60844180838b07d704f44c2421188c60b8c1f5809d0422009e00584cd0bd6002c2318027099a11ec24d87ab1e1a148a266c00b0d56133409e874b12dd13f67f480cc899b1aac24e87af0dfa1eb47f4800b004e007c2fe84cd09fa0b1c09e898509160bbc82a8f170dca16dc13a863d0dfe1cd43c587a713051e2e51d8a4b10fe294239ac58f19251bfe05f889e89fb17f4266849d0f5a3fa427e848b20aa16dc37f813d0e37260c3d3896c8dff0b242c78f1704fe1b3e29f85f889fb12743d68fe908c604f427e46ab893a1eb47f4800b004e007c23188010d5604f44009065093a1eb47f484630bfa260c27e836905ca19068c2817d0b560efa2fec4630eed17ae09e841a8a4749cc207864089fb2a84551877314cd102609e898286df1eb47f486aa86d747cc4f841e788c64a4c31e8338804f118c005813d09fa009c207887d06de1b3c1e2848b20aa03940f38408804f1c6c00582ef09161b9431e90550b56009c27e813d003e118c1b5877712d6227c060885e86d712743d786fd0f621bfc23185fd06d6148c34a85eb0ae22d7a38dc4fd001604f4231871b0eee118c39b871a89fb002c231906506de12743d68fe9027a007c400871b019a0b8c92883eb01ca02742448867028a079c8718a370c7a1cd21fec7951b71009e005813d08c6009c207887d06de122c82a90650d9e204c0f3c3a1113d009e005878b09160bbc37284fd093a1eb47f4801f027a079c1828275019a3edc1fe8fa9113e3d1c05f80c11c4a375c013883917f5079e24e87ad1fd20b1c16481e70199))) (q (q (ReplayFast.packedGroup 6 0x2b2a00fc2db05b22a2a008c2d9191d002e008800b009a0084058801f05ee41fc45d401f8022007c4fa41e78ad20c3a093c547024d04c615e91a6804338f400fc13d0022007c010830114350086008897900160044026801f016a079409881e705120edc19285ab00421832192cd0310e60394076840f21da2dea144c1e703ca11e424d87ab1fca418c4f241e783ca11e41388f710f56079c24c4131809a004450a401f801604c4008801f021a2a2a00fc0110262002c144841f0022007c8f9800b13ca204450d4289821a2f92098c00b00220a244bc804d002228541db801102610a264bc8a17083e0c9424e40118512004400580b10e190a26008800b01621f540268289075e0e2c1dd83b5117e212c1da89af025e310451843bb8016004402683af07160a2405887d50776212c1e5820b14650f2e44a8b0325162c921ddc46306de49aa1d7c04d002204f444e8011027a28040058011027a02c43ea846313c21bb41b7c5ab02ed0a260268011001602c409e87d506de0ebc14483b51466118c4d782bd06d228ba1d7c00b00220e2e17b8373816241fa1b7c46311360ed45bc8bb909962eea1abc07d01890a262318289057a0dbc1ab8a3686df0af4231847925490a264da89b1083e0a221b4c47905b622921abc8b705570b544f8429184ea186212dc5bd0a69088e29985f68373096c3814011802238f20b6c2bd1341040e4d187a713dd03ee1da92a6805f26944c7820913f5008605a8d1080230084008800b009a03ec180802f05d6088c155923908f628c460187ab1fca05b483189ee81f748e44c1402fa47228e2010c00b004200bc4bf898100e604344c24073883e0ed42318479112e125c4b987ab0ffe02d42b3896d041225ac137870303e61c8c898402f80420044005846305220d5c039802f06de107c309836a80e711ec1b99065136a28cc51b8c03083e1ebc39086fd04122674137861b055606dc0dc913100e6428c33a89df020603ec1b4407387ce0aac89890a30c7a039420284010d2a046408e8f611e52148406e807286e7419451c435788f6118c0058329005e0dbc20f836b09321fac1ab436f88c628bc4f683b50d4500be4f7802f14690a46010800b064a0a421b4c6a700310d5e175848b20aa1b942e6863d0cd60a2a194c0b50acd0a4623d84630932126c8ec83728043002c11b801108c60ca44c289811306107c8f182cb12e62004010918912e225b44b5923d02ae3c541d8829112ed0ca600582370022118c1948a371472107c165836b100200848c489df136a267491e81571e2a0ec41488a0e865311ec23183290932107420f83ea8653002c192c4c10f550a4605a85c31a2100862b380bf10110046026801100160c04010898512fe11e456a84d906d10086180847b05220c947f29063065209c47b88a33004226d2194c9eb0042268a192c7ab0fe6300c3d389ae852311ec18082eb036213641118a33103e277a111c47b08c648343d58c030932107427e416d84e233da026c75700150046005816d0446013420f9195052225fc4b683b500210a4620f8463047a47cc3d68fe90f4e41944d1404da32a28bc4c0804d1361088e0b6800b08c60ca420f82230f561eb47f482910f4e0c944b642919fd246fc148898512e2478c40089728447118c24c849d08f2088a194c329146e11e4517802113610ca62318a37145e26041da874082db002c0b68237891647120b6c00b02da08dc05a85c31a220c944c2896d12ee11e41d88828864b107c231823d23e61eac3d68fe90f4e46fc4da89a3134209a47b8429183620bac906836b13be095e13487c282db002c11b8a37130226c4173816c846f0bac0d891ca834712241948e431a22292422a809d22ba0a42097c575229d02ae37b877e810b03b43694065862e17d2013c0790345007e230924b09a2286a008c56b032d002e00f89bf003e095c00884610016286c40a924a8023004400f800b027a25e2008c00b00220c0412b801f14350046005801f010a095c19282e308f604f42448027081e213420f82370d7e0bbc19483c50e5e12d42038be301ca18f4339866b0cde04bc85a8b8b0e521fa47f48b73032e2c5c1ab80ab015e019400885c50c4618e41f0435789120ca41e284070cd634441ab81cd0c720f6a013d1f3004e095c0058489003e0dbc5c7872f17190dbe00f825720ca286a013c47b09321eb4928801f06de27947f491bf01ca095c00f800b143619cc013436f803e285a192cbe106022f7c20f91f320ca2e2212bc00b027a007c4bc8085003e285410988070ece095c0f3849c84af0edc09840d38b5a1fb2042c01f137e002c786801f1436002c04280d303cb48e492540d3810a002c09e801f03ca002c04280d3003e086420e923923b22f0a042c0d3001604f400f836f12f21184244924b142e1af416588c523761b441e28c450ad21604082832513ca012c33a8291010a0ba412b830486df04f44bc836f23b208da1b7c2e522e6461404e85ab227e286416583250da1034e005801f01a6119409e836f03cb079420e883f14f90796172813d230a16ac2fb854903ca290c354886d0182221a1b7c4650432079e20e8131a3b2280a069c13d12f2119423e8fe905ca285c20f8c45237e1c24119863d01ca2794013c3bb13a5007e0698027076a0ec400f800b03ce04c45a18b5b0652) (ReplayFast.packedGroup 6 0x732187c4630261029e07080df07da029a181c6bf059a31dc0d982f50436048c66e816702ca0abc1f6859a829f30840a78671206d0aae231847715960084142828b93922b544e241e7819a14ac01740cd819a04ee8ca802e81f716e42d9873c819b00bc00580cd01f603342499025027506564e789fb23e227fa09dc0cd0826118c23b84990f5a3fa409e88a908c611dc20984990f5e1bf44fe813b0c1618cc31086910c7a0d4209dc2d108e21b542cc85870892391c1f440fb827a27da066c46301f604c430880cc826325d401089ba819b03344c082c912de04c44bf9189040625aa098c2c9026248244c1413183ba25c2066c4630796118c23b841309321ebc01086fd0f5a3fa417a813b019903ee098819508ea11ec53c8f0d204a2a3c07d8a90832b118c24c8c03032a18442298bb2832b3394786819482631eb43d78fe90dfa27dc16491cf05ea288420f81310277123c18186e5097612dc31e828a8263288c231881c824f104c15b402f801600bc09384630262289423b8413093226d40fe89cb0f563f9493c89850416434c519413188c604ec0988a2508ee104c24c87ab1fca49e40f389850716272a0f3c477082612643d5875505ae08040f3828713e226747e68205146e094c51941e789321edc38087748263289423b8413055604c209dc4630276086c5128477082612643d58fe524f2079c18786bd130a1a644e5430f88c611dc20984990f563f9493c81e70f5a3fa410d8985139628e434c82bf0d9615a415041e789321ebc37e872104360b3412481bd0402079c35e8985133a102c1798c7702c209ac6108403146d079e24c820105ae1eb47f48225037a28e42ad88a7146d04ee512813b08c611dc209849913961eac7f292792406261209dc46305ae289423b8413026312643db8701252a277a093c02f0262049c09d87a50826476c1b54131824e00bc005813105b611e43b487ff0dba16ac0a58313138104c609889aa82db082c50f414b83fa26aa093c1270f4a04ea093c02f0016049c0a5836908f205b43b787671806287a0a5c13b005e049c00581e70296118c20988990f6e1c0416d91850b560ebc187841311321eac3ff82131461052e209814a83cf05b423c84630ed21dbc3ff876724de2264601863d081e065413686ae824f04ec017800b024e079c1b4c46308261c9c32a82db08f222cc4f7414b88c6052a0f3c463024e104c3938647075e118c44c87b70e020b6c8c285ab03ce0c3e16d82ff057e272465a898283cf118c393863d0402052c51a826d04a62914179903682970b6c951412788c6049c0f3816d0ed21dac3b7876711320b6c23c87ff0dba16ac2ea814b06262d4a0a5c2db08f21ffc36e85ab1fd20afc6209245029632d44e041e788c605b43b4876f0ffe1d9c9378899081e18f423181e714420804358899483cf0b6c23c841f114e478c5ca412788c605b43b4876f0ffe1d9c93788990c7a103c20e841f1442049c502416d85b60bfc15f8a22827700bc005813b03ce0c3c0b6836886d7118c0d2436988c6104c39386470caa0b6c8c285ab06d218f44e689d9076a056410689b70a02262a1b4c46316ee2da41da815904162cac8628afa82db118c20987270c8e276c4208463082622643db870105b605b417f430f93aa079e16d847908c60aec8fc82b70ede104c3b38c03143e47e43b487ff24de18f423c82db08c60aec15b840f001e118c23c82bb05b60adc2098369144104ee017800b0276118c20988990f6e1c048fc89dd08c6104c44c87b70e0247e43d68fe90e4e194c3278647057e05f4364856d0aee208430b413b82760c3c231865f06d2288409d83b108f2275416d9097144628142d581e70529069616d92a0827711e4231849b0f6e1c048fc89d481a318ac33c40738caa465a026c413232500be026802f1402118c005813d1526289420984990f563f94519898515960084096836b050a272c04e8ad514720b2c2b389b5041246244ce402f809a118c005849508f201cc0a189f7082612643d587ff14fe27842318479082612643d587ff13f60ed40ac89bb01620fac09d89fd0c3606dc2da802f04e6140403c80d103490fae1da846302b2159c4dd407388f2118c09e83eb082612643d587ff080e118c23c83af12fe0ed40ac896f016a159c4b68829130601cc91d898087d704f423c8463143e25ec1da8c0302b21eac26089c086df118c4f380ed09f60c3e1da8a1e843329fc52b8dfd14e101363ab804c82770dbc3cc404d88c6002c0268219027a28044fb89bb08260b9494991850caa16ac4f082f3092202cc09d83a901fa19645008463230a16ac2fb421988c62a4c2028219061e104c91d84990f561ffc1f58407875e29fc4b94405940227dc1d78974861f2a4c2318219082612643d587ad0ffe3fa4187846314fe0ebc4c189730f4e18444b643af85ce2b2a10cc46312f628944e08219081e10745028547095a1d342d585bb1a0612ac07686b504e2279a192caf5001e162c2c0818e809b118c00583af083e0c9409e8a01009a27da192c3af064a107c54984990f561ffc2028fd51bfa25ba202ca9309321eac3ff897b13822ffc8b943af875e0f2a1f5c36b13090f2e4e38a2100422602026c04d13750eee09e8a00875f04f44fe4325944a0c3e4e5802113090a264c08419009b191c949402185c6)) (q (ReplayFast.packedGroup 6 0x28640bb8197142e18444d4413b942a05dc2e090ad142d034609e8a86800300bc50d8001005e002c50889e500e7104c23c82e10caa01cc21c87088003040c0a7813b02961af405d802f01a2048c1798001082611e4017818f08c227d450a89d30c5247e415d876f040a425c3b3855d0b561274058860d1c6210cc1ed418f814e1edc38089f523f2274a068c41308f2063c06880d912f203bc17386d2831f25e44fa88a113a5053e09d814b005e1e944fa8a170f9a274a000c2cf043631dc13691110c6e158c11f8001205904ee09e802f020604ec0f2814e8297492c005802f0176284405387ad0826052c50c8fe9142a063c4fa414b827a052a0c7c2db246a176c8c2418985be19343df407394fe03c4039416d883e1bea05dc02f001605b405d84370cae492c50d87a505b6274c15d91f9229a1f3484b876913ca285c2d587ff15ea18a436d863d1c8e088c0c340bb82da00bc00581891422286c20980a705b61c9c3db86470caa1c0450b89e5252a274c68e80ba831322c45088a1b08ee104c16d82b682db00bc0b6813d13e905de50c81dd13a505b6081802f02da04ec0f289f482db040c0178a1b029f285c7ea89788297040c017924b0277029c3d58fe512f2136c50d4103801600bc50840cd8a9209cc2fc874d0b16063c8a886ac81770b3c315854b04da086c2c5858112aa063c3ef40a788ee1d22017c0a7005e118c00580cd020602ec18d810d052604ec15e816d08ee104c24c87b70e0207f46ab89b8827726bc102899e81770334053802f08c6002c09d814b08ee104c24c87ab1fca1e6c93c81fd029e14bc05d88ae829f07f4086896e82970af4231814f0a5e05b209dc463135626c420887ab1fca49e44b6852f135e081445785d102ed02ee4c990450ba202ec072818882070334053802f08c6002c8ed813b029611dc20984990f561eb43db8fe51fd21c0493c871b1aae35c4081413b819a029c8ed802f08c6002c0a58477082612643d68fe9032a043409d419585ae07f445289b08297052c08689c0829f25ec510847b116904ee92c899e819b029c017800b027642ac23181cd082611dc24c87b70e021ebc39087ab0eaa053c10680cd02460bec65c8205032a22b4059825901ca03f407b811d02722bca0a7c1cd08c6104c23b84990f563f9493c85c912fe048c17d8cb9138a104c23b84990f6e1c043d5875505ae080494a81e7050e28bc4ec89991f9a053c4f541e785ae4a5410088a51aae2bb45bb814f173507368ca81cd040a27020e6c5c9143d06564e38989029e05ac4dc414f85a2053a0b5c2d50f3a355a0a7c21b19ba053a09dc0a7005e118c005813b02d6288c23b841309321eac7f292791102272465c898282d700bc053813b08c605ac23b841309321edc38082bf021a065414541318c6204c20b5c02f0016029c09d919502d627040cac2d7249105ae231876b1fd21c1c50f413b85fa09aa098c1230f7a09b41818b90825b1edc38089ef15c62772066c2fd1c79029e053800b026203344fb87a508c605aa066c13d0262029c06687a5005e04ec231841308ee12643d68fe90f561e6c7f2871b01de04b404e81950555033609880a70f4a00bc0058f0d0199065682285d10311013606c804c83130ea431e831f07ed04c6053802f026204f4297810d134a27ec0ff89ba82631254098814282d711dc20984990f5a3fa44554131814e00bc0e68463001600bc7868131082611dc24c87ab1fca08c45658021025a0a1404e91cd051504c60e680cd92f6287c23d8c030f5a3fa44158a22814f029c0668131005e002c71e816b061a0b340c4816104f2079a0c4c46313ee11dc20984990f5e1c8410a898f023a01ac0ca8da90d3a0624794419580d61774350886482d700bc71e82fb06e6002c672830f005e38f424982fb059a118c0b5824508ee12643d78721043e065210ac0e506190656231847709321ebc37e87210f561d54140836901e206545578ac905ba330412e8fcd01b2182c10a4195823a046403580d903290da65bc8b2d04062ae2122cce509260bec1668b3917662ed41da92a704061ebc5628721043f0584059825901ca046408e80d900d6328431b91111cf2087c122416b9c7a00bc0058ce5061e118c2ee90690992326c28a801b0b3e02cc2ff860504b203944fb847709321ebc390816b02c23fc48b6416b859a0a044c7824102d6221a187c02f04d714bc71e41e79aa6067a0cacda91cf2224a098c13d005e4654005810908c604c4209847709321ebc390802f05de0b34135897301e20c1413a811d12d60624756413b9e1a00ba098c13d005e002c786836f12f50336053802f0016033423189f70262104c0d882f913c247cc82989748263118c4fb8477082612643d68fe902620654855813108c611dc209849913c203c43d786fd0e421eac3aa827d023a01ac09d8b6d16de2c9c3268203211a2fc455b413b81e204ec32689fc8263118c297813082773fb416e89ba819b04ec0538463001600bc0668f0d027a04240f3897f076a25cc0788ed28463118c209847709321eb47f4823084d7118c0f3c41300421cda0e6c48f0e5d0336786836f027a25ea053c02f0d7e1254066821b014e095c34c8142814f079c066800b014e27da0a7c21b05ea09ac0a740a7805e0b3435f830f18ee0c0c0d9821b014e091483486250c72) (q (ReplayFast.packedGroup 6 0x26ea117c26501a1034e09e80d3000a273a069c02f01a5084e078864d07e9034e002813d000208bc0008a0105ca27fc232821313fa09cc06989fa842711940008a01056e27ec10988070ece08c405389f68463280423c8231092e10743c689f2846327ec1db823113e50ade139800085570b941099181145d08be23982cf024602cc24883b1061905ee0bd80030107020c25a412d85da2b7a002c12d000a26da098c5ab240104b6002812d055608bc002800105ae04c422589d90517082c4d0422f845e0014132812c845f001400082d7024604c44ef84790166124488083b10b560ae484b4131826208ba132c4930166410a117c0b3092244044ee89df13aa16ac23286f48263123405987a9220227744ef89d10b56119420e9184800b001409880d10f4a0e941458265074904c60688005138e0bec4e0847708260c4429789c5056e2724093822f13721eb40988fe9032e267a188c2fb1382104c23b89cb05b60dac45c89c885f711bc42c4273824602cc2488f1f017716ec1ba833f02a632a2002c27301a2001405d9065051502ee00286830bba41a428a8493024602ec19f867c81770994002c001000a0c4405d8005059e0d12002c001000a1a2c1818fd6800b00141b480ba800b07f44da8005136509ce198802f81a20a2c139802f05570994145c2fb0d7e11bc155828a84cb048c132433186620ed418880d0876b0b3c068834588e63f8c09180b309220d121d8c473068a3f8a198c3b1005e048c059849122020cc42d443b181a21a2c05982d71e3e16ac0fe89b3136226d42329185083a104c4d3883f13550e964e4800513950dce23289dc86df19748a5436b88e62bc2093c47705aa0afc232812683bf0484076880f0256078c0ef875286d3025c2ca83968553085c35d8d5f05521ca2198c51706373f5c19f8588826b419c1bb8397219204d2189c29b1e350bf60888e8e84ff01ec03b801882b70bf40ad8be6848b024c64641178f4a045a10fc5150035045e08b821f24161d6c10f40e38012038a10fc117043e06c488f8142846310b4451421f93f2087c08b84710f9618cc11885931d3a25f405984c7062e1c142f9421f843e289a118c4710c421f2a0ddd29d0285045e3d28116830f16442238d210ebe0a642dc86e30a2217ba0a7c489106e087208bc187247206ec1228187027a053c08b89d7046228b208bc4712376160416586d1020a045c2dc827f0a6e17da118d04f12f906ee0a789e8830f26b44eb89f90286053c12281870dd20c6c8e1829d13d2085c50e8a2d0dbe16ac0fe83a51385061e4f4818701620bdc674821705aa04a4514823106261f343248769143a1d540dd8fd0862747e451642a985821d448d686ea829f09140a782a9059611c48dd86d109e218840e783128553053c4d682a903f6270a154c2cb2312265a0a7c245029e434c0a1414f93f226b40a7820703fa2ad20dcc2e71fca1ffc67e9113013a03940f98d3d0371053e0a787570489053e12280cd029e0aa44fc42af81661e02154ca2905b635040a182ff0ed21ffc8c0818705522c620c3c1fd1385053e1228a2d088e053c0a185dd0cda0abc0c386ce862311cc186423f883208fa122c7a5048a1d6c4fc430f85ee0a3c145430da0320c0e0598491220217942d4425d84ba264a17ec41708322f2a15bc2cf016615ba155c2f301661e0412ec0fd01ee097213cc37504f10a2e248812306ea02cc3c0845f0f46422213cc83709123c0c2d485e506620952139c48b08e61af41ba826b106e09b6057821d072109ae24584730d7a0dd42d488370662097610e902884b3123c05a90f484ab087489a4245935a082c51341b985e206e211fc647228a37f2118ca2d19d225f2111c0af003107be17c84d70886470437285c703dd087e10289c2836706cc8ce40f588fe03d43268255050e1e1a10ac5ab04c1079e94b8647082a201437e868c83cb16b413041958c2a0eaa0c7d1f70c0505de09c81d482771b4480b84f10b46157c2b041038cc20c4207dc66304e203ec85640d1805e1e94096402f8206492c068802f0276286405387b70e0200bc3bc89f481a30344096800102d70bbc56f40d1805e002c0688a110276492c05387b70e021eac3aa8a1702d627d209dc02f02762792068c13d2496002c017813b031e2e1c5ec841f23e60342096c13b000200bc005812d027a177431e8a1113a627944fa80f115c647bc7ff412d82ee04b20c4c189087247ca096d24b032a04ec0178103014e1edc380813d13ea04b43bc89e482bb139c0ae41cd81e203bc5354195827600bc005924b1422063e209897923e627920a7c4b7029d04ee09d8001031e124c017819513ea073450a820b040a26a490189be839b111c83485dd055e16e42c5875e832b1cbc000418f82761e9409d8177800200bc0058a1112f2274c45089f502ee118440a4177804204344df414f8b7214b20a5cf0d000104ee00086bf005e002c925813b1422029c3d587ad1fca3fa450c89f524f225e4091814b029e28540cb820513523fdc4df414f805e0004005813b142227d492580a70f563f9493c8979143211dc6b88a17114e0b5c67489be8297492c05387ab1fca49e44bc81771ae2285a09dc13d001600bc508813b04d20b1c92589790c3200844df413ba496002c01780011422029c3d68fe912f200844df813b005e) (ReplayFast.packedGroup 6 0x1194209847709321edc38081dd04b627f494a82d719d2271a12dc13105861194209847709321eb47f486c90c161b2c2b487af0e421eac7f281dd04b6099483085f90bea3c4429d8269130a283c4ce80ef24c909a62d5841308ee12643d587ff00e60ebc36b874712e618f44b78e47039d09964c084db146d095e132841308ee12643db8701075e47e44ba422f84fe18d20c3c9b9134607ec4c64131826204d40c3898311423c344ff4187845e04c209ac18701a104c609a80d1026209a40a58a3900e627bc09e91cf13060a6c07790b11a0618f42d59141062104c609a847701a20aec45082571472260c098909684d34a7c4ff4265940222844c24135826a052c51a8a391faa102209ac13513fe28d43e68a38826b034412d844b026a0b041328a0119922612132c2651faa22844fe426592ea1f344c0425b84e6034209ac1351349095e94f80d084ab14ec2fc4223a52a3fbc8df42139436112c51c41518b2a05440b48097218d07460478222836f0afc232847b03a21f9c55241b38832084a0b4c36902d1037e23780de82bb0b640db40af815e0b3a014c2250051023e04781b2806b00d40ae423ba4ae3c5211cc96f03f625aa10ec4f10c75086e1608157234907462328264836f0b9c1718b3c8327085c7f98c728313277c0ab899c82d7113422c84b2826b26c43e689b4823733cc00240ff856e26ea07cc68b115d037e09283c90311034e58d8825163902a62328a34801712541128029001602a40688143059a06c417587c3012e4a440e840cf84f20b92054c0a9044a1d5c01440a9801612540a1822500521364068800b044a00a424a846f0286033c054855701a6103c5e48ad3078a08ec06f40d3844a00a424a800b0286033c054855704ae076c0698109086a3b547e580f91bb203040618667014a38a47db85e90ca103e60c98a4106b63eda069c225005202a4001828e8153002c1128029092a050c12b82eb058e0c1407c810901ae1e94298821d017e11bc19680d2812306dc05483790122021a07cd09f0472433206fc6891031002e06882250052002c237812309220cfc10c80df08ae000c219885081c302c417b8fd101fe03e4185821d02d5037e1a4920081ab096c0a9876d0ec1033e163829080170344112802919e6034410d800b044a00a41c580df026a025404880e1132616d47fe80d5019e408a070c0b10236264a06fc22500520e2c10d846f044a00a405882f701c2264c0348531043a037c06a83e31bce07d486440e18436002c24a843508de089401480b105ee034e2d4844f0f8e0e4406181f506da13ac2d0400b844a00a405882f7024612340058fd101fe03e410e816b06160384069423da17605fa070c2250052002c10e823d02d60ffc33b80e0847b06c4166921681c3087411e8003206611bc12a80e106ee432480e423d84fe0e5c842836c8437034435e8225005211cc10cc25d061d05ae0db8cb681a70f1488640cb88de0dd413640298196104c069804d000a00a40b58219047a1dea10cc41301de0b8c01084390f7e18f423280d100520dac29489ef00e628e20b5c0d3000a0134065802902d60a4c068836b08260ce4176863d252626120b5c0d3000a0134065816b12e601cc4c2416b82d600a20c4c6bf091e0eb2014c413058e00a417180ef004210e423287bf0c7a062410d8269047a40848c686370c4a0d4451c8fd514690626014802108ca1e944f78189146900a610c80d100524a7429582ed0512261210cc0d100524a7478682ed014e1eac3ff8219130900a6400802901a2104c1f381090cf60ec41da835d05f611944428a7501e21934770435d81a20d741d243b594e201cc55043b194de01cc54e43a5874a01cc4b943a583fe2952014c3a508ca029c01487ad0f4a3fa415a833901a219c433685891fad00a64c08465014e1ebc37e87210f5a3fa43d5879b0eaa104c23b897305ba03c43268fcd198204741fb8695050e00a43e486ca874b1e944c142fb87ce042453980f103fe080c5298a45012e09d40b08ffb10d63acc1ec8684834f15340d3423d81b20b8c23b80ef0da5032e186800501a60e940658f0d029625ec11e8adf05f6034211ec0d1012e16545118a251442338411e86d90f55032e02680d3061a0e94002814b12f63c3417282c7135620f45118a250196288413b91cf0212279c0768eb88197107c06543a5874a034404b8530874b01341868345943e07fc4d54331862e0c42065c2c501950ad615a897e862317d42fb853302a50c3613c800a84671afc2ec414d8b7e17da065c1ab0d720b8c23d8121093208cc8f18709230a05f43d586450c7e16bc2bc875d0de6032c0a642fb854a0a648bb42ed88ca260a172c46514450ad64b68197130507962b982c503c909e60bd82b50bb109ae24486bd08e609ac13c42cf891246f215bd239139109962f085e704c1052e94e814a809b26dc002804d01a603441b5816b12de099420989c101a2107415b42659392119423d849904ca1eac13b82e9043633dc4e542b78f1a26f2132c96f1392242c4dc404d800a0134069423190e63364716404d938e25bc0268801137231144e5404d81a225bc20f86bf046211948f989b9009a17644e0404d847a1ebc39087ad1fd2119456582850d92182c02687e284631e944e4418981de107c0c440d39c7a001600280d3027a))))) (q (q (q (ReplayFast.packedGroup 6 0x256068880d04f2034450f89950a62025c10489aa805f00bc068408381a2104c0bd404d809a48e40688029005f104c017404d81a211cc35e8001092a0622017c41f04f22882014c04d08f200bc01480d10002020c054809505c204f44c182ed058605f424c91850ad21eb42d580a71fd217d415a40a9805200bc026808308f2034405482e100e609e451188b913ed02a623c89ef13c20b6c45c4095827a25ca041c08300e60c34068847300021af410c897a8107034423986bd000208644b9404d805e00144c283bb009a001451c802913e200bc4c280d1024e0b541118a2504b628da026c02f01a211cc35e8001000a02ba017c02901a200bc026808308ca27bc039817a810747cc1d780ff13cd013601780291c7e48e423d800501060c340264083a29a3f544f6404d93ce209c3f4402f805200bc00289f1121628e2017c00101a2046c23d8121000a27c44da821723e6061416f80ed058210ec39682970f0e06a450082eb0e1500a60418029009a025409e802f04e211e4068800113060bb4161817d093215a43d68fe90d92182c05382b501f62f6c4bd40a7812e403a017c13d130200bc4c1409580020134014808308f2034404a80a704e23dc43d580cf0931029e0418029009a025409480d104f2077204ac00108f203ec04a82711ee21eac24c849d08ca28c407785e11a0502561d78fd50151013601480830002013471f843d05da029a026c0950052020c172804d13ed0256068846f0052020c000809504ba00141768256812b228442383ae805304640148095027a049406840958052034408c929d0002046c041809504f2287a04ac00122be034413c89ab04122652014c119027a03440418001023248e494e8135253a25fc08d896d0596165c23986bd05e202d41ba8a5f02d614c408280950b4a00a4104896a826b0f740778fd51a061784517412584f225ea08cc0d108e6000412e8e3c81ff0b9c11880d0814f01344ba408381a200140418a39024a0b0c232800501a203ec0538a330f5a3fa436581970ad23f5c4da4083800a034400086bd01fe00140418a01247228dc06882cb0b2e000408d89b5058204f44c280ef016a0dd409a906701b2025408c8f750b4a1c7c14680290ea2061c116413581a211cc35e800105e20dd452f816b020b11cc65483e303ea0412041c0050002034435e808301ff0a3c5124083800a000406884731142020a057c2191309020e12e8984809b0aec0d2402984de4562010c1b105e21df40e790c4800300a4002800104e60082014c021000a04d2010c02112de0084026802901a209e404180fb12f5020e232897f12f6104c442404d892a2b3406880211306112c4ba896d029607fc4bf4029804200144c24021804200a40268465010501360108029009a034413c89c111423f5407f89c68107034413c82e715962702014c021000a272a010c021015e00a40418465075e034413c89d5058611941d782e304d2034423283af026e281420e8640826f37ec25685690429020e0578021005211941d780d1026e27644ea815901060edc4e8413788ca0ebc06882c304f2287c2d681e504c204dc4d54021815e119401080d1000a049613c8a24815f034405780fb02f6034424a81ba815f02bc068812502da05ee13c8a2282db1af406885d901a2112c1a241258052293c077872d1a06201c2d682ab13b228c491c88a113f502be06880051472049407d80af144904960028a3901a228cc0928a3723ea07fc4da4125800a28cc51c802913be03441bf8213136a05b4512817b04d60494065416d883e0b8c23d81210042293c0778f75087610e4394872b1fca1efc06e92250e421e7c37e87ab0c96089c08e83f3236a417424e414b8296260a017c46508f205b2002c02f1c7a001412c80d083bb09a4511417383620b24807929110b90016002845d01a10016068802902e60014026837312e2008411989d482e705cc0ee813d060225ec23d848f052615fc3e989e683bb04f40ee817301a208cc134ca21102e25ea0eec173144608cc0684173827a09a423280a71e1a09a4232826d03ba104c3d68fe9032e05cc4b7899f23e618444dc41738f5a3fa43d587551e1a008415a83cd0c2225ac4b980f102e509b64e2802112fd07760ee826981a2272409e841308ee260c171802101de1ecc21c872b091e037c3cf80cb07e60c7c2d441dd88ca07741364265884e09ec2a486b50d66452431683a3039e17c212dc12308de220c3b283c5084e13e20c9c1210325053e06080a4815f11cc35e917b06ea02bc0a74239816a0f7a0c4c2190285061e0c489b4826b03441818dfa8237025c2ce82d1200503ee11c80fb0236104c23b813508ca12643d68fe9030e002c12d8acb00420a1402686cb0b820efa12dcf0d14c908e607d811b082611dc11c8135830e04d407d800b13b9061e07d81870016277c07d811b08ca002c1d789708473119424c87ab1fca002c93c8970830f03ec08d800b01a2061c94f89dc830f002c098c97113be3f544ed411b81a2046c07dc25b02620b0c232841301a211dc0ee84990f561eb47f28fe90d9615a413282690bea170413680fb1e220da40c39063047225b2136c9810042271a134ce3d04cb04f409882c308ca104c23b84990f5a3fa4364860b0d9615a412d822501a209941568f110a7605a427b42658262) (ReplayFast.packedGroup 6 0x25da021c0e103ae03840ee8043141e31144f181b91412081410589bd241e269a0dcc48103b62834070918700220af40fe9205137a06e43b4404381c2075c0ed8a0d01c2008c4f9868305b207944e882bb252a22843b48a050eaa41944f1827d042e03b43478d0d0c7a07a402189bc83cb076c3d28a0c83c3050407041db81c2076c0eec14113e5076e070809512ee1f941258a0483af04fc4bb41cd9ed617a47b741b79e1a025a0d8c0cf025204943e280b4832f3c3407d418d84aa0cc20c3c2df02421d740d49104830b06742ab417397ea2fac5cd4119823207345c3402182820082056c4bb0df100863ab8117004202b405781b7002102b613782eb060a0a7430d4021815a0bac16481b10bc6156405f8515201e075c0b98021226d059e2368116815b05043ab816704de02bc17881b7027a004409280ad1aea03ea056c1b105920bc405685c50efa12f43818347017e075a002c46b06ea00120b4c169030a2aac57041858ae615c45534169942a2aa42bd8aee815b0bc4056416785e244c4385412388d2406a089c1971086371419b8dcc817314dc43d40998b1a214c0a94027822e04c401380b1012e09cc0684027804e033c09e80ff016602e43ea830902d2119c15f848d01f604a410b8113252a0a5404c860b0c1e1da42b48011016a350c0478427014e0e540f5818d224502e60588096804f009c0588309012d009e0588097016606140478d43017205840538145004e174c3dd82450615009e0b08ca1004e030c431830a817302cc0c28d430faa04f4091861f02ce14cc19786650171059e04782cd0166131c0f6816703a60914152830a8247029c09182810a8106160588097030a1d5c0534185827a076c0c3412385023cc204cc2bd01320bfa058c5d503ba06140e781dd03c2048c05880d115ca1ff438087790ace04a2091ccb50b9e1244091831a83c3004410581dd827a03fa0e7c117026106ee2b48ae882a33b5c6ee81111d2504de7b58f6f06b636e208dc5d721850416082883309c20e3a08cc1cd01da2a1a087c1e1144504164198105069e0cdc6e441059b7e0d0c7bd40f987c20cac81d837081eb28545d68a771762079c5d440e593f628bc50f8683003b039400e811702361f9409b401d81ca00744f58a2f01ea25fa00ec0e5145e25fc20c82d924f23f943968769100e4604519801d0d2628c200ec46905ea121c35f80ef05b2206c26987f50dca007414e863d0f7e03e41e0845f073a1c0a072c13f012d02de08c820502a1025609f80e08023003c4b6813f0209003e082800f02822692007c00f016e0042007c9b101ca26d404a89a1188a268c00789af040a043c4cf400f936203944da8fd513560414211800e81cb26c407282d9020a49e4664872b050e0ae48ed87591f9a1f844d140118022039607289aa802306ec45089b500222682072c24b0209025624082bb05b2041445092950f0e26ac3b480e50ffe0252008c0b7135e1204082860723b60814008899f1346043e3ec820d130d02de05b800f839e26940828469021e26c437889ab01de49e4395875903ba181c0078325134218f47ff89a283bb476c664410f839e269416c810503ba476c66482ff13561da424183c5180a043c4da41dd839e269408287a513421a9412589b50f9a26aa05bc105039e269416c840f049610c421789ab1362269c23f80ef24f21ca4395872d0f1e1c843cf8807023a46044da80b70196407c2df89a3135218f42fa87a107ee15a421f8439067a0d0c1c441cf828204120ddc105090e40944d1847f24f23f943b486931366181c4d087e90c7a010c07c41b78412025a0d2c46b1bcd065e035884306860d3c7bf4189935215cc50c412f86f629342b98a8881bf26bc0978a148197037c06587c0830f041405381fd01fd06160538205012d056e26e85df0bc217a47e740018002056a08bc001022d05f60008a6c82f700043ad416d800244ba0b5c001163d05a60008b9882b30004634415180022d520a5c001077104de0008bee826b00045ee4131800228aa094c00113d1049e0008a1c824b00044be411b80022a5208cc001176d041600089ac81ff00044fc40fb800228b2070c001140d0356000884481a3000450940cf8002275a05ac001145102be0008996815300041de40a78002270a04bc001144d02561f88bc4804315a42c7804b004102462fc85bb0aa9020e275913680e711b4252404d8d821b0c00d404385f239ca017c2991e1500a61cd83f8802f1bdc3cb400b969e1da2002c48508bd000600580170002001401780d0800b005c4ec8043139e001409e8970800b005c0148373000a277c06883af04f22752021c0170052277400289df01a200040db820b12e208344d080b52402124417b898b012e06c42e785a90cee0d5c0628f0101c20cca014c01701a2000401489d9005f03ec11c89d48053005c01489cf027a005c01489cf005e0c344ea402f802e00144ef8073026248ec4e64029802e0004068811b0515005e068804d0052103c0008005010611940178413083a02540488a0f140a11e41e2801713e6010c09e89a7204609944bb80d902d2264409082e702ae3bf4154827113c5005e00b854902a2264410389a6812300a40688095000200bc048840f045e0f2484d861d01a9005e16182db002d025620e8413005e034404a82791409)) (q (ReplayFast.packedGroup 6 0x5b41758117026200bc11380110d72035407687e920c6061c394872b0e5a1d3c3758759100e06a40d781ad04a2142c0f8807d0b5602bc8db827b01f6040c0848eb880fb085c0ab821b02ea08b408580dd01b61bda011c00f0252008c0678217005e00440d582dd022e04c411386b900fa02d409e816d024a48947cb88030fe63f0c37381b701f501f601180cf022e04c4017822700221ae4007812900fa04f4092407d842e06ac16e81210326489409387290206357c07d4023804602d456f82ef01f6008c05a813d024a00bc00881ab022e04c4113800f025238e412681270fe607fc30f87a7012e034404c818c80471a0c09e8125005e00440078197004500be09e800f025200bc05a8125188a03ec03e9195014d01f60078241024a04a401780b5022e04c435c807d019e085c161860f03d21d3c3f991a50ee61b1c0aa81bb197501f6017800f024a065c04b81a304ea00bc092800f032e025c05a8129188a03ec1778203015e01f4091872a80fb04a405a8097040602bc0b08125188a03ec8318475231e030c03e81a0824702d41208721231e01ac03e812c805f0b24007813d024a0904091802f09b209dc04b80a7037e3c5c07d4123801e04f4092811702621ae409480cf042e0b0c0918165014d048e09180fb19da05ea091c0cd024a0bac6ba40219eb207847af400f822e003c01080a6801f04f4098800f012e048c0d1c203015d048e09182390021048e09e8131001e008e0ff8096801f003c05a8023048a0042011c2391e1a049407d800f016a00840538801015e120417180cf06d2183c65d823f0ee6049c3f987f91fca1ffc37e8bc5236e18f42d591d108b617140d181cf04021a5a007c6110022008c8e78271027a008409280a703f602bc2a482531e221d3409382550b4e03bc2798b290246133c8538adb0182003a12ac58d06de0cc2129d1cf05360ba4334825e832f02d40948c45032d091612280d1027a04940cb8fd504f2049a122c021014e045c098813d024a3c3407d87a70d6e1fca120c12901da049211cc2c9231100a6014861484673e2c7d381e51ba9087e6e581df1ba506860d0872503a905ce0b9821f0c8e2e7a118c0450fed085602b82290429011e28680468453420c0a5401f8a06465400f421f8c9a05ca096c201023900be096825315be09dc151862f005e16141148547043d08a613b8adf025a094c017858502820a8c31782290182222403f8063045e087e35a86b3043e17da117c5ed075108a61298228805f05040179061018608a6057883500e23c940b18db2825b103c1648adf02820b4c1518277025a18c4213824101b204945ab8126844f0b14008421f8bfe087a0a5c3350295088e19a831884330cd41914215866a0c82005c35f001501be037800a84270d4c00542098a4a002a103c35500150806210800a83ef0d3c00541f5869a002a036c06d001507be1ac800a83d70d0c00541e78682002a0f2c33d0015078619d800a83bf0cdc00541dd86b6002a0e7c5270015072e290800a83270b7c0c9409989120262091c27b0245020e2f68082837304fc05841a782ce49c20b2c2dd03bd04de02684c4824701f40d340e3857e0bfc4df876b08ce334200ac01501c5040e09b81f7054e040c21586610d7e072c09141638696002a09bc0270602050a07cc0a7040203fa07ac4a30051024e04a83a10bed01ee014833280f3143c2368713094210bc2a785ed0d9a1d7c1e891ec808f01746c1401980f201d400c401d96a2007459d400d801a005403f404581ea024c022816300f2045c242816705a2011c3688167022e0f64252404581ea045c2428141230e01ec0b2803f008a08a414180f90016155c09b407b81ea045c0498141230e07542cc802300f61e9414181b9085e0dc419585508373002c2ab81b881f310bc07c407b8046045c07a8141230e01ec005855703721e9414141b99ed63d741a68f6e836b0ecc00540f5822e121403980f5085e045a07ac1cf036a031408b8485230e059c16880f510de129436881b9240e076e254815281eb045c24280f500e507461e4880b211103d6005844b022e04fc0a0918702ce0b4480b86d10b0e1664305802308461e9425f862103a2146c2e580e50fb60ecc50b80f51422274c3e68a1a83a3045c0da844b0282461c0f980e503a2051429089bf07663efa0e8c1f3028a271a0dac117090a08a406081d1039e4a440b386bd036a02541e4839e836b06d42898117018212bc089c113001506d60e7886f022e03040e89291230e059c16886bd036a153c1e7839f0d0d075e53d80ef1765073e0b382d1202e161c08b82d1018602fc25784bf038e143c38241c7893e002a0dcc4c3240d054e28783a8820b16340a9804d246503860708df9038a386a070c1c3038e3c3a038c0710015033609f80b121a6025a04ac36d020a002a021c4451b6d008e36281cf08da21da007ce351d5e3ad40ac8eb0801702544bb81db141a03840058a0f090e008c4f980431412461c00791c503fa26f2021c1db141a038401189f30086282c1058205134e07bc4de400b812a25dc0ed8a0d01c2010c505860713a20b9c0f089f30372278c0668a09040a082c94a89bd0016269a066c09512ee076c50680e10086282c3039187001e081c06689908373076c50680e10086282c30389d103c227cc15d80951fce) (ReplayFast.packedGroup 6 0x59c02c80950666458c1d585190fae025c1be807d0dc204ec0ad809b013a175c18940fd9e7a0784799407b80ce01ea018c383006103ee037811a8047248c011407980f2008a021c04300450016002802280e701cc01140f98202008a07bc24b004503d6257802281c7442c01140df9832008a068c7d10045033e2178022817b10a401140b7890a008a059c4a5004502be2518022814f11ac011409784620762047c4a1004502262828036810b008c2359029017a402a03ec07d010a37540fa8dda810b081c0fb8fbc80fb3e4c6e181dd1f1501be09f802280db1fc4089405d9d7a3b140f08ecc80b3108c01140558862008a027c5570002153a01cc3750912041201bc229043100d60bc8262803f446c10e85f88003000400f8f6a805700e418e400b80ba2cba000c19d003e13bc27584ed0a8a150c0c08f15015e0164005802b014e015427187310ee241dc01a806d0302150c2a2801f033a13bc78a8059001600ac27680a7015e13ac02a84e30e621dc483b80350e7240c40f28e8b000200da01acdbd1e663de4742804f21d2092407b83e7193608cc2fd864d006900ae02c800b003e067485b802b1b7a3a140888ebc8057016418f800b081e007c2758545096e01b401582fd010900ae00f84ef033a02bc78a84d5030200aa036c059001613bc00f819d1e2a13ac2768dd11ba6367c0e2822b0002057a02cc19d0a8a01f2015c4e30e7240c402c400b89de007c0ce80af1e2a13ac2a2854309aa0604005805509c61ce4818802b086a0f9c02c805509c61cc483b8dbd1ef201b407b402b801613bc00f8f1503020674057854509d6015427187310ee2000c0378d151b7a3ccc7bc86810f6a00ac72c8485073a0f4a037c4ef003e3c540c0819d015e1514275805509c61ce481884d500b3000418e405581123e12015c0d11f0d002e1eb84eb1bce150c2a28041000600ac005404187f643ea015c4ef003e3c54275829f0562012c0e98029838a0042005c4ef003e06740578f1509d615140c08029004e0eac11a837d005642dc0058f8500aa3af2015cf431e8a176c388400ba16e002c7678da10056033a005c31f081e036428e804100160c1c08f404180aa39a47e086810a0e1cfc77a873b1c4605c40208c3c80ab01640e28e411f8d009e1cc83d280030154000827509da13ac0d38027003e150c7e2857113fe04fc03784ed09d6069c4ff84ef22da036451a8983041e043a037c20f00dd01562a2853f000209d400184ed09d6069c013801f09de0dfc7e28d630ae205ac05b87bb094d000601180df0e2a007c2758545096e00040ce805501133e840f28dd080ab1fc493a80151d9e0bf46e840018a86009c000827d003e15142b8808f00aa0ca430a808880ab150c000827d004e0e1c2ba82490a8a067400f84ef03020152047c5750021015678a81710e621dc404780bf00aa07948748daa80ab397c02a8f3c811f36640f28e168113227c4e4406f86fe023c0978cc901650006013801f0a8a150c0dc826f0212050421a800102fa3b2a013c53f004e13b429f80970a86083c07240278282025a00fc4eb09da14fc2a2801f01f22854013838103be3ec40718089012d009e2a2806f004e06740664027803e14fc07c8a1509de13ac0cf80c3004e3e62037c01f0a7e025c276806f0113083c254406f8a8a13ac277801f1b8a01bc0c080891f323c2472e871103c63cea044c5450a7e13ac00f80f9142a37140f78089017e0c52044c5450c2a007c29f80f9142a025c00184eb017e022407a40f989d614fc00f81a5012d038e0fb8de0803f13ac6fd800f0a8a007c00881b5041627d200fc5e7001e03e42a281b509de13ac3dd886f13ea06e405f801f040a41fc071400f8282003a07cc545036a03ec07c8117026903e60a080f881f713ac6fd40f9804613ac0d28545036a13bc27680f90416081400887bb10de011405f907f169503e65d189fe81ef0c9c2868dab03ca3cca059c5d50165037e276820e81bb072400840db81ba036c0fb81f51b6903767ac8db1040e3d9a06dcdaf03ba3d6a06acdb91eba07dc7b540d3836a072c7df40d183ca07dc7d140cf9da207dc76040cd819a077c0f58dc4819b37340fb8f7e814f029c7d28dd303ca3e2205ac0ad02f102ce2ba80d2816312e40b48fd2815f3c5494780391b79029e0538f7d03d63702053c1f7043d02760b984de8133037c00885750311023e15e8010810b3ed47d092891d9d01f603e8f911f6e07dc6ec407d80fa3e340f78dc480fb058c1098dd6805f11a40114027870a3852011c00f01fe045c09882bf004604a46ab802f0ed202c401387ff012e049c53f852f01f5008e007814300460044047800f019a0bcc05982af01fa03dc09c80c5003203e40574023804600be00781428047003c07f80cd03fa029a007c00f0252045c098802f0022089c01180a7019a049403e80b5188a03ec78680ed188a03ec04c87f3012e15cc042409985be3f94095809d2399021616f87a70d8e1b2c068860b08c210dc21c90630e561e7c0d98127078a427c100808501b20f8a03ec023014e01f426c80ce80fb008c05380cd024a026408680fb090201f204cc00f0252085c1128023014e033409282eb022e04c4017822700221ae405a81b1024e0e4c07d8237012e061c3f986e680fb003c09482170046029c066812505be))) (q (q (ReplayFast.packedGroup 6 0x1c0178de70016033c02a80bf011e001c00680bb003a01a400180c30ad20e3402583d310f2054403e801183ea3712006c5570eae032c88085d31bf5002e00380bf011e16a2003c055001e033c03380210186003400381df0016016407d805d003e381414187a5018237a4012803f029e00442ea8e030076060c0f187110129002e067800d0042016407d80c1003e00fc0a7800703be002c71b8ea90a1a060c77a400b80aa003c067806700420034061805900ba007c012803d007e053c00380fb0182004400581df1c9e0a0c3d2803b03aa024a005c0cf03be051c2ea80810016028c73f400b8102016c0ef80c903f2190c3c887170f0602a40508539070a03bc0058f371e7213ac0bc401183be079c0358e111cb6092403f8f34800f0164010801f007e053c0a3803d004a033c033805d0186030407d800d000e03b400881f509d2398470c8ec70706020402980c901560c72008c1471ef63aec72b8e0d00a6032428f80810aa5001e02c8021003e00fc0a78147007a0094067806700ba030c06080fb001a01bc007805500be02440088ebb1cae3834741805301020324003870f01150046067805500ce0084061805900ba007c01f800f00de003407d805f0122053c01480350022057c1128282812306f407084eb012100d602a800f00b201bc00680cf004203ec061806700ba00a4008828300be007c1c0838300760252008c021003e00fc067806700b2017406180fb006a21bc27580e1002100a61408eaf0052381a02fc05500b2033c3d2871505063abc703803500bd007e06780670042016402e80c1001a003c02a801f0f4a0a0c08687150131017e7ab80298706046200fc021019e019c02c805d0186030407d800d00aa007c014805f0133054c2aa407f81020f9202fc05f1f5a077c79a8ebf1c2203a472d405f83ea079c7bf40298b1e223a00fc021019e019c02c805d001a003c02a8091003e00a402f84eb00d70a04086401f897618e400f405f80b20084067805500ce003401491b3029e024427580c3018203ec037800f002207040e180cf00b2017403f8049002601ac2ea8055005e103c3ab814d03a228fc05683e302ba098c06c88bd00be3872014c05d018617e4873814f012600a404ace1303be386a049c1c300210246049867f0121024e2fb818f0be9008600680cf019a033c02a800f00b2023c03380930c2a144c85b87f1018a155493e84eb09de1f3c3dd80b501ce0352006c00f00ce0034067805900aa023c0498021012a185428990b70fe203142aa8013013613ac27782a10bea04040138878812b0034036c0cf0225008602c80cf001201b2006c0cf0186003404e807f007e00840bb809e8043033c04e807f00b2019c02e80c3018203ec010800f00aa02543d2803b1cce3e7c02b80988077015406784eb02f215548fb803b11120a94073409d80ce0154067809d018617e42fa850f0aaa13bc437809f8476004204ec021019e016407d80c10186019c02e8049045e02667668e671c423e0c7cf8f410a1a02040f18033013d025606180c1001e44f4141814f1c1239447ac8f5f09ea3c9a02ec06302150086033800f00aa033c017851d0bf217dc2b4804b012a01741418cff0212008202ec51d00ce17dc2fc85690096033c02c809501f6017404c8055013a01fc0318f8d016307847d4409d844a003c0048025007e042c0a781910e6200843b882810492091c07e409580ce1474007808f00aa016406780938bf215a4025874d0bee00bc04a8093013a0e648b18517018a004c004809b0b1e07b42288fea8133147406780710316147404c80cf039e019c2fc8569009617dc037805500b201744c080ef14410176067802f194a042402e4099819e01c402c80fb0315019e037800f00aa01640678067013202c4069820903962b22069c0cf00aa019c2ab8fbe8163155c0eb8bb9158e01c40e78dcf01f63b3204cc00f01ca155c037800f0132155c069820d133502660e682830f4a0834058406780aa033c02c80670132043c106805900aa003c072410f801e01bc05881b501c902c64588ad91992290a04cc055019e155c007809915922b0c0698ac68133003c02a80cf0aae01bc02c8071013206d41048ba914ee03bc6ee80fb1dad0266067807100aa003c033806f00b2103c5d98a7b03ae2ee408e8133039e1c745dd80991fca46545278b3a80cf01540678557001e1e940338283021d026602a80cf0aae02c403880991b6a043e08680c100c6007204cc00f05061e9425c80990aae3f4a05dc5f90bee15a402580ba821b04340ef81f51ec504367ad81e71ead042e25491630bed0426031883b22c503c62f4921081db03b40f381f51d0503b674681df1d0d03a604080a281cf0a0c2cd82808087456c34f86268047010c011403189d2070c018409f813e039c074823c813f052437786430e861c5c0bf80ed013d028e02b81e307ca028c07887190f0a002a082c0391bf5038e01780e28207143c0274101853e0ac439981d324f9017e0ef81e71d123e5401e91691fbe3cec784805f0a1a060c82d8e5c81ff3b0c0ef8ed281b7076c027407d80d621e40ee8150803b03dc007833322c61fc406f809702b607cc0a2801c80cf00bc071800301ee01f404a808f005e019c1cd811506660f5404b86cc813b0a0c06d407d808a031493e808f00de) (ReplayFast.packedGroup 5 0x304000800d01ee018c071805500ba0072006c0e300aa000407b800d003203040c0819b01860294004804501b500267bf8fa91cc600c470e4003809607540018e6d1e8e3c542be8f8c8007077c0298f088003000400180111bad000e10381dd1f1900060718005002a377400085130a2236b46e6803f07de093c00381810085000600a8c2f1bba038c02a8003009e175400f80251b9a010407b80070fe218540c08013001201246ce8dad00020e646f185071dea30ec61e8d9a8003001c000802f032a008422f402581ee011200fc0151bae03340718055002a37740278c2f0082009200ac01f1f7e038c02a8113002a175428980411ac6000c012807110f202bc03d80271cda0eac7e3837d1e8e141c8fd8ef5037a03cc712401f81c6001400f811300aa144c020801503ee34bc001802500e2044474480af00f6009c1d58e5d1f360df42ea8f3b23f6141c77a81bd01e63852012c513014e37ec1ba85ed00720652010c3c7062d007e0fb8028800b3b4c0028ec28037015c01b4005800a00ac0538025195a058c0fb80211daa368c2898055003e041402740058056029c1bf8025195a32bc01e8da3005a00ec1b08ec9008e3b7428780b71bf60dd400284eb1fba006c09b86011dc23b7c28484e5184a4384111404780a200ac1bf8088807b00ac012836701a1009607a802480773b5407a8162805703d40158da303ee3b0a015c0f500423b0c012803b06ca3a9401580c31be100ae274838301521e4c80a802a807702dc2ea85e70bc23b6c76e80830a1e059c01e803b009d011618f800f0225010e02390e8801f0c7c0428043001e0032021c31f210d006600380e2802b144c027400f808a020c07180cf000e000400c800f00ca16fc0218fea801f038c0038019033a033c089800f003203e413e80e3000e06640ce805f0002033c017804501060e843f880c500ca005493e83c704421eec1f182b304cd006602f80e3019e006402687f1095200541fe404d8032038c0678045010601b40b780588033017c07180d70032038c00380cf00da0e843f8918f074d006628780070002013404780750336030c0608019011a08443428243010e18942b280b880bf011404180e3019e42dc0898e4900b3030c06080a503aa012c02980dd1c49014e06e8e1503be3872025cfc51f62077c7cc4045808a441c0b39017053e03e403c80e2807f3ecc7e481eb1bc900f602a80728077033c05940359f523eb40fa8f7e805337140ee8f94803f018c8b180c101bd0036006801e804b3b4c0fa8ed6804303fc764400d801a077c0fa8fac803f3e340588fbe801b3e34005cf7f03ce3e52003c0070a62)) (q (ReplayFast.packedGroup 3 0xcc1c18081042a006c0a580eb001712c400b40099ce237ac0788e5c800f000c1b183671f523dfc7d680f101863872001c0010032007400181df006a392478980070182060406180088007007400080190016000400c801d0006030402a8f7f1cba015c00f80a90f2241dc006800f07ce100419385091f3900360c2800c803f17542f081031f35000e000801906fe000c7bf401d9f1a000400c8fa903c23efc7248f150186389400a8fa903860f0c7a340038002392400c805501ee030402280c3009e025c001401980c201541ff805d0182007200ac0c11cd9004e07b8c10802303d4000400d9eca077c7ae40018002) (q (ReplayFast.packedGroup 2 0x1bc00880130045000e0028015000e015c0018367000a003c7df4005818600140038003017a0d9c03b806f0182041c00480c700ae05647ca8e2b00660e0c040801b0016052a002c0c1000e001402d800306ce030c0068fbf1cda003e27f800f0f120862007cfbf0e8a30347a3400d80b600240ac8f951c56) (ReplayFast.packedGroup 0 0x7a800301c600140e390b70001001608980038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30628 : (runProg 6 (evenMask 217) (s30628,get4 s30628 0) p30628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h64 h72 h76 h78 h80 h83 h88 h98 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1206 24),(R (R Z5147 u14 14) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2225,Z5966,Z2225,Z2225⟩,⟨(R u113 Z2927 113),(R (R Z6960 u28 28) u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4238,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1464 u76 76),Z5273,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2398 45),Z6146,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3051,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z557,Z4466,Z557,Z557⟩,⟨(R u80 Z1638 80),Z5452,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2579 49),(R Z6512 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,(R Z7524 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z989,(R (R Z5070 u14 14) u78 78),Z989,Z989⟩,⟨Z1936,Z5669,Z1936,Z1936⟩,⟨Z2762,Z6673,Z2762,Z2762⟩,⟨Z3642,(R (R Z7741 u98 98) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4137 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1293 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2262 12),Z6010,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u106 Z2978 106),(R Z7010 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4276,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),Z5311,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2468 80),(R Z6254 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,Z7316,Z3088,Z3088⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1787 u39 39),Z5501,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2645,(R Z6550 u98 98),Z2645,Z2645⟩,⟨Z3434,Z7564,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z5089 u14 14) u78 78),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u103 Z2022 103),Z5708,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2782,(R Z6771 u104 104),Z2782,Z2782⟩,⟨Z3722,(R Z7771 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4167 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,Z5198,Z1356,Z1356⟩,⟨(R u45 Z2312 45),(R Z6058 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3002,Z7088,Z3002,Z3002⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4350,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1505 29),Z5362,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6394,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7358 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4616,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1824,Z5545,Z1824,Z1824⟩,⟨Z2668,Z6586,Z2668,Z2668⟩,⟨Z3501,(R (R Z7606 u83 83) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1106 24),(R (R Z5109 u14 14) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨Z2822,(R Z6845 u98 98),Z2822,Z2822⟩,⟨Z3793,(R Z7808 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4187 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1409,Z5231,Z1409,Z1409⟩,⟨Z2329,Z6090,Z2329,Z2329⟩,⟨Z3031,Z7139,Z3031,Z3031⟩⟩,⟨⟨(R u106 Z505 106),Z4399,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1566 29),Z5388,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R Z6430 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3258 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z920,Z4718,Z920,Z920⟩,⟨Z1852,Z5585,Z1852,Z1852⟩,⟨(R u113 Z2713 113),(R (R (R Z6625 u64 64) u104 104) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3593,(R Z7698 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u24 Z1152 24),(R (R Z5127 u14 14) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5813,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u24 Z2850 24),(R (R Z6877 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1214 24),(R (R Z5153 u14 14) u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2237,(R Z5986 u28 28),Z2237,Z2237⟩,⟨Z2942,(R (R Z6984 u28 28) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z247,Z4243,Z247,Z247⟩,⟨(R u29 Z1471 29),Z5283,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6156,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3060,(R (R (R Z7256 u64 64) u98 98) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R Z561 u76 76),Z4491,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5467,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3353,(R (R (R Z7530 u64 64) u98 98) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5074 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1945,Z5676,Z1945,Z1945⟩,⟨Z2770,Z6682,Z2770,Z2770⟩,⟨Z3651,(R (R Z7745 u98 98) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4143 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1324,(R (R Z5184 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2273,Z6020,Z2273,Z2273⟩,⟨(R u106 Z2984 106),(R (R Z7021 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u72 Z329 72),Z4302,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1492 93),Z5323,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z6278,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3098,(R (R Z7322 u83 83) u98 98),Z3098,Z3098⟩⟩,⟨⟨Z724,Z4570,Z724,Z724⟩,⟨(R u103 Z1796 103),Z5516,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2649,(R Z6558 u98 98),Z2649,Z2649⟩,⟨Z3462,(R (R Z7581 u28 28) u83 83),Z3462,Z3462⟩⟩,⟨⟨Z1042,(R (R Z5093 u14 14) u78 78),Z1042,Z1042⟩,⟨(R (R u103 Z2026 103) u104 104),Z5719,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2786,(R (R Z6807 u28 28) u83 83),Z2786,Z2786⟩,⟨Z3756,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4171 u14 14) u78 78),Z88,Z88⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,(R (R Z7094 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z408 1),Z4362,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1528 93),Z5370,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R (R Z6406 u28 28) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R (R Z7369 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4682,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5555,Z1828,Z1828⟩,⟨Z2672,(R (R Z6600 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3545,(R Z7614 u83 83),Z3545,Z3545⟩⟩,⟨⟨Z1114,(R (R Z5113 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5776,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2829 103),Z6850,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3800,(R (R (R Z7817 u64 64) u104 104) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4198,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6106,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3035,(R Z7147 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z515 12),Z4410,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1580 93),Z5408,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6438 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3263,(R Z7494 u83 83),Z3263,Z3263⟩⟩,⟨⟨Z930,Z4730,Z930,Z930⟩,⟨(R (R Z1865 u98 98) u104 104),Z5595,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2734,Z6638,Z2734,Z2734⟩,⟨Z3614,(R (R Z7707 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z1160,(R (R Z5133 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨(R u24 Z2859 24),(R Z6891 u98 98),(R u24 Z2859 24),(R u24 Z2859 24)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4124 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5159 u14 14) u78 78),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨Z2964,(R Z6995 u98 98),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z277 72),Z4251,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1476 29),Z5300,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6192 u28 28),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7271 u64 64) u104 104) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4502,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5475,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6534 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3373,Z7537,Z3373,Z3373⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5078 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5693,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2774,(R (R Z6700 u64 64) u128 128),Z2774,Z2774⟩,⟨Z3689,(R (R (R Z7753 u64 64) u98 98) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4150 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1335,(R (R Z5188 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u106 Z2280 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2988 106),Z7039,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z334 72),Z4316,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1496 93),Z5330,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),(R Z6350 u83 83),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3102,(R (R Z7345 u28 28) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R Z748 u16 16),Z4580,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1809 103),Z5527,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2654,(R (R (R Z6568 u64 64) u98 98) u128 128),Z2654,Z2654⟩,⟨Z3488,(R (R (R (R Z7587 u28 28) u64 64) u83 83) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨(R Z2810 u39 39),(R (R Z6831 u28 28) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3761,(R (R Z7790 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4176 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1381 u28 28),Z5219,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2320 109),Z6074,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R (R Z7120 u28 28) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1535 93),Z5378,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),(R Z6414 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3207 u128 128),(R Z7373 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,Z5573,Z1832,Z1832⟩,⟨Z2676,(R Z6608 u104 104),Z2676,Z2676⟩,⟨Z3564,(R (R (R Z7629 u64 64) u83 83) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5117 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2165 106),Z5785,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2833 103),(R Z6858 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3818,Z7835,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4210,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1446,Z5255,Z1446,Z1446⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6128 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3043,(R (R Z7162 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z522 12),Z4422,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),Z5416,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6445 u64 64) u83 83) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3320,(R (R (R Z7500 u64 64) u83 83) u128 128),Z3320,Z3320⟩⟩,⟨⟨Z934,(R (R Z5060 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1870 u98 98) u104 104),Z5613,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2748,Z6654,Z2748,Z2748⟩,⟨Z3619,(R Z7725 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R (R Z5137 u14 14) u78 78),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2210,Z5868,Z2210,Z2210⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4132 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,(R (R Z5163 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u12 Z2252 12),Z6002,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2972 u42 42),Z7003,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z292,Z4260,Z292,Z292⟩,⟨(R u93 Z1484 93),Z5307,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6214,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3080,(R Z7309 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4538,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R Z6542 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3385,Z7553,Z3385,Z3385⟩⟩,⟨⟨Z1030,(R (R Z5084 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u103 Z2015 103),Z5701,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2778,(R Z6723 u104 104),Z2778,Z2778⟩,⟨Z3706,(R (R (R Z7762 u64 64) u98 98) u128 128),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4155 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,(R (R Z5192 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z6038,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2992 106),(R Z7082 u83 83),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u103 Z345 103),Z4330,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z6374,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z758 80),Z4606,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1820,Z5536,Z1820,Z1820⟩,⟨Z2662,Z6578,Z2662,Z2662⟩,⟨Z3495,(R (R Z7595 u83 83) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5747,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2818,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2818,Z2818⟩,⟨Z3765,(R Z7803 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4182 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1392,Z5224,Z1392,Z1392⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3026,(R (R Z7129 u98 98) u104 104),Z3026,Z3026⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨(R u29 Z1556 29),Z5384,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),(R Z6422 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3233 u64 64),Z7390,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z897,Z4702,Z897,Z897⟩,⟨Z1836,Z5581,Z1836,Z1836⟩,⟨Z2680,(R Z6616 u104 104),Z2680,Z2680⟩,⟨Z3575,(R (R (R Z7689 u28 28) u98 98) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2178 106),Z5804,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2843,(R (R Z6868 u64 64) u128 128),Z2843,Z2843⟩,⟨Z3823,Z7849,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4220,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1454,Z5262,Z1454,Z1454⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,(R Z7202 u83 83),Z3047,Z3047⟩⟩,⟨⟨Z551,Z4450,Z551,Z551⟩,⟨(R u93 Z1594 93),Z5430,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R (R Z6496 u28 28) u98 98),Z2575,Z2575⟩,⟨Z3328,(R Z7517 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z958,(R (R Z5064 u14 14) u78 78),Z958,Z958⟩,⟨(R u109 Z1906 109),Z5659,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,Z6662,Z2752,Z2752⟩,⟨Z3635,(R (R Z7733 u98 98) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z1200 u83 83),(R (R Z5143 u14 14) u78 78),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2217,(R (R Z5950 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6950,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1208 24),(R (R Z5148 u14 14) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2231,Z5974,Z2231,Z2231⟩,⟨(R u113 Z2933 113),(R (R Z6961 u83 83) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4239,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1465 u76 76),Z5274,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2409 109),Z6148,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3052,(R Z7248 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z558,Z4470,Z558,Z558⟩,⟨(R u80 Z1644 80),Z5453,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2586 49),(R Z6514 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3341,(R Z7525 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5071 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2763,Z6674,Z2763,Z2763⟩,⟨Z3644,(R (R Z7742 u98 98) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4138 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,(R (R Z5181 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u106 Z2269 106),Z6012,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2979,(R Z7011 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4277,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),Z5312,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2474 80),(R Z6262 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3092,Z7318,Z3092,Z3092⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4565,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1788 u39 39),Z5505,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,(R Z6552 u98 98),Z2646,Z2646⟩,⟨Z3437,(R (R Z7565 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R Z5090 u14 14) u78 78),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u103 Z2023 103),Z5711,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2783,(R (R Z6778 u64 64) u128 128),Z2783,Z2783⟩,⟨Z3724,(R Z7772 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4168 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,Z5199,Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z6060 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,Z7089,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4354,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1507 29),Z5364,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R (R Z6397 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7361 u64 64) u98 98) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4620,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1825,Z5547,Z1825,Z1825⟩,⟨Z2669,Z6594,Z2669,Z2669⟩,⟨Z3505,(R (R Z7607 u83 83) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z5110 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2107 u42 42),Z5759,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2823 103),(R Z6846 u98 98),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3794,(R Z7810 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4188 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1410 u83 83),Z5234,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2331 45),Z6092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R (R Z7144 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4402,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1567 29),Z5389,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z6432 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3259 u128 128),(R (R Z7490 u28 28) u83 83),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z921,Z4720,Z921,Z921⟩,⟨Z1853,Z5586,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3595,(R Z7699 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u24 Z1154 24),(R (R Z5128 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5814,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2852,(R (R Z6880 u64 64) u128 128),Z2852,Z2852⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3927,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1216 24),(R (R Z5154 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2238,(R Z5988 u28 28),Z2238,Z2238⟩,⟨Z2946,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4244,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1472 29),Z5284,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3066,(R Z7257 u104 104),Z3066,Z3066⟩⟩,⟨⟨(R Z562 u76 76),Z4492,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5468,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R (R Z6530 u28 28) u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5075 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1948,Z5677,Z1948,Z1948⟩,⟨Z2771,(R (R Z6688 u64 64) u128 128),Z2771,Z2771⟩,⟨Z3652,(R (R Z7746 u98 98) u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4146 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1327,(R (R Z5185 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2274,Z6022,Z2274,Z2274⟩,⟨Z2985,(R (R Z7026 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4306,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1493 93),Z5325,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z6288,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3099 u128 128),(R Z7330 u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4574,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z1797 103),Z5518,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2651,(R Z6560 u98 98),Z2651,Z2651⟩,⟨Z3463,(R (R Z7582 u28 28) u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5721,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2787,(R (R Z6810 u83 83) u104 104),Z2787,Z2787⟩,⟨Z3758,(R (R Z7781 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4172 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3007,(R (R Z7099 u83 83) u104 104),Z3007,Z3007⟩⟩,⟨⟨(R u1 Z420 1),Z4364,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1530 93),Z5373,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R (R Z6408 u28 28) u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R Z7370 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4683,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,Z5557,Z1829,Z1829⟩,⟨Z2673,(R Z6602 u104 104),Z2673,Z2673⟩,⟨Z3547,(R (R (R Z7617 u64 64) u83 83) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z1128,(R (R Z5114 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z5780,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6853,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3811,(R (R Z7822 u64 64) u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,Z4200,Z141,Z141⟩,⟨Z1441,Z5249,Z1441,Z1441⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3037,(R Z7148 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z516 12),Z4414,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1581 93),Z5410,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z6440 u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R Z7495 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z931,(R (R Z5057 u14 14) u78 78),Z931,Z931⟩,⟨(R (R Z1866 u98 98) u104 104),Z5598,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2736,Z6644,Z2736,Z2736⟩,⟨Z3615,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1161,(R (R Z5134 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2198,Z5857,Z2198,Z2198⟩,⟨(R Z2861 u64 64),(R (R Z6900 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4126 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z5160 u14 14) u78 78),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u12 Z2249 12),Z5996,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2967 u42 42),(R Z6996 u98 98),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u72 Z285 72),Z4252,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1477 29),Z5302,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),(R Z6194 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3076 u28 28),(R (R Z7282 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u12 Z574 12),Z4506,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6536 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,(R (R Z7538 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z5079 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1974 u104 104),Z5694,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,(R (R Z6706 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3690,(R Z7757 u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4151 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1344,(R (R Z5189 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u106 Z2282 106),Z6030,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2989 106),Z7054,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4318,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1497 93),Z5331,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2499 49),(R Z6362 u98 98),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3103 u128 128),(R Z7346 u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z750,Z4586,Z750,Z750⟩,⟨Z1815,Z5528,Z1815,Z1815⟩,⟨Z2659,(R Z6570 u104 104),Z2659,Z2659⟩,⟨Z3489,(R (R (R Z7589 u83 83) u98 98) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2815,(R Z6832 u28 28),Z2815,Z2815⟩,⟨Z3762,(R (R Z7796 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4178 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1382 u28 28),Z5220,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2321 109),Z6076,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3016,(R Z7126 u28 28),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z446 65),Z4376,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z6416 u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7376 u64 64) u104 104) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4694,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z5575,Z1833,Z1833⟩,⟨Z2677,(R Z6610 u104 104),Z2677,Z2677⟩,⟨Z3566,(R Z7630 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2166 106),Z5786,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2835,(R Z6860 u104 104),Z2835,Z2835⟩,⟨Z3820,(R (R Z7836 u64 64) u128 128),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4212,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1448,Z5256,Z1448,Z1448⟩,⟨(R u109 Z2363 109),(R Z6130 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,Z7165,Z3044,Z3044⟩⟩,⟨⟨Z524,Z4430,Z524,Z524⟩,⟨(R u93 Z1591 93),Z5422,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z6446 u64 64) u83 83) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R (R Z7512 u28 28) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z941,(R (R Z5061 u14 14) u78 78),Z941,Z941⟩,⟨Z1871,Z5622,Z1871,Z1871⟩,⟨Z2749,Z6656,Z2749,Z2749⟩,⟨Z3620,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R (R Z5138 u14 14) u78 78),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2211,Z5869,Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6946 u83 83),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4134 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2259,Z6004,Z2259,Z2259⟩,⟨Z2973,Z7004,Z2973,Z2973⟩⟩,⟨⟨(R Z298 u78 78),Z4262,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1485 93),Z5308,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6218,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3081,(R Z7310 u98 98),Z3081,Z3081⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4542,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R Z1736 u42 42),Z5495,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2626 u83 83),(R Z6544 u98 98),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3390,Z7555,Z3390,Z3390⟩⟩,⟨⟨Z1031,(R (R Z5085 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u103 Z2016 103),Z5702,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,(R (R Z6730 u64 64) u128 128),Z2779,Z2779⟩,⟨Z3716,(R (R (R Z7765 u64 64) u98 98) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4156 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1353,Z5193,Z1353,Z1353⟩,⟨(R u45 Z2300 45),Z6046,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,(R Z7084 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R u103 Z346 103),Z4334,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1501 29),Z5353,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7353 u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4608,Z776,Z776⟩,⟨Z1821,Z5538,Z1821,Z1821⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,⟨Z3496,(R (R (R (R Z7596 u64 64) u83 83) u98 98) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z1091,(R (R Z5104 u14 14) u78 78),Z1091,Z1091⟩,⟨(R (R Z2053 u8 8) u39 39),Z5749,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6839 u98 98),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3767,(R Z7804 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4183 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1396,Z5225,Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3028,(R Z7131 u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z462 12),Z4384,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1557 29),Z5385,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),(R Z6424 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z906,Z4706,Z906,Z906⟩,⟨Z1837,Z5582,Z1837,Z1837⟩,⟨Z2681,(R Z6618 u104 104),Z2681,Z2681⟩,⟨Z3578,(R (R Z7691 u28 28) u98 98),Z3578,Z3578⟩⟩,⟨⟨Z1148,(R (R Z5124 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5807,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u24 Z2844 24),Z6872,(R u24 Z2844 24),(R u24 Z2844 24)⟩,⟨Z3825,(R (R Z7852 u64 64) u128 128),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4229,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1457,Z5264,Z1457,Z1457⟩,⟨(R u45 Z2386 45),(R Z6138 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3048,(R Z7204 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z554,Z4454,Z554,Z554⟩,⟨(R u93 Z1595 93),Z5440,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),(R Z6500 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3331,(R Z7520 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z959,(R (R Z5067 u14 14) u78 78),Z959,Z959⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5663,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6664,Z2754,Z2754⟩,⟨Z3637,(R Z7735 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u24 Z1202 24),(R (R Z5144 u14 14) u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R u49 Z2895 49),Z6952,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1210 24),(R (R Z5151 u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2235,(R Z5978 u83 83),Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R (R Z6982 u28 28) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1468 29),Z5276,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6150,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3054,(R (R Z7249 u98 98) u104 104),Z3054,Z3054⟩⟩,⟨⟨(R Z559 u76 76),Z4474,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5454,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2587 49),(R Z6516 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3351,(R Z7527 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z992,(R (R Z5072 u14 14) u78 78),Z992,Z992⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨Z2764,Z6678,Z2764,Z2764⟩,⟨Z3645,(R (R Z7743 u98 98) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4139 u14 14) u78 78),Z35,Z35⟩,⟨Z1307,(R (R Z5182 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u106 Z2270 106),Z6014,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2982 106),(R (R (R Z7015 u64 64) u104 104) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4280,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1490 93),Z5313,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6264 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3093,(R (R Z7319 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4567,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨Z2647,(R Z6554 u98 98),Z2647,Z2647⟩,⟨Z3439,(R (R (R Z7578 u28 28) u83 83) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R Z5091 u14 14) u78 78),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5713,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2784,(R Z6795 u28 28),Z2784,Z2784⟩,⟨Z3733,(R Z7773 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4169 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z5206,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6062 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3004,Z7091,Z3004,Z3004⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4356,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),Z5367,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,(R Z7362 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4678,Z830,Z830⟩,⟨Z1826,Z5548,Z1826,Z1826⟩,⟨Z2670,(R (R Z6598 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3506,(R (R Z7608 u83 83) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u24 Z1108 24),(R (R Z5111 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5774,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2827 103),(R (R (R Z6847 u64 64) u98 98) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3795,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4190,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1411 u83 83),Z5236,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2332 45),Z6096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z7145 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨(R u29 Z1568 29),Z5405,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R Z6434 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3260 u128 128),(R (R Z7491 u83 83) u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z926,Z4722,Z926,Z926⟩,⟨Z1854,Z5587,Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3596,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u24 Z1155 24),(R (R Z5129 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5815,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u24 Z2853 24),(R (R Z6883 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4122 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1219 24),(R (R Z5155 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2241,(R Z5990 u98 98),Z2241,Z2241⟩,⟨Z2953,(R Z6992 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R Z270 u8 8),Z4246,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z6178,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4494,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5471,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨Z999,(R (R Z5076 u14 14) u78 78),Z999,Z999⟩,⟨Z1960,Z5678,Z1960,Z1960⟩,⟨Z2772,Z6694,Z2772,Z2772⟩,⟨Z3660,(R (R (R (R Z7747 u64 64) u98 98) u104 104) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4147 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1328 u28 28),(R (R Z5186 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2276,Z6024,Z2276,Z2276⟩,⟨(R u106 Z2986 106),Z7029,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u72 Z332 72),Z4310,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1494 93),Z5328,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),(R (R Z6290 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3100 u128 128),(R (R (R Z7331 u64 64) u83 83) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1798 103),Z5521,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2652,(R Z6564 u98 98),Z2652,Z2652⟩,⟨Z3465,(R (R Z7585 u28 28) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5722,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2796,(R (R (R Z6817 u64 64) u83 83) u128 128),Z2796,Z2796⟩,⟨Z3759,(R (R Z7786 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4174 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R Z6070 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,(R (R (R Z7106 u64 64) u83 83) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z421 1),Z4366,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R (R Z6410 u83 83) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3205 u128 128),(R Z7371 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4684,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,Z5558,Z1830,Z1830⟩,⟨Z2674,(R Z6604 u104 104),Z2674,Z2674⟩,⟨Z3559,(R (R (R Z7622 u64 64) u83 83) u128 128),Z3559,Z3559⟩⟩,⟨⟨Z1139,(R (R Z5115 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 Z2122 109),Z5783,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,(R (R Z6855 u64 64) u128 128),Z2831,Z2831⟩,⟨Z3813,Z7825,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4202,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1443,Z5253,Z1443,Z1443⟩,⟨(R u109 Z2358 109),(R Z6118 u83 83),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z518 12),Z4416,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1582 93),Z5412,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R Z6442 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,(R Z7497 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z932,(R (R Z5058 u14 14) u78 78),Z932,Z932⟩,⟨(R (R Z1867 u98 98) u104 104),Z5604,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2742,(R (R Z6651 u64 64) u128 128),Z2742,Z2742⟩,⟨Z3616,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨Z1167,(R (R Z5135 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2199,Z5859,Z2199,Z2199⟩,⟨Z2867,Z6918,Z2867,Z2867⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R Z5161 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2250,(R Z5998 u104 104),Z2250,Z2250⟩,⟨(R Z2969 u42 42),(R (R (R Z7000 u64 64) u98 98) u128 128),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u72 Z286 72),Z4254,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1478 29),Z5303,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2435,(R Z6202 u104 104),Z2435,Z2435⟩,⟨(R (R Z3077 u28 28) u64 64),Z7285,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4510,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1733 u42 42),Z5477,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2612 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3382,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z5082 u14 14) u78 78),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1975 u98 98),Z5696,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2776,(R (R Z6708 u64 64) u128 128),Z2776,Z2776⟩,⟨Z3691,(R (R (R Z7758 u64 64) u98 98) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4152 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1347,(R (R Z5190 u14 14) u78 78),Z1347,Z1347⟩,⟨(R Z2293 u76 76),Z6034,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2990,(R Z7057 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4322,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1498 93),Z5335,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3104 u128 128),(R Z7347 u28 28),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4588,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1818,Z5529,Z1818,Z1818⟩,⟨Z2660,(R Z6572 u104 104),Z2660,Z2660⟩,⟨Z3491,(R (R Z7591 u83 83) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨(R u103 Z2816 103),(R Z6833 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3763,(R Z7798 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4179 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1383 u28 28),Z5221,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),Z5380,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R (R Z6418 u83 83) u104 104),Z2522,Z2522⟩,⟨Z3209,(R (R Z7382 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨Z2678,(R Z6612 u104 104),Z2678,Z2678⟩,⟨Z3572,(R (R (R Z7631 u64 64) u83 83) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2174 106),Z5787,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2840,(R Z6861 u104 104),Z2840,Z2840⟩,⟨Z3821,Z7844,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4214,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1450,Z5257,Z1450,Z1450⟩,⟨Z2382,(R Z6132 u98 98),Z2382,Z2382⟩,⟨Z3045,(R (R Z7169 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z531,Z4434,Z531,Z531⟩,⟨(R u93 Z1592 93),Z5426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z6448 u64 64) u83 83) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,(R Z7513 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z944,(R (R Z5062 u14 14) u78 78),Z944,Z944⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5645,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z6658,Z2750,Z2750⟩,⟨Z3632,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z5139 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2212,Z5870,Z2212,Z2212⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6948 u28 28),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4135 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2260 12),Z6006,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2975 106),(R (R Z7008 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨(R u93 Z1486 93),Z5309,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6242 u83 83),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3086,Z7311,Z3086,Z3086⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4550,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1737 u42 42),Z5497,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2628,(R Z6546 u98 98),Z2628,Z2628⟩,⟨Z3432,(R (R Z7556 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1035,(R (R Z5087 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u103 Z2019 103),Z5703,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2780,(R (R Z6747 u64 64) u128 128),Z2780,Z2780⟩,⟨Z3718,(R (R (R Z7768 u64 64) u98 98) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4165 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1354,Z5194,Z1354,Z1354⟩,⟨(R u45 Z2305 45),(R Z6050 u83 83),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2999,(R Z7085 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z380 72),Z4336,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1502 29),Z5357,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6382,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7354 u98 98) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4610,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨Z2666,Z6582,Z2666,Z2666⟩,⟨Z3498,(R (R Z7597 u83 83) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z1095,(R (R Z5105 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R Z2054 u8 8) u39 39),Z5750,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2820,(R (R Z6840 u98 98) u104 104),Z2820,Z2820⟩,⟨Z3771,(R Z7806 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4184 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1407 u83 83),Z5226,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3029,(R (R (R Z7136 u64 64) u98 98) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z473 12),Z4388,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1564 29),Z5386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z6426 u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z907,Z4710,Z907,Z907⟩,⟨Z1839,Z5583,Z1839,Z1839⟩,⟨(R u49 Z2682 49),(R Z6620 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,(R (R (R (R Z7696 u28 28) u64 64) u98 98) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u24 Z1149 24),(R (R Z5125 u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5809,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2846,(R (R Z6873 u64 64) u128 128),Z2846,Z2846⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4231,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1462 u76 76),Z5268,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2394 45),(R Z6140 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,Z7206,Z3049,Z3049⟩⟩,⟨⟨Z555,Z4458,Z555,Z555⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R u49 Z2577 49),(R (R Z6502 u28 28) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3333,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z960,(R (R Z5068 u14 14) u78 78),Z960,Z960⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5666,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,Z6668,Z2757,Z2757⟩,⟨Z3639,(R Z7738 u98 98),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z1203 24),(R (R Z5145 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2223,Z5956,Z2223,Z2223⟩,⟨(R u49 Z2907 49),Z6953,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1212 24),(R (R Z5152 u14 14) u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2236,(R Z5980 u83 83),Z2236,Z2236⟩,⟨(R u113 Z2939 113),(R Z6983 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨(R u29 Z1469 29),Z5279,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z6154,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3055,(R Z7251 u98 98),Z3055,Z3055⟩⟩,⟨⟨(R Z560 u76 76),Z4476,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6518 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3352,(R Z7529 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z993,(R (R Z5073 u14 14) u78 78),Z993,Z993⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨Z2769,Z6680,Z2769,Z2769⟩,⟨Z3649,(R (R Z7744 u98 98) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4142 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1317,(R (R Z5183 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u106 Z2271 106),Z6016,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2983,Z7017,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z328 72),Z4294,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1491 93),Z5318,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6274,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3094,(R (R Z7321 u28 28) u83 83),Z3094,Z3094⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1791 u39 39),Z5510,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2648,(R Z6556 u98 98),Z2648,Z2648⟩,⟨Z3460,(R (R (R Z7580 u28 28) u83 83) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5092 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5714,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2785,(R (R Z6805 u64 64) u128 128),Z2785,Z2785⟩,⟨Z3735,(R Z7774 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4170 u14 14) u78 78),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R Z6064 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,Z7093,Z3005,Z3005⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨(R u93 Z1527 93),Z5369,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),Z7364,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z5549,Z1827,Z1827⟩,⟨Z2671,(R (R Z6599 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3514,(R (R (R (R Z7611 u64 64) u83 83) u104 104) u128 128),Z3514,Z3514⟩⟩,⟨⟨(R u24 Z1111 24),(R (R Z5112 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5775,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2828,(R Z6848 u104 104),Z2828,Z2828⟩,⟨Z3799,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1412 u83 83),Z5246,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2337 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,(R Z7146 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z513 12),Z4408,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1569 29),Z5407,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R Z6436 u83 83),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3261 u128 128),(R Z7492 u83 83),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z927,Z4726,Z927,Z927⟩,⟨Z1864,Z5594,Z1864,Z1864⟩,⟨Z2731,Z6634,Z2731,Z2731⟩,⟨Z3613,(R (R Z7706 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z1158 24),(R (R Z5132 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R u24 Z2856 24),Z6887,(R u24 Z2856 24),(R u24 Z2856 24)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4123 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1223 24),(R (R Z5156 u14 14) u78 78),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2242,(R Z5992 u98 98),Z2242,Z2242⟩,⟨Z2959,(R Z6994 u98 98),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z276 72),Z4250,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1475 29),Z5299,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6182 u83 83),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7267 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z564,Z4498,Z564,Z564⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3372,Z7534,Z3372,Z3372⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5077 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5679,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2773,Z6696,Z2773,Z2773⟩,⟨Z3672,(R Z7749 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4148 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1329 u28 28),(R (R Z5187 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2279 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2987,(R (R Z7030 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4314,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1495 93),Z5329,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3101 u128 128),(R Z7344 u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4578,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1808 103),Z5523,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2653,(R (R (R Z6566 u64 64) u98 98) u128 128),Z2653,Z2653⟩,⟨Z3467,(R (R Z7586 u28 28) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5098 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2029 103),Z5723,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,(R (R Z6829 u28 28) u98 98),Z2802,Z2802⟩,⟨Z3760,Z7789,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4175 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R Z6072 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R (R Z7118 u28 28) u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),Z5377,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R (R Z6412 u83 83) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),(R Z7372 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4691,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,Z5572,Z1831,Z1831⟩,⟨Z2675,(R Z6606 u104 104),Z2675,Z2675⟩,⟨Z3563,(R Z7625 u83 83),Z3563,Z3563⟩⟩,⟨⟨Z1140,(R (R Z5116 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z2128 109),Z5784,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),(R Z6857 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3816,Z7833,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4206,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1444,Z5254,Z1444,Z1444⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6120 u83 83),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3042,(R (R Z7157 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z519 12),Z4418,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1583 93),Z5413,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),(R Z6444 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3319,(R Z7499 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z933,(R (R Z5059 u14 14) u78 78),Z933,Z933⟩,⟨(R Z1869 u104 104),Z5605,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2743,(R (R Z6652 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3618,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R (R Z5136 u14 14) u78 78),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2209,Z5864,Z2209,Z2209⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6921 u28 28),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4131 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),(R (R Z5162 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2251 12),(R Z6000 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2970 u42 42),(R Z7001 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z289 72),Z4258,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1483 29),Z5305,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2456 u64 64),Z6212,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7307 u83 83),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4514,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1734 u42 42),Z5478,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2613 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩,⟨⟨Z1029,(R (R Z5083 u14 14) u78 78),Z1029,Z1029⟩,⟨(R (R Z1976 u98 98) u104 104),Z5700,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2777,(R (R Z6712 u64 64) u128 128),Z2777,Z2777⟩,⟨Z3696,(R Z7761 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4154 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1348,(R (R Z5191 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z6036,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2991 106),(R Z7058 u98 98),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u103 Z344 103),Z4326,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1499 93),Z5341,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,(R Z7351 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z757 80),Z4600,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨Z2661,Z6574,Z2661,Z2661⟩,⟨Z3493,(R (R Z7592 u83 83) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,Z5745,Z2047,Z2047⟩,⟨Z2817,(R Z6834 u28 28),Z2817,Z2817⟩,⟨Z3764,(R (R (R Z7802 u64 64) u104 104) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4180 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1389,Z5223,Z1389,Z1389⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3023,(R Z7128 u98 98),Z3023,Z3023⟩⟩,⟨⟨Z455,Z4380,Z455,Z455⟩,⟨(R u29 Z1555 29),Z5381,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R (R Z6420 u83 83) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z894,Z4698,Z894,Z894⟩,⟨Z1835,Z5580,Z1835,Z1835⟩,⟨Z2679,(R Z6614 u104 104),Z2679,Z2679⟩,⟨Z3574,(R (R Z7688 u28 28) u98 98),Z3574,Z3574⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2175 106),Z5788,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2841,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2841,Z2841⟩,⟨Z3822,Z7846,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4216,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1452,Z5259,Z1452,Z1452⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3046,(R Z7177 u28 28),Z3046,Z3046⟩⟩,⟨⟨Z550,Z4448,Z550,Z550⟩,⟨(R u93 Z1593 93),Z5428,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2574 u98 98),(R (R Z6494 u28 28) u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3327,(R Z7516 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z957,(R (R Z5063 u14 14) u78 78),Z957,Z957⟩,⟨(R u109 Z1905 109),Z5647,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6660,Z2751,Z2751⟩,⟨Z3633,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1199 u83 83) u88 88),(R (R Z5142 u14 14) u78 78),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2214,Z5871,Z2214,Z2214⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6949 u98 98),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2261 12),Z6008,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2976,(R Z7009 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z321 u8 8),Z4274,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),Z5310,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6251 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3087,Z7314,Z3087,Z3087⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4552,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨Z2633,(R Z6548 u98 98),Z2633,Z2633⟩,⟨Z3433,Z7559,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R Z5088 u14 14) u78 78),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u103 Z2021 103),Z5704,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2781,(R Z6756 u104 104),Z2781,Z2781⟩,⟨Z3719,(R Z7770 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4166 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1355,Z5197,Z1355,Z1355⟩,⟨(R u45 Z2306 45),(R Z6052 u83 83),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3000,Z7086,Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4346,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1504 29),Z5360,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7356 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4612,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1823,Z5542,Z1823,Z1823⟩,⟨Z2667,Z6584,Z2667,Z2667⟩,⟨Z3500,(R (R Z7605 u83 83) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1096 24),(R (R Z5106 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5757,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),(R Z6842 u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3774,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4186 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1408 u83 83),Z5230,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2328 109),Z6088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3030,(R Z7137 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u106 Z495 106),Z4398,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1565 29),Z5387,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),(R Z6428 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R (R Z7396 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z908,Z4716,Z908,Z908⟩,⟨Z1843,Z5584,Z1843,Z1843⟩,⟨(R u113 Z2708 113),(R Z6622 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3591,(R (R Z7697 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u24 Z1151 24),(R (R Z5126 u14 14) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u106 Z2185 106),Z5811,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u24 Z2847 24),Z6876,(R u24 Z2847 24),(R u24 Z2847 24)⟩,Z3847⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4234,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1463 u76 76),Z5271,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2395 45),Z6142,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3050,(R (R Z7217 u83 83) u98 98),Z3050,Z3050⟩⟩,⟨⟨Z556,Z4462,Z556,Z556⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5451,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,(R Z7522 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z962,(R (R Z5069 u14 14) u78 78),Z962,Z962⟩,⟨Z1924,Z5668,Z1924,Z1924⟩,⟨Z2759,(R (R Z6672 u64 64) u128 128),Z2759,Z2759⟩,⟨Z3641,(R (R (R Z7740 u64 64) u98 98) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1205 24),(R (R Z5146 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2224,Z5958,Z2224,Z2224⟩,⟨(R u113 Z2921 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30628 ok30628)
