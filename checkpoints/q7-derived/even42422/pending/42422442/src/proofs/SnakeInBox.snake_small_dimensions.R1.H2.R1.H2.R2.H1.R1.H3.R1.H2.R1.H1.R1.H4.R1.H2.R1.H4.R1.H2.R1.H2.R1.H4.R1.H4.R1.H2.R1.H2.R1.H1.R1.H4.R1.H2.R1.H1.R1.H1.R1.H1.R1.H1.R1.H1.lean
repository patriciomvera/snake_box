import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18456 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 135249460641806) (lf 1106053) (lf 1106053)) (lf 16308953267) (lf 999917328870719638) (lf 1179664)) (node (node (lf 918820095555379338) (lf 792724804888477732) (lf 918820095555379338) (lf 918820095555379338)) (lf 516157) (lf 1925351) (lf 139652339056726)) (node (node (lf 7822122132367603810436) (lf 1062977067220303976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 112713432342661) (lf 16443662547) (lf 936839992360697894)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 3375389) (lf 747672307484590088))) (node (node (node (lf 13221666949) (lf 108861583835156) (lf 13221666949) (lf 13221666949)) (lf 103915996881045) (lf 2056415) (lf 105563317338136)) (node (node (lf 18143082831881) (lf 8707691955289546227748) (lf 18143082831881) (lf 18143082831881)) (lf 1466523) (lf 16577798375) (lf 16845438984)) (node (node (lf 963870386017198226) (lf 1153051259327840312) (lf 963870386017198226) (lf 963870386017198226)) (lf 126458200121478) (lf 17114783927) (lf 1130533261190987832)) (node (lf 126456052433063) (lf 53331750395977) (lf 3506497) (lf 91268592222216))) (node (node (node (lf 84122371432583) (lf 127553416003606) (lf 84122371432583) (lf 84122371432583)) (lf 135802102669463) (lf 15101304989) (lf 123155772080156)) (node (node (lf 792713258540826760) (lf 936845490657034278) (lf 792713258540826760) (lf 792713258540826760)) (lf 105565801316508) (lf 15906726091) (lf 1044920335231418382)) (node (node (lf 10330428900450345582600) (lf 130855843250256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 128107132035271) (lf 140753999134904) (lf 1130534361642156102)) (node (lf 15772016811) (lf 5839167571) (lf 3490145) (lf 114358336749576))) (node (node (node (lf 7453250302387237781643) (lf 936849882931986464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825655833) (lf 12986944728738600452128) (lf 112162400469046)) (node (node (lf 86321931657363) (lf 936849889374634040) (lf 86321931657363) (lf 86321931657363)) (lf 11806208975238779568160) (lf 8523735087) (lf 140747891458070)) (node (node (lf 85835946946058649289785356) (lf 1153052362329145452) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 128656552321162) (lf 9445881521099733975230) (lf 1130533264412213352)) (node (lf 8781505959783715651750) (lf 1098995421161226388) (lf 5756068777307456864272) (lf 129751768203276)))) (node (node (node (node (lf 1204359) (lf 8707538824106122330132) (lf 1204359) (lf 1204359)) (lf 31339638464533) (lf 9076798001593970114710) (lf 7084360451406527102992)) (node (node (lf 3154255887) (lf 8560036937906308562980) (lf 3154255887) (lf 3154255887)) (lf 417835) (lf 7852564549) (lf 100067235512366)) (node (node (lf 7822230220957885309060) (lf 108863999754296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 125908377182341) (lf 16443662549) (lf 1071947981182058534)) (node (lf 434213) (lf 7449698375) (lf 3391789) (lf 1044909887320227848))) (node (node (node (lf 11208302727) (lf 1153051256911921172) (lf 11208302727) (lf 11208302727)) (lf 6936804533563976614036) (lf 1728667) (lf 1245208)) (node (node (lf 44532435656717) (lf 8560181053094384680996) (lf 44532435656717) (lf 44532435656717)) (lf 2056347) (lf 16040911047) (lf 1130533258238197772)) (node (node (lf 1253401) (lf 129755526299716) (lf 1253401) (lf 1253401)) (lf 40136939708425) (lf 140204310323415) (lf 13154607172)) (node (lf 3825524773) (lf 5436448785) (lf 3424585) (lf 828759097586679816))) (node (node (node (lf 110510650499205) (lf 1153051257046138902) (lf 110510650499205) (lf 110510650499205)) (lf 135801968320663) (lf 1826911) (lf 116558702215196)) (node (node (lf 936845489248239752) (lf 140749300875302) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228309039) (lf 1941613) (lf 1130493676355878932)) (node (node (lf 101715094446217) (lf 1153051260938453072) (lf 101715094446217) (lf 101715094446217)) (lf 114912455598217) (lf 1040507) (lf 1044949473161969744)) (node (lf 61026049777679) (lf 16309215443) (lf 3457393) (lf 17180983304))) (node (node (node (lf 5167521805) (lf 13153894432) (lf 5167521805) (lf 5167521805)) (lf 4362543129) (lf 1585320401323032608) (lf 112163071557696)) (node (node (lf 117108525670547) (lf 13154779204) (lf 117108525670547) (lf 117108525670547)) (lf 141300197695665) (lf 131407344877742) (lf 138000521789476)) (node (lf 103914386137229) (lf 114912724082829) (lf 17249067201) (lf 792710509358055432)) (node (lf 8781505959233624260750) (lf 65426781003847) (lf 85771570872336) (lf 1062927584633028622)))) (node (node (node (node (lf 9463472261) (lf 1062930883167911956) (lf 9463472261) (lf 9463472261)) (lf 93089501971846011145191444) (lf 104576584825608356753915930) (lf 105562780467216)) (node (node (lf 79174434898054) (lf 11812503588) (lf 79174434898054) (lf 79174434898054)) (lf 1548459) (lf 15638241445) (lf 112162266251316)) (node (node (lf 118207768879251) (lf 127555697705016) (lf 118207768879251) (lf 118207768879251)) (lf 1026937276696404100) (lf 16443416757) (lf 138001998282822)) (node (lf 15302172804) (lf 1712209) (lf 3506479) (lf 6789140484234552836104))) (node (node (node (lf 13355835527) (lf 1062931982679539734) (lf 13355835527) (lf 13355835527)) (lf 9002857884217955877012) (lf 6510321749) (lf 95667980976156)) (node (node (lf 97316511015053) (lf 129753378816036) (lf 97316511015053) (lf 97316511015053)) (lf 532541) (lf 15503777959) (lf 1130494775464869902)) (node (node (lf 18143619768329) (lf 8560226107782356140102) (lf 18143619768329) (lf 18143619768329)) (lf 57729796874309) (lf 17249001705) (lf 1130534361507938372)) (node (lf 7046897703) (lf 123709085556937) (lf 3359063) (lf 140749300629512))) (node (node (node (lf 7379382255801213173892) (lf 1062939679260966944) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 9076626847213796245654) (lf 778327) (lf 112161863598126)) (node (node (lf 12013723795) (lf 8707691956389057855526) (lf 12013723795) (lf 12013723795)) (lf 12953575599) (lf 130307833233612) (lf 16845537300)) (node (node (lf 101165338640520) (lf 135255500439656) (lf 101165338640520) (lf 101165338640520)) (lf 936859236700815496) (lf 14093884496544902529118) (lf 16846225512)) (node (lf 131403519221931) (lf 64327135043605) (lf 3416479) (lf 8707601870102859120652))) (node (node (node (lf 112710479093899) (lf 15570108448) (lf 112710479093899) (lf 112710479093899)) (lf 106115288719513) (lf 123709958095056) (lf 139650862661696)) (node (node (lf 99516071190661) (lf 1044949474571255888) (lf 99516071190661) (lf 99516071190661)) (lf 1153027620231151792) (lf 7449976913) (lf 11007123492)) (node (lf 990895282651873420) (lf 130306155323533) (lf 3318163) (lf 8707502788712033533960)) (node (lf 105564995960976) (lf 12618104422856248672278) (lf 9371648630159615164432) (lf 8781388847497343172622)))) (node (node (node (node (lf 10000375941) (lf 7674674278363839266836) (lf 10000375941) (lf 10000375941)) (lf 103916265447573) (lf 2056413) (lf 139647641436176)) (node (node (lf 95667109314694) (lf 140749300858916) (lf 95667109314694) (lf 95667109314694)) (lf 1564843) (lf 16443547845) (lf 123158993305676)) (node (node (lf 118209782145171) (lf 135252279214136) (lf 118209782145171) (lf 118209782145171)) (lf 126458200129735) (lf 17114783987) (lf 138004682637422)) (node (lf 3691372583) (lf 5436416017) (lf 3473723) (lf 1153011673687425032))) (node (node (node (lf 1122313) (lf 101165136543766) (lf 1122313) (lf 1122313)) (lf 93696104730989123407855654) (lf 6241820701) (lf 109961632350236)) (node (node (lf 97316510998665) (lf 8707908128071660404772) (lf 97316510998665) (lf 97316510998665)) (lf 499741) (lf 15638257865) (lf 936833944174329870)) (node (node (lf 31338296188949) (lf 17181491270) (lf 31338296188949) (lf 31338296188949)) (lf 99135754491495030974873608) (lf 17248985273) (lf 1044943975603830854)) (node (lf 7046733833) (lf 114912656949392) (lf 3375457) (lf 8707691939896383438856))) (node (node (node (lf 900803498022609028) (lf 1441824) (lf 900803498022609028) (lf 900803498022609028)) (lf 35737953558581) (lf 17114603743) (lf 105565196386356)) (node (node (lf 29139004497941) (lf 127554489745446) (lf 29139004497941) (lf 29139004497941)) (lf 17114325167) (lf 1957999) (lf 891797948437413910)) (node (node (lf 1269907) (lf 17181818990) (lf 1269907) (lf 1269907)) (lf 630859) (lf 141304358953199) (lf 16846323828)) (node (lf 131404458762415) (lf 134704470204565) (lf 3441023) (lf 8707691942095406694412))) (node (node (node (lf 112710479093893) (lf 16509747232) (lf 112710479093893) (lf 112710479093893)) (lf 12953526453) (lf 140752589652176) (lf 139651667968076)) (node (node (lf 117108525670533) (lf 15839133804) (lf 117108525670533) (lf 117108525670533)) (lf 46734412161093) (lf 202317522370640) (lf 1071946881670430756)) (node (lf 53328528777241) (lf 8117504253868195217548) (lf 3522833) (lf 6789077433839769534472)) (node (lf 12282405043) (lf 135804653068487) (lf 112159850332176) (lf 107761669537806))))) (node (node (node (node (node (lf 1138821) (lf 8707908115977032499214) (lf 1138821) (lf 1138821)) (lf 16308920467) (lf 1108007568553951382) (lf 139647641436176)) (node (node (lf 918820095354028164) (lf 6789149506826970382372) (lf 918820095354028164) (lf 918820095354028164)) (lf 516147) (lf 1990887) (lf 1835104)) (node (node (lf 7822230220957885309074) (lf 1071984266475061352) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 125908377215173) (lf 16577880275) (lf 11141341222)) (node (lf 53328528744465) (lf 7449747527) (lf 3391773) (lf 96766150311944))) (node (node (node (lf 13221798021) (lf 114359142055956) (lf 13221798021) (lf 13221798021)) (lf 134702859460773) (lf 1826971) (lf 112160387203096)) (node (node (lf 44532435656719) (lf 1153022670682914852) (lf 44532435656719) (lf 44532435656719)) (lf 2056371) (lf 15638257863) (lf 1130531058946473992)) (node (node (lf 7896026202252887867526) (lf 108864805060676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1646665) (lf 16577781975) (lf 1130537659237564472)) (node (lf 126455515504774) (lf 5436448841) (lf 3522881) (lf 8560036922513145774088))) (node (node (node (lf 110510650499207) (lf 129752439291926) (lf 110510650499207) (lf 110510650499207)) (lf 100617327796375) (lf 14832804045) (lf 1277980)) (node (node (lf 936828446616682632) (lf 11812519974) (lf 936828446616682632) (lf 936828446616682632)) (lf 4362592311) (lf 16040943819) (lf 1071941932995690510)) (node (node (lf 84122774184073) (lf 135253889826896) (lf 84122774184073) (lf 84122774184073)) (lf 114912455614601) (lf 135256306679992) (lf 140754334302278)) (node (lf 7315169293) (lf 14430150867) (lf 3514795) (lf 127552476479496))) (node (node (node (lf 1155085) (lf 12348489760) (lf 1155085) (lf 1155085)) (lf 4362543157) (lf 1585320401457348640) (lf 117659958689846)) (node (node (lf 99516071190675) (lf 12349472824) (lf 99516071190675) (lf 99516071190675)) (lf 1441187619047702560) (lf 140203773485231) (lf 16845766688)) (node (lf 85837127663781805736280084) (lf 1679437) (lf 9445881521099197104318) (lf 1071984265065775208)) (node (lf 8781442908838841073806) (lf 9003002017000365523092) (lf 83572547584016) (lf 8707908114877520871436)))) (node (node (node (node (lf 1204363) (lf 828743699054985236) (lf 1204363) (lf 1204363)) (lf 64325255864357) (lf 778333) (lf 7822230214356251344912)) (node (node (lf 96216999387275) (lf 8707610890496253411364) (lf 96216999387275) (lf 96216999387275)) (lf 94905178124558540946620442) (lf 15906709733) (lf 112161863598126)) (node (node (lf 1237015) (lf 114361557975096) (lf 1237015) (lf 1237015)) (lf 1026937276964864197) (lf 16443662517) (lf 1130534359494672422)) (node (lf 125906229436549) (lf 7449665551) (lf 3457325) (lf 1062924286098145288))) (node (node (node (lf 13355786375) (lf 828744798566613014) (lf 13355786375) (lf 13355786375)) (lf 9002857885867424759972) (lf 2056395) (lf 139648178307096)) (node (node (lf 44532435656713) (lf 8707755005684329529380) (lf 44532435656713) (lf 44532435656713)) (lf 9224227824150015983770) (lf 16040911015) (lf 698140415144149006)) (node (node (lf 18143619768341) (lf 130855037943876) (lf 18143619768341) (lf 18143619768341)) (lf 57729796874311) (lf 9372058511608756486326) (lf 16845930564)) (node (lf 2617548809) (lf 6510223433) (lf 3391821) (lf 936845488643768328))) (node (node (node (lf 110511187370117) (lf 747687700647411744) (lf 110511187370117) (lf 110511187370117)) (lf 7010591510958326464662) (lf 6510338135) (lf 98967723868206)) (node (node (lf 10134659219) (lf 7674674288259443916838) (lf 10134659219) (lf 10134659219)) (lf 8523341879) (lf 893005) (lf 1130504671472320532)) (node (node (lf 828746454143238280) (lf 1153052360450097232) (lf 828746454143238280) (lf 828746454143238280)) (lf 128106595131529) (lf 2089211) (lf 1130531063778312272)) (node (lf 11142328850567594852390) (lf 14430134419) (lf 3482023) (lf 8707908112678497615880))) (node (node (node (lf 5167620109) (lf 13288128544) (lf 5167620109) (lf 5167620109)) (lf 106115288719541) (lf 141302345490641) (lf 116561118134336)) (node (node (lf 86321931657349) (lf 13288996934) (lf 86321931657349) (lf 86321931657349)) (lf 869299194305118384) (lf 139654017663150) (lf 1130504672546062372)) (node (lf 846763051944411276) (lf 121510062301381) (lf 141304358772929) (lf 76974940848136)) (node (lf 106114751783057) (lf 65426780905495) (lf 6420169578360718196752) (lf 792723703900438542)))) (node (node (node (node (lf 10000343173) (lf 140747420729364) (lf 10000343173) (lf 10000343173)) (lf 101716973740181) (lf 1827037) (lf 9371810759746200797200)) (node (node (lf 783705509597364358) (lf 1044931881579905060) (lf 783705509597364358) (lf 783705509597364358)) (lf 1548443) (lf 16443613413) (lf 112163071557696)) (node (node (lf 100615582834823) (lf 129754720993336) (lf 100615582834823) (lf 100615582834823)) (lf 1026937276964839556) (lf 1103514964915290292) (lf 1441947)) (node (lf 125356406513796) (lf 6510223437) (lf 3391797) (lf 90169080578056))) (node (node (node (lf 11208417415) (lf 90170020102166) (lf 11208417415) (lf 11208417415)) (lf 9002857885867424645268) (lf 6510321741) (lf 98966515908636)) (node (node (lf 97316511015049) (lf 130852890460196) (lf 97316511015049) (lf 97316511015049)) (lf 4362575901) (lf 9076870068535266164902) (lf 138000521609230)) (node (node (lf 31338296188951) (lf 127556637229126) (lf 31338296188951) (lf 31338296188951)) (lf 44535120437257) (lf 17249001657) (lf 1130517868967493702)) (node (lf 7046750217) (lf 114912724066449) (lf 3490135) (lf 7674674271766769500168))) (node (node (node (lf 900799099506311300) (lf 140748494503968) (lf 900799099506311300) (lf 900799099506311300)) (lf 9076653869361651826838) (lf 8523604055) (lf 117659421818926)) (node (node (lf 14161207443) (lf 1153022670817132582) (lf 14161207443) (lf 14161207443)) (lf 17114341567) (lf 15906717900) (lf 1130537656821645332)) (node (node (lf 101165338624136) (lf 17181769832) (lf 101165338624136) (lf 101165338624136)) (lf 1044945627757707400) (lf 14093884496544902398014) (lf 15838961772)) (node (lf 105015240155303) (lf 117112149942421) (lf 3359103) (lf 936845488912203788))) (node (node (node (lf 86321394720901) (lf 15838576672) (lf 86321394720901) (lf 86321394720901)) (lf 12953526455) (lf 140752589668572) (lf 123158724870216)) (node (node (lf 117108257235077) (lf 1062963873080770640) (lf 117108257235077) (lf 117108257235077)) (lf 1153027620231119024) (lf 7449944145) (lf 16845668388)) (node (lf 8117414155484147122316) (lf 130306960629957) (lf 3482023) (lf 6789068426640514777096)) (node (lf 105564995960976) (lf 135804116164807) (lf 98965710602256) (lf 792724803412082702)))) (node (node (node (node (lf 11074117765) (lf 101165002326036) (lf 11074117765) (lf 11074117765)) (lf 101716973625493) (lf 1810587) (lf 85772107743256)) (node (node (lf 1187857) (lf 7305739405685070168100) (lf 1187857) (lf 1187857)) (lf 1564827) (lf 16443547813) (lf 139651667968076)) (node (node (lf 118209782145159) (lf 17181376568) (lf 118209782145159) (lf 118209782145159)) (lf 117661167575174) (lf 16577880279) (lf 1130512370469748792)) (node (lf 100617059360903) (lf 794705) (lf 3375425) (lf 792724803009429512))) (node (node (node (lf 1677860873) (lf 8707691947592964833302) (lf 1677860873) (lf 1677860873)) (lf 93696104730989123407855638) (lf 6241755165) (lf 112160655638556)) (node (node (lf 114908697043081) (lf 1153049058962374692) (lf 114908697043081) (lf 114908697043081)) (lf 12953559221) (lf 15638241481) (lf 1130517865209397262)) (node (node (lf 31337759285257) (lf 1153052359779008582) (lf 31337759285257) (lf 31337759285257)) (lf 114912455614661) (lf 16443580601) (lf 1130531063107223622)) (node (lf 7046897673) (lf 123159329734800) (lf 3408225) (lf 1153022668803866632))) (node (node (node (lf 9597722763) (lf 127555160834080) (lf 9597722763) (lf 9597722763)) (lf 3825655861) (lf 17114587351) (lf 1474612)) (node (node (lf 46731190542357) (lf 17181229094) (lf 46731190542357) (lf 46731190542357)) (lf 1581121) (lf 1040495) (lf 16845553686)) (node (node (lf 1269899) (lf 17181884534) (lf 1269899) (lf 1269899)) (lf 15772262603) (lf 141304358953151) (lf 16846340214)) (node (lf 131403519221903) (lf 1098999269653364932) (lf 3473791) (lf 107761535320076))) (node (node (node (lf 702640716170477700) (lf 2097184) (lf 702640716170477700) (lf 702640716170477700)) (lf 12416622745) (lf 1892581) (lf 1736788)) (node (node (lf 117110136348821) (lf 15973351534) (lf 117110136348821) (lf 117110136348821)) (lf 11953940565910847266820) (lf 202317522337872) (lf 1130537657895387172)) (node (lf 35736342732817) (lf 8707800064226900869260) (lf 3408153) (lf 82472499068936)) (node (lf 12148170899) (lf 122609976533143) (lf 116557896908816) (lf 108861181181966))))) (node (node (node (node (node (lf 1204357) (lf 6789077440436839301140) (lf 1204357) (lf 1204357)) (lf 1089971177462849682) (lf 1108003719927611542) (lf 7527055287578597376016)) (node (node (lf 918820095555379332) (lf 7305658340891777351716) (lf 918820095555379332) (lf 918820095555379332)) (lf 516139) (lf 1990891) (lf 2080894)) (node (node (lf 7822230218758660702340) (lf 1071986465498316908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 125908377247941) (lf 9224480056519836713138) (lf 16845684774)) (node (lf 53330676293657) (lf 5436399631) (lf 3440925) (lf 828737101985218568))) (node (node (node (lf 9597689991) (lf 130851816718356) (lf 9597689991) (lf 9597689991)) (lf 134702859460757) (lf 1728715) (lf 116558433779736)) (node (node (lf 18143082815497) (lf 107763145932836) (lf 18143082815497) (lf 18143082815497)) (lf 1400987) (lf 15638257831) (lf 1130533257969762312)) (node (node (lf 963870386017198214) (lf 114362363281476) (lf 963870386017198214) (lf 963870386017198214)) (lf 44535120453701) (lf 16577781943) (lf 1130512371275055172)) (node (lf 126456052375686) (lf 6510223437) (lf 3547567) (lf 8707610875103090622472))) (node (node (node (lf 110511187370119) (lf 130851950936086) (lf 110511187370119) (lf 110511187370119)) (lf 135801968418983) (lf 14832803997) (lf 139648446742556)) (node (node (lf 936845489248256140) (lf 1044931881714122790) (lf 936845489248256140) (lf 936845489248256140)) (lf 4362592303) (lf 16040943787) (lf 1130534357884059662)) (node (node (lf 101715094462613) (lf 17181573200) (lf 101715094462613) (lf 101715094462613)) (lf 128106595147913) (lf 140753999036600) (lf 13959913552)) (node (lf 1351139265865924644) (lf 16309199059) (lf 3539297) (lf 129751499767816))) (node (node (node (lf 1946296333) (lf 1062950674377408544) (lf 1946296333) (lf 1946296333)) (lf 35737953542169) (lf 12986944728738600452128) (lf 1490998)) (node (node (lf 117108257235091) (lf 1044936280431722552) (lf 117108257235091) (lf 117108257235091)) (lf 1441187619047669792) (lf 140203773452463) (lf 1269792)) (node (lf 85837127663781805736280076) (lf 100344827939109294114947084) (lf 9408965512754617893054) (lf 1130534364192292972)) (node (lf 8781505959783715651726) (lf 1098999269653250196) (lf 6641512492847125954576) (lf 8781713105571002810380)))) (node (node (node (node (lf 80273610948740) (lf 936830091722489876) (lf 80273610948740) (lf 80273610948740)) (lf 64325255864341) (lf 761939) (lf 7084369458605781860368)) (node (node (lf 96216999387271) (lf 1153012775078117412) (lf 96216999387271) (lf 96216999387271)) (lf 1564861) (lf 16443580645) (lf 116559910174766)) (node (node (lf 47832447000599) (lf 8560226100085774745656) (lf 47832447000599) (lf 47832447000599)) (lf 954875284611965060) (lf 16443547861) (lf 138001058758712)) (node (lf 12080947332) (lf 12322920488879407054918) (lf 3522861) (lf 6125057697579801018376))) (node (node (node (lf 10134610055) (lf 936831191234117654) (lf 10134610055) (lf 10134610055)) (lf 9002857885867424759956) (lf 1663131) (lf 105563317338136)) (node (node (lf 10035389081661512712200) (lf 114360215797796) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1548349) (lf 16577781959) (lf 738675560569667598)) (node (node (lf 13745439023113) (lf 17181474884) (lf 13745439023113) (lf 13745439023113)) (lf 44535120453641) (lf 17249001717) (lf 1130531062973005892)) (node (lf 7046750245) (lf 53331750363153) (lf 3539277) (lf 11812274184))) (node (node (node (lf 110511187435657) (lf 828752495148040224) (lf 110511187435657) (lf 110511187435657)) (lf 9076653869361651925158) (lf 794719) (lf 100067235512366)) (node (node (lf 12013707411) (lf 101166210285606) (lf 12013707411) (lf 12013707411)) (lf 8523341871) (lf 130307833233612) (lf 936833944576983060)) (node (node (lf 84122707067016) (lf 129757942218856) (lf 84122707067016) (lf 84122707067016)) (lf 128107132035209) (lf 2056435) (lf 1130534362313244752)) (node (lf 11142328850567594852366) (lf 16309182611) (lf 3309941) (lf 8707502790911056789516))) (node (node (node (lf 86321394720907) (lf 13959299104) (lf 86321394720907) (lf 86321394720907)) (lf 101717107974297) (lf 141302345474257) (lf 123158187999296)) (node (node (lf 99516339658901) (lf 1044943977013116998) (lf 99516339658901) (lf 99516339658901)) (lf 9445602264933595545776) (lf 139654017630382) (lf 891802896575283236)) (node (lf 990878240020267148) (lf 130306155323589) (lf 17248821441) (lf 8707493781512778776584)) (node (lf 12886352046) (lf 12618104422856248672326) (lf 6641530507245635469328) (lf 90169483231246)))) (node (node (node (node (lf 11074084997) (lf 936845489449074708) (lf 11074084997) (lf 11074084997)) (lf 99517816152213) (lf 1810643) (lf 112159850332176)) (node (node (lf 95667176464522) (lf 1062946280089419812) (lf 95667176464522) (lf 95667176464522)) (lf 2056381) (lf 15906676933) (lf 123158187999296)) (node (node (lf 118207768879239) (lf 130854232637496) (lf 118207768879239) (lf 118207768879239)) (lf 1630279) (lf 2023543) (lf 2056368)) (node (lf 125356406513796) (lf 663629) (lf 3424565) (lf 8560027915313891016712))) (node (node (node (lf 13355901063) (lf 11812388886) (lf 13355901063) (lf 13355901063)) (lf 30239992635415) (lf 6510321693) (lf 100066027552796)) (node (node (lf 114908697059465) (lf 135250937036836) (lf 114908697059465) (lf 114908697059465)) (lf 499765) (lf 1908841) (lf 1130511268139532302)) (node (node (lf 31337759301641) (lf 129755660517446) (lf 31337759301641) (lf 31337759301641)) (lf 57729259970569) (lf 16577798329) (lf 13288824902)) (node (lf 3825508361) (lf 123709085556881) (lf 3359067) (lf 101164197019656))) (node (node (node (lf 900803497552822404) (lf 1044926379994693664) (lf 900803497552822404) (lf 900803497552822404)) (lf 9076653868811560468630) (lf 1040479) (lf 1425454)) (node (node (lf 7748434236364146507923) (lf 108862791794726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819292335) (lf 130307833233612) (lf 747682760361295894)) (node (node (lf 237595) (lf 130857722298476) (lf 237595) (lf 237595)) (lf 1044949476249747592) (lf 14093884496544365527102) (lf 16846258284)) (node (lf 97318524477583) (lf 134704470319253) (lf 3383707) (lf 11812306956))) (node (node (node (lf 112709673787525) (lf 15972810784) (lf 112709673787525) (lf 112709673787525)) (lf 12416639129) (lf 1153045214564942032) (lf 1638472)) (node (node (lf 117110136316053) (lf 1071971072335528016) (lf 117110136316053) (lf 117110136316053)) (lf 1153027620096901296) (lf 7315726417) (lf 1044925283906158628)) (node (lf 18143888220177) (lf 130305886822541) (lf 3547567) (lf 81372987424776)) (node (lf 12886352016) (lf 118211661586583) (lf 100065222246416) (lf 828759097989333006)))) (node (node (node (node (lf 13221601413) (lf 8781478922788425629716) (lf 13221601413) (lf 13221601413)) (lf 134702591025317) (lf 1827027) (lf 7526974227183351070744)) (node (node (lf 9346855575561) (lf 101166076067876) (lf 9346855575561) (lf 9346855575561)) (lf 2056383) (lf 15369543845) (lf 1130512367248523272)) (node (node (lf 819738705199775878) (lf 8707908139066776682552) (lf 819738705199775878) (lf 819738705199775878)) (lf 126457260597382) (lf 16577880247) (lf 12349300792)) (node (lf 127005875364007) (lf 6510223377) (lf 3408193) (lf 6789149491433807593480))) (node (node (node (lf 4899086345) (lf 108861718052886) (lf 4899086345) (lf 4899086345)) (lf 101717107859607) (lf 15101305045) (lf 116558702215196)) (node (node (lf 114910844559501) (lf 1153051257985663012) (lf 114910844559501) (lf 114910844559501)) (lf 12953559197) (lf 128108541542600) (lf 10403037198)) (node (node (lf 31338296188937) (lf 127557308317776) (lf 31338296188937) (lf 31338296188937)) (lf 128106595147973) (lf 17248886969) (lf 1130533262130511942)) (node (lf 385067) (lf 123159329702032) (lf 3440993) (lf 107761266884616))) (node (node (node (lf 13624254603) (lf 129754184122400) (lf 13624254603) (lf 13624254603)) (lf 4362543159) (lf 1843297) (lf 139650057355316)) (node (node (lf 46732801155093) (lf 8707908129171172032550) (lf 46732801155093) (lf 46732801155093)) (lf 11806208975238779568160) (lf 8523735087) (lf 1044920335768289302)) (node (node (lf 1286173) (lf 1153051262549065832) (lf 1286173) (lf 1286173)) (lf 13758980235) (lf 9445881521099734106334) (lf 2097307)) (node (lf 131403384938639) (lf 990909030104334484) (lf 3506559) (lf 108861046964236))) (node (node (node (lf 7526974222789667537028) (lf 1062977062656868384) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12953526425) (lf 1925349) (lf 139652204838996)) (node (node (lf 117110136283269) (lf 16510222454) (lf 117110136283269) (lf 117110136283269)) (lf 117111747322053) (lf 7986913395) (lf 891803996086911014)) (node (lf 53328528777233) (lf 8707854109071898132620) (lf 3424537) (lf 8707538817509052563464)) (node (lf 16308936883) (lf 135804116066455) (lf 117657408552976) (lf 127552879132686))))) (node (node (node (node (node (lf 1138823) (lf 82473304375316) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 1108007568553853078) (lf 6715425569931664982032)) (node (node (lf 1171471) (lf 91270471270436) (lf 1171471) (lf 1171471)) (lf 516123) (lf 133056612319460) (lf 98967723868206)) (node (node (lf 7822230220957683957892) (lf 107764488110136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 117111747289221) (lf 13724904574675183108148) (lf 1130531060959739942)) (node (lf 53330676293649) (lf 7449747471) (lf 3473693) (lf 9127067656))) (node (node (node (lf 10134560903) (lf 17181081620) (lf 10134560903) (lf 10134560903)) (lf 134702322458773) (lf 2056403) (lf 123155503644696)) (node (node (lf 44531361882121) (lf 108862657576996) (lf 44531361882121) (lf 44531361882121)) (lf 2056363) (lf 16577847527) (lf 936833944040112140)) (node (node (lf 963870385950048390) (lf 127556503011396) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729259987013) (lf 16577650871) (lf 1130517868833275972)) (node (lf 1035927981531652230) (lf 53331750395921) (lf 3293509) (lf 1153012773199069192))) (node (node (node (lf 84122371432581) (lf 17181098006) (lf 84122371432581) (lf 84122371432581)) (lf 105015642742935) (lf 14832738461) (lf 95667980976156)) (node (node (lf 936845489248256136) (lf 1062946280223637542) (lf 936845489248256136) (lf 936845489248256136)) (lf 8523358271) (lf 9224444023324234301610) (lf 137998641659924)) (node (node (lf 101715094462601) (lf 1153049061915164752) (lf 101715094462601) (lf 101715094462601)) (lf 128107132035269) (lf 140753864818872) (lf 16846028880)) (node (lf 1351139265865924620) (lf 14295916691) (lf 3375473) (lf 130851011411976))) (node (node (node (lf 42333143965709) (lf 140749836845088) (lf 42333143965709) (lf 42333143965709)) (lf 3825639449) (lf 1585320401457250336) (lf 139650191573046)) (node (node (lf 99516339626131) (lf 1062950678941237304) (lf 99516339626131) (lf 99516339626131)) (lf 1441187618913452064) (lf 139654017663206) (lf 2056224)) (node (lf 85837127663780156267462668) (lf 114912724082885) (lf 17249067233) (lf 1108016360619688046)) (node (lf 8781505959783715618958) (lf 1761367) (lf 7822104113566684741648) (lf 82472901722126)))) (node (node (node (node (lf 4630683653) (lf 9932374036) (lf 4630683653) (lf 4630683653)) (lf 64324987297813) (lf 778315) (lf 8265006115321614434320)) (node (node (lf 783705509597364358) (lf 828759099465728036) (lf 783705509597364358) (lf 783705509597364358)) (lf 1548467) (lf 15638241477) (lf 139649654702126)) (node (node (lf 100615582834835) (lf 8781587028970692018232) (lf 100615582834835) (lf 100615582834835)) (lf 1026932878649892996) (lf 16443547829) (lf 138001864065092)) (node (lf 15302295717) (lf 12322920488879407054862) (lf 3457327) (lf 792723703497785352))) (node (node (node (lf 11208351879) (lf 10066591766) (lf 11208351879) (lf 11208351879)) (lf 9002839869819446395028) (lf 9224371956932425629850) (lf 7822338305145354944536)) (node (node (lf 79724190736521) (lf 127554355527716) (lf 79724190736521) (lf 79724190736521)) (lf 4362575925) (lf 16577781927) (lf 747682759824424974)) (node (node (lf 31337759301653) (lf 114362497499206) (lf 31337759301653) (lf 31337759301653)) (lf 57729259986953) (lf 16577896633) (lf 1130533261996294212)) (node (lf 3825524745) (lf 6510223377) (lf 3359055) (lf 1044931879700856840))) (node (node (node (lf 684626317392527492) (lf 1044925280483049504) (lf 684626317392527492) (lf 684626317392527492)) (lf 9076653869361651925142) (lf 8523620447) (lf 105564793733166)) (node (node (lf 14161191059) (lf 8560118003799113007142) (lf 14161191059) (lf 14161191059)) (lf 12953575607) (lf 15906717924) (lf 10403086356)) (node (node (lf 101165338640532) (lf 130857453863016) (lf 101165338640532) (lf 101165338640532)) (lf 1044949476249747652) (lf 2056427) (lf 15570526312)) (node (lf 97318524510375) (lf 1089988771796639890) (lf 3449251) (lf 96766418747404))) (node (node (node (lf 112709673787531) (lf 1062963868517138464) (lf 112709673787531) (lf 112709673787531)) (lf 12416639157) (lf 1153045214564942032) (lf 1572928)) (node (node (lf 117108525703317) (lf 13960085584) (lf 117108525703317) (lf 117108525703317)) (lf 1153027620231151800) (lf 7449976937) (lf 1130512369127571492)) (node (lf 990895282651873428) (lf 114912724033677) (lf 141304291655872) (lf 792711608869699592)) (node (lf 11879694480) (lf 12617996332616565440534) (lf 7822122127965194256400) (lf 8560027918612425900046)))) (node (node (node (node (lf 13221568645) (lf 11812372500) (lf 13221568645) (lf 13221568645)) (lf 134702322573461) (lf 1810635) (lf 9371900831738748370960)) (node (node (lf 95667176464518) (lf 1071953479344177188) (lf 95667176464518) (lf 95667176464518)) (lf 1564851) (lf 15906676901) (lf 139650862661696)) (node (node (lf 118209782161559) (lf 134152767569976) (lf 118209782161559) (lf 118209782161559)) (lf 5839069255) (lf 69826975031351) (lf 138004279984232)) (node (lf 1368103) (lf 663625) (lf 3424567) (lf 8707601867903835865096))) (node (node (node (lf 13356032135) (lf 7674674279463350894614) (lf 13356032135) (lf 13356032135)) (lf 65424633159703) (lf 6241820749) (lf 105563585773596)) (node (node (lf 114910844559503) (lf 17181212708) (lf 114910844559503) (lf 114910844559503)) (lf 4094074909) (lf 860233) (lf 891797947900542990)) (node (node (lf 18143619751945) (lf 130855172161606) (lf 18143619751945) (lf 18143619751945)) (lf 57729796874249) (lf 17248985321) (lf 16845946950)) (node (lf 7046897701) (lf 123709085524113) (lf 3391835) (lf 8560117987306438590472))) (node (node (node (lf 900803498022609030) (lf 114361021104160) (lf 900803498022609030) (lf 900803498022609030)) (lf 1515577) (lf 15101321431) (lf 139649654702126)) (node (node (lf 1220629) (lf 8560226090190170095654) (lf 1220629) (lf 1220629)) (lf 17114325175) (lf 15906668748) (lf 882790749182656534)) (node (node (lf 1286299) (lf 17181802604) (lf 1286299) (lf 1286299)) (lf 1044949476249731208) (lf 115457101795695841518534718) (lf 16846274670)) (node (lf 131403519221927) (lf 121510330671253) (lf 3408255) (lf 1062946278478807052))) (node (node (node (lf 112710479126669) (lf 16375513120) (lf 112710479126669) (lf 112710479126669)) (lf 106115288703129) (lf 140752589668560) (lf 1671244)) (node (node (lf 99516339626117) (lf 15570698344) (lf 99516339626117) (lf 99516339626117)) (lf 1613893) (lf 1657385143260479568) (lf 1130533259848810532)) (node (lf 35736342732825) (lf 8707854109071898132676) (lf 3408145) (lf 8707529810309797806088)) (node (lf 3691421747) (lf 135804116164759) (lf 105562780467216) (lf 11812323342)))) (node (node (node (node (lf 11074183301) (lf 1153022669609173012) (lf 11074183301) (lf 11074183301)) (lf 134702591025301) (lf 1827019) (lf 95667712540696)) (node (node (lf 18143082831885) (lf 8560118002699601379364) (lf 18143082831885) (lf 18143082831885)) (lf 1466539) (lf 16040927463) (lf 10402988040)) (node (node (lf 963853893275631750) (lf 1153049060304551992) (lf 963853893275631750) (lf 963853893275631750)) (lf 1035945575462789254) (lf 17114783959) (lf 16845832248)) (node (lf 100067236438150) (lf 663569) (lf 3440961) (lf 7674593206973476683784))) (node (node (node (lf 4899151881) (lf 114359276273686) (lf 4899151881) (lf 4899151881)) (lf 135802102669479) (lf 15101305037) (lf 117658213859356)) (node (node (lf 114910844559497) (lf 828759099599945766) (lf 114910844559497) (lf 114910844559497)) (lf 12685058205) (lf 16040960235) (lf 16845488142)) (node (node (lf 10330428900450345598984) (lf 129756331606096) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 110514274869385) (lf 140753999134952) (lf 1071965573368102982)) (node (lf 11745452171) (lf 1008921229187940496) (lf 3473761) (lf 108860778528776))) (node (node (node (lf 13624270987) (lf 130853695766560) (lf 13624270987) (lf 13624270987)) (lf 35737953558553) (lf 1585320401457348688) (lf 105565330604086)) (node (node (lf 46732801187861) (lf 1153049059096592422) (lf 46732801187861) (lf 46732801187861)) (lf 1441187619047702584) (lf 909359) (lf 1071941933532561430)) (node (node (lf 18143888187405) (lf 1153052362060709992) (lf 18143888187405) (lf 18143888187405)) (lf 15772246155) (lf 9445881521099734106302) (lf 2097403)) (node (lf 7010555477762724118670) (lf 1098999269653364884) (lf 3539327) (lf 127552744914956))) (node (node (node (lf 918813498284261508) (lf 140753326932000) (lf 918813498284261508) (lf 918813498284261508)) (lf 864792845495992472) (lf 1990885) (lf 1753174)) (node (node (lf 6641530511650192507012) (lf 2097328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 125907840344261) (lf 16577896691) (lf 1130512369261789222)) (node (lf 53330676293661) (lf 8707854107422429315212) (lf 3490073) (lf 738665108095631368)) (node (lf 12282388627) (lf 1108007568553951430) (lf 123154966773776) (lf 130851414065166))))))
set_option maxRecDepth 524288 in
private def p18456 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175254cc7ed15222a5e4568385114d2a56014805295270f642754a9180560c6a547c02b13992a3625284bc95170d7403046ef8dda1bbc217498985aa2622544c48b09792a1e013811e89ff151c27f8544950b12541874a83893e12f42b3898e9503263c5234a7f80da003253ec56d00b129ee22082bf02e129b62b38476915713d44554a67888205b24c2c4590ace10fc23a4971883a0f7a4b1c893036222022eac1d70956068a18fc4b1063d174621a84628b9f055c4b845c38a9e258a2e0c01114d916de0128a66824b04f4092416382aa058a2d2c447130905960aa816482cf05540b3416182aa05822abc5490aad154e2a485528aa315242a845558a9215522bcc5a50af116d62e185c08aff170c2bf45a98b9e16a22cac5cf0b2916662e885988b5717442d544118baa16d420845998b6e1042145c599051529e624284ce9477055c51d4a7789520c624fdc54d13f529d625289d681ab056406a45058a9a14122aec54b0ab915862a585608ac7152c2b1416b82ae05aa0b6c15702d905ce0ab8172898f153c26349b7806626da4e9c03313a5269e01b89a694e70dbc1874a71853e0a641264a6f87860ffa536c0b9009d29ae27f852a842f085c1554a69805207540d14a678166013a532c02b0641298e005807a94c300ac52fc4a90639297625584e694b700a411f4a59882a0ffa52bc45b13b5278e22789e28127013c0018092936f09244db4a55895e068226bc44709ad294e4be82dc93eb27d421780d3079d294601b89a887af033c21743d387ae0f4a527c23d133d29360188320847f12bc11f43f9898210ba1f9c3f907e5292e22183de949300ac18e4a47893e12f2283c48907a2141a519c48b1465291624284e89487128c1a2831c9483149c1284a3f828601521f2c013009d0f861f0841507c928f62938404947711140b64a3988fa13a251bc29f03bd086614881de8427086410982aa87e70fcc2174a35822e05422d3c33d097915c62b885a6946712fc268423f847e0692518c4bf09d128be2ac8096945b07041554a2b82d2041a4e9c4a513a5101e20f8376880b101420e8406945300dc4dc4a278786100a129c02700a90946128829704a5289600880af1405288e002800102392886000811e846700c418e422f84660a3c1174a1f887a287622b8470933f00dc4cf4a1b81de11141ef4a198762172a50bc863024b04ec4074121824a0024090455f8a42157a50ac01b0319284e4078863025e20ba508c0cb01fd172e21e847089af002c038897089a7135c23e84d28b17172c2c5458d8b4a1632507c52d07bd07360de81cc832b12740ca43d387a610ba506c05b00f5282e16a824a9413032c08f496f839a15244b74a07892a2652502c0cb0209280e02d807e91eb23cc47a84ef11e128062b6847688f310f421f831282130424500447788f2104c23b423b8476165e2ec85cf0b2d280631381750c8127fe4ff8a01030e1882500c62713ff060c0c0866c82e3055c0b849fd93fa06040bd861a93fb18840ba863693f70f1428249f980b60242391c1f905551b4e255848684131c8c10486d293ef0b1416f47d3804e0142055c0a501561f4a402c137026204f440249f58a9a1404217408581960402040c081000602124f7c9ef08c527ce22182fd06f127c623289ef85c627b62e085c30b410bd622c82f493d710c422f42f58a9615ac16985628213060c0be861a8207040c002810885e7005424d821d0325016617a828d05e5015e02c800100ad27a6010830c93cf002c004809093cb130c1b049dd806a27724f1c4650aaa27864b385b893bf16f42bec5cf0af927761fe89aa93b70b642b249d9891e0c2a4ebc4910979275625881a293a708f40d2455f85ae157a4e8c5110a85273e1a089cd89460c7a4e5c1f904991b1601081048b9b002c08f45658a9615921b9c49506e60c4a2b8c5710b991b0e36286c3085d272624e8023061d271e1a089c589460c72030c15b00c1270e0e981cf0555270602f8090937f12c40f049bd8016049a4ddc4bf09cd26e6258831c936f12bc0d249b5819604724d9c3b108e126c607c80e9001926be07280f3001905be222816e935b110c1ee49ab895a0c824d4c4b10641266e0ab899a934f12c40d349a5857a0bc24d1c43f07620de24ccc157133116be2ea85ae934310fc1bc499f896206922d8c5d50b6126762c185ba8b1317442c445b38b8616ca4cdc44713330af40b8455f8a96157a4cbc15b0121265625f84ce8b93172427c4993894e139a4c8c483090a139a4c7c47b08fa139a4c6c4db1316174e27d85c98ba617542e345738ae617224c5c54908aa136c2a8496584ee25924c4c255130f0a7c0f4498580f205c22bbc54909b615da4c1c29103d126061ae842e92ff00940298003012125f62ce85838ba2160a4bdc59d0b2717442c9497987820fc24bbc4a912eb00d418e4973857e03b4172497182e205b415f810489db03d40a944eb89320c4204bc4eb090213b204ac095000e025a2d1c5df05be15d62ba85a292df176c2aa496d822605422edc5db0b1f172c2c7496b819600324b4c3c307bd259e2ea85d292cb0aec1754577858e11542aa82e30ba617542cd44698b0617442bb42e787361134232416f82ae03bc0b742e582ae05ba140c2e705020b92233c35b06ed102e234840b08cd258e26382a5085d) (ReplayFast.packedGroup 6 0x19d43708a690d4d1b8636c86df02b62ebc0ce8049011e1a9e1c586aa8b6f056429a85b7023e14f43704623802a2dca2dbc423085216dc3ae83fe8b6f108c21483a1868a0ffa0afc5b70dca1c4c211841b02be0e8405f81f505d211ca1d0c423083611c20afc0110e26004c00b842d08361c0402b8675017e0de437e83a10d9a04ac0ab815f0d4d0e8631383a10c451d762458ad08e03004c02486f50dfb04ac36746f582ae04242f146ed8df219d235bcbd90e0516de5d786b70e2616dc5ed802b00522dcc152829b0d5e1ca45e946af8dea1c0435783850dda1bf2357c6c1035a1aba37ac423085a106c21488ad17821bba35bc02b00521c4c2db8b7317b610b4211841b0852010c3ae86b7115a1bbc37a8bcd865619d235bc7010cea1adc5e681ad06561bf23a4c74f035a1c0a380c701035a1d223aec53d0eb92f7e25384e897bb12042674bdb97b602fc389415f82be186a5edc057009e0d34014870316e62f6637881ad0e9d1bb639c81ad0dd92f5e05b899697ab02fc1dc4bd383d207ba5e8c0bb179f00440294bbf82b2056c01b800c8437086c1ef460f800202622ffc1570bfe055c307473f86da00ac37c46b78d820cac35b46b98e7e1ae25cec15902b619d4024800c93ab00dc4ea473f870e0e1439f46c3847e100a35cc42d0846106c21486b90d860e0c35b45ff8bd205fc2ff4729893e2efa307cb9d0c1d1be6394874f064e1cd2356c6f907161ab21b6c495002e0d241b64bcd870a1ce25e5c015175d2f262528a88978f09d408b8527049d2f16009814e978705640ad801700192f061c286ac977f122c1508429097e121c29d85350a09169e25185a68e131c2437e838b0d5d2ef64f682e6977709bc1164bb98916133a5dbc49f09cd26fe152829b02b602644df8232976b00845084bb3897e1b4a1b6c36d061d2ec61a684bc975f05640ad800c9737061c5cd4bad80d605925d5c49509260f6a5d4c54f098610ba5d3c435162d2d6e2198b5a974b00ec05644e1837a02242704ba386ae0d442518320973f10d40be8b9e89c30b34270896e873b0e74226843502fa2e7c4ce84648af315e42e24ba180f205ca5cfc2b900ca05925cec5f7173705f431b44c189820d825ccc797117206cc44544858926133c2428512972f0b640f3c51f08b615820f1c1e70532078a51dc0ef14752dde15f8b76972b059c03180c2972703bc1ee4b91822a05425c7c4cb16ad2e362658b8b872a2d5a2b1c4590ace0b642b14b89888225ca5c3c07702d92e1616881ee97070b4415e8b8184fa15b41774b7f84fa2d9a5bec41508052dee15d827705dd2de616881eb05d52dde076816a96eb0e942e44b73892e06424b2c2d112c92dc606785038a060f3a5b7c27905dd2db624b818e96d710f45864b6985962d2a5b3c2bd05dd2d9603b899a92cb07ac4b24b6388b2159c2394b618a6610125afc5b516bb0e6c22f4b5b86b20d925acc45908e52d5e16384db16ab11542e44b5388b215925a8c19b14152d3e1638552969b098c4fb4b4b88aa2caa53ec27d14f916ce2ee85b50726117a1f8c5b307e12d260a78011168f009c0294b45876a10fc2384b4384c60b7a5a0c41f06f92cfe1be8b3d86f22cee24a8310967303d41ef4b3789320c3a59ac4ab03412cce22082e4966311642384b2f878e0352596c1ab11892cae26d85549653125c0c94b278786100211cc19904710e3e1ac838e964b2a741be4b2389ba1722590c27d00b12c7e01280988fe300d44da45c98b9215522c7c4a70fe10a2e0fb81990516163c0e54b1d859e09cc1774b1b895a0c6258cc4e10aa92c5e06c8162962b0f0c1ed4b1381f60b92550c44115412c4628b8552961f10741ed4b0d88ae11ca21bc2b5086e01ac06f8166961710f423945b38b661772584c4ad149115ee2c1857a8fb3007c0c647d18eda1f440da87d8960f12440c7499988822662582c44102e12c0e01a831a84e30b3c13882ee9603050c5044aff89222bf600a8190951f0d145474afb805a25aa57cc0cd04092bde22c856095eb00c452f4af3893e275a17dc3d105f529162418a4495e3006c0c84aef8936063a2d3c48f0b4d2b8e24e8ae295bf007c56f4aed8002064a515c01914552bae24e802303212ba600f849b044e064a573c01d06190fee1fd832095cb1274011831295c7008c1884ae1891e0d1c5394a9380422a4a539c01d14e52b7e2488add8436064a56dc03513892b4e2518ad295b30d6c2634ad783f2093a56ac0bd03e92b4e1a0823295a3128c25e4acf8936064a566c1f905aa093a565c41308052b2623d8190958f044406a4ac5804e051c02a4ac3883a11c2560c027009d2afe2488190957b005c1a48052957700540c64ab98052013a55bc02b068a014a521c02b14852ad6012804e956703b445ac2bf088e0b921c0c02513f10dee1bd8417070120ce45a8832956312bc0d14aaf8382121a54cc2bb04552a5e1ec83129463120426647ef8a6211da3f6c49f146112263f6848915321fbc1a288a68fdf1fb43f78a9691670ba40fa47f1932214aa3f7c02b115a22cc3f784f3155a1fc2459c02b115a0e1c19084a911652ab62548320955710f41ee4aa9887a10ba553c43f06ed12261c288ac85f7122417d4aa5802e2a8e247830e95430af417248b587d622d254fc1ff01a9258e4b1888e953b107c2384a9b8052)) (q (ReplayFast.packedGroup 6 0x304628f8a268acb14842b24c0f803203fa606c20104990f361e6850484770b2c2ab8517021a08ea535c54514d6151a286c3dd07be1434187407d8016001403e455788a6155a367c26514a61b3a176c27305d90f561ea8102981707fc1274c0989b207a2603c4a3090d298e147824e945700645318a2a980b0b5c29085690ac1300e248819293f7080428489fa94e3073c5384c018a4e045c52089d508092ffe1de88ac97fb0adc21c80df02c52fee00980fe8b2b295459a85648b0b16142ca821097f30014004804e97ef14342434bf5883e0de25f9c2c71695071615881c48e07138c38149f980020402017c1e503c200bc4fc4bf1800e000403f4bef80222a521f1c44306fe10941f14bed857e2eea5f0cbe1002a08a25ddc0ed17762dda5f5c02b00a52fa6253876700192d561658b5497cf1244246822e97cb0bf44d64be38926133a0c5c0f7031608ba5f0c229165a06425edc497099d155e28b85568a1707e4287850b0de928b62a78a2c96ab136c1cf8b5497b30f0c5ebc44305fa0f6a5e9c44312d11e260f281df0f0312ac0d2477f8f121e040d6877e9797000c02747cf97720044003807a8b17111c15f858a8b4b0f2c21742e385620b8a26bc6d9057e055c2238ab30b4a135c3e786f081f7144422280fa97772cb45788228965b08a424d822c81f703ec4b447f5802604022c3c587038d1fae169856916f51e8e22183768f3b06dc462476f8ede1fd40da87ea8f1b1e743c681b70f4523265dd8ab1049d224e213841907b911a623480ac8af715ec0a04881887223223c7c78f11262cb43d7478f8f1e06cc0dc8880978710e415988c981b6058a44cc11316a11ec63d888c9035622623c7c78f035a1e6a5e0c3c90a36142c0fe4bbf894a15125ddc1f904952ee6008804e9583288c5604baf842a0aaa049c02501251e9e46987a7036a22325d6c1b710952e9e48d8847026a1f225d0c1f90a4209325cec02915612e4e0f281df09562dce01481a496b723ec47b84ef11f125e60858978968f29544d3819f006610125a0c2b30aed03d628880f5045d2ce6253852a93b713944ed4b23893e121a58cc41508012c5e20a842506fd2c4e2098b40962300940294b0182a62d1c0a74aa58786286a2c5c0f71741161e2c58586952f039c07b800c94d308bc57583e0947311ec51c4a658066068a52bc29f052208aa4d4c0e3001907f60fe850482bf26a4267400f82be003a4f1c01f032115fe2bf85a0937f147c52b49b983f600324d4c4930916150a4cbc50f0a851c0622182fd0e020f6a3f9c1990fe51f3e073800c8e9307843a481e48ecf06fc0f44763803a0d5a39fc2e50e7e05c23aecaaf05551d2601781a48e7f006403f473982e20b9400c8a028e6b25f414040a7814e1f3a394c01d06251c761ab8a65069d1c26014819e8e07139424346d9857e1b62380c42506ed1bf607a83e08df309a414046f5890e14940ce824c8a4b147429284868de30afc17246ef859a2c8a376c54913c5198e33189be89af000c26b46cd8a221b32370c2cd16311b7e1e18b9287270e4c5ad44e182f22e9a22ac45509c11b3e15b8b168d870ae436742fb85961b0a007c00f05f50fee25483fa8dbb009c58046d9888a2c4a2d2c1570b491b5e15e816e8d4f1264353431f86962a920cac037063d008e01181948dab10cc1d284648d9f10ec5d646cd83f203ec5dd46c388a62c42360c45905ae15820b2c43b02c91af628883de8d7301dc51d46b78a42093a2e8c44b0ba11abe23189e10aa51ab62888b388d57111c0b8416580ce0592353c021152d198e0188bd6897f12fc30dc4a909cd17fe000831c8bdb0bf41ab45e5805a02622f0c17f0c3515c62b885e501b617b22b8c0df01ba1782283c00101050a96137827b0241006e00d8b72853712fc5dc429380462dca0afc5710a0d023e047867502be2f240148bc313721be211bc117029d057e3818663035208da047c6630c46023c38181a90de1023e33186e50846106c0478343177e11c4009804900961bd409c86ce811f1c4c54d80290646198c31186e502be1a9c5ce808f0846106c2ff86ad069a11c20afc15f0dca1c4c3118663153600a4149829b05de0a9404786ad069a15b4355408f82b6075404746ad8d5a06dc360873907161d8a356c42d0846106c21486ad0ddd1aae0ac815b001a004c02586f502721ae436646a7805205640ab815b0d5627f2331c15f0e390a960148049175d08fe0a1804e846f188c378415f884610a40af8147046e0a9411f8bc308061a9c331831f0dd91aae025800c8d4f129413a81a48b6f14bc20142a5846e0a944cb80b30e250a9611b815f0b6e0a94331c04b175d0a961528047175d0a9624582a505361c4c52381e904fa07ca2dbc23717961ada11bc15f008a19d40af8147008a0094014802b046e00040a4841b08521cfc37c86af16760bcc1ef4237884610a4200829b05421ca429a82550b6e1c2439a86a70ece08dc1f586628d4f0e2c35e45b78d561a9c36c415f8e26188c37885b702be0094014802b004e1aac36a86d9035a1b7439486a787161b7a2dbc15f0b6e1a9c36b86c3047a1d22361c42308521b740d686c30da91b5e0ac84230852047436e81ad0daa08fc4cf84088d4f056408f86dd035a1b5454d86df13521b6436b819f03aa1a9a36bcbc30dae2a6c36f86d9064e) (ReplayFast.packedGroup 6 0xe24208400f801e08d2149c2930ea1003e2048293062a07242a587510e561d5c1a980150d620bcc3ac84fd131e194c0c986d1040e003a358c54f0a961c7c0d88a5d0e09194e00f8adc8c4f02fc02b440985261d441dec4ef0e661d52149c235047712442a7854d0972121a11ac675039308d41498c47094a008c1918ae3039208ec56f86a10e3e06bc382429383920a4c3134377885610641bc801b06ed08ee20c84270d7908d611a81c90526190439d423585260724350821b865e1cda0e4cabb0e5e009414983230392086c57582350922291c11d83250d760e2c3a6423b8d6a0e2c39842358e4a1cb210dc1c905262bf4248849d0e4a1cea0e4c2930646086c02b80bf0e2207241938aeb0e1d0726149872f004a00a4013821b0646015c05f86db0e22153c2a681c90e0e1ac42488487093e0e2c38541c98d66153c2a6823503921c5c38c8491164508d6388829d054e077c30f87170dc604cc2a5829d0842195c2a7854d0546109c248848709420954204864d0ca60e2c11a823a84370a4c3a5821b0e760ef4388421b8e5e0a4c01486ff0362086a3a5c72f00521d2c10d81b10e09086e14983230832109c624871f15c60bcc10d474b8e961d441dec72f008200a40128323054e0a5414e8491148e07a41de8b8103e51d2e39780250e961c5c24f871907161aca3a5c54f0a9a121c24887168e5b1cb4192874a8e5f0c8c00a8053054e10ac626872f17a202d40304c4d802a0c8c02a82950546109c006818d110603540a38be08e5f0c8c00a805505261064213872f00461ab4571472f8e561cdc19287468527312c626872f188e12a43ab84ef05261d52397c66d0e6213bc399872e989b312c19a832306621a843db8747017e1c52625c751180f12442a7854d180d2f6e0588a028e67153c5ed466d8a9e186e2a5861a8c831d4419786a08c4f1a8439b83290e5517862f086270cda05dc32047278a460ffa392c72706560cc439247278e660c9c3934c498e6e0c9c3954c478a9e153424e848695cb2b8c1d88ae493cb27942174615899618520b5c2bd02d5212e3bf81b90366212a61cc4dd0dd91a666238698947f009c0098a3e95ab2b5449c4bc58646209e0e186988f4f1f2409d88268f331e9c0d781a90f312b563e4832912591dae09480568d33128425e43bf838612845d841c3892214c445b8c47178a123c2458491097614d4298891b036a255c3e488ff03ea02fc05c847706f61a641d58957128a23fc45b8c3903862b541df80bf0ed5311e25d8674988b160c2dd82e6988710fc586479f83521e7a620c425082e0f6a61fc457164d30ae20e846e979f30ac5e74c3b98761e5c3dc81a90f4930ee61d81b5035e222a61dc8a1035623425e2c491097614d42988bc5187630f648d8c3d116d2f1629884910a6a246c45b81a911b623fc5e28c3d836a1f225e2c029156207ac25d8535136e2f1454a4c3b80ae22dc48d81a911b623fc01481eb156130e645b81b5123527e600489f8975710f41ed841d08e5133621e896887f32eac266854f07f130de1cd84db05ce13e42b985be97df096416f4ba189460c62576c4b9069d067e0d0819f08f62bb257ac26f1741198e57a86628d9b02e45f744e1857e1b321e6c2b709c1080e10183cc87f700d41fd4c358a4e0ffa619c7bd06621f0a618c117147903d613d80f48a0f001c28341fb81c607ea340c44f08961a02617c499062530b60198a089857001c000807a8e530dd43944a97936e0ffa4d4c9a90f7a2a5c3e14c29884a105c1ef4c278572058a612c297051a08aa611c0ed02a5308620589ed0501307e005800500fd3076067810098370b1c3764ac7866a24924d4c9a9124e0ca44994a97864e1efa4d4c32f066a248a3b4c8e30f5a06d444841fb879607ea357c9c9061627a424c822e8b2f1234248822a8213123c18840ab88ba04242f181790bd102a622786ae814f029c2cb80ab01521da2467c891118606ac3d648c58a7208c244fc27b02a5222615f89b9152e08b203ac075001907ee0fd8ac68c9310d421886488c4324bc49e832f0f8117862f0862102f218da2f0c1850bc11ca624a87289107004c4d480548f6f00ac00a805280cb01a4032863a8f2b005458847918896118a3c6c7950f6e1e440d681b90f191ede3ca81bb03621e323c8c7910366220a3cac7950f6e06a40da878c8f6f233c0d587b68f2b227c44481af0f291e0e3c188c5035a06e43d048c58f2606cc4434783915e1f0c0d588d8814f215c05387828f5f1ebc45f88c503761e6a3d7cc1b0f5e06c43d44c1b836606bc4724b9b973617dc0bf85e8983310cc33b4c178056031a355c0770d551f563ea81c31121305616282e293ff11744ff85e3030a17da5fec0090002041a5fbc50917ed25f6361897d05c50a2e16582b50a920a2a0e5c1bd03952f2e4d78152970b037c2c28bfc9387044c0cd82508dbf28543ec816a848b09144e14445888a1b7a0d3c033034d125e0118193092e0dda2cbc0ab0f5502460128bcb0121155e0018001012108e616585170aae165c11c4b6d83de0162249c4930a25168e22380eb182911a62d182fa82cb0454012815080cf019c234816487c72bbc5b68a1500461f641f148538312214a177cb8505dd0bb616782ec851713740de828a982b01e40b64bf38b36259c5f9469989961a62609c4970999))) (q (q (ReplayFast.packedGroup 6 0x136c60d4a55831a2bbc52a4c218ada2c72180c30117452f662888bd89827144435d4c118a46146c2434c07822601e2601cbf316bd01e603880790019300617e83b318820de20fdc0ed03f62ddc3a68115008205325f4c10f02261d325e8c56b0ebd2f162b684fc860f26bc006830707b92c3e2d18b0e978706542174bb986320c6c23d8001061d258e0bb8962976f145c43c4bb5876e29b25d2c44108e1202e21f880a936710fc4d94b998ad611ca5c3c03b04ce0502362c40b0af22e921ebc36707ae1b124e6c03113992df6070874c96bf0ac416f4ac582462b125acc1bf00c12cf659e87b50356227259ec1a9035e1e4a59ac01f1805261e14b8986964b12e433a4b238ace1cea2e9cb4b073e174a58ac0af17712c3e21f8471083e1ae403b8b3d12e125be166896e95f7110450e4af597322bd446e81ab0f952bd60dc81ad0f491eee15f86aa8f331e6446988a303561eea46fc1a911bd247e48f88d3035a228a56fc8db116e06ac3e44a31859a28c256ec3b114012b5e14182de952f04d43c34a5595d6007c1f0455d933e2a5a123cb3514aa1572121c24704860aaa0d1c00d037e2b240d14ab1867e014a53fc541178a151a3d1c3b10f45048e0028001024529861e6899d0ba11b4e4c786d285e70bcc4564a2b809a05420b4c1691455141613785048ba305e42e848bf887a22fa3e6c2750f9908fe009823e8edb00143b64731859e1cc252ec43d16291ade13786b68cc700c433146c18ace1b02529c34314c11bde00786f68dd3003c37446f5895e2fa2285c2d50de9141616a850a840308042824a3f85a615a40f346e3878e0f7207ac0f515d61b8a37ec6fd08c5282e0ff810f141528c61d78c38887709d46004163856610ec0b14a2196fa11ba4f6c56703cd274605f847692e30ed43bf49698b9610f458749638566294c5e148bf88ae11ba447c44f0aa91ea644787a9035622fa092c1250f6a04e43ba4125824a04dc40d48fd84e60472472c8e5026204dc40348e58eea04ac3bd4889827a04c441c484b876e28023bfc43f164919b6425877f10aa06ac42740a58cda0292419c43d16c516de21e83c30b6e25a2415c43d08dd202e1d8846e900b20cc45347cd822e2902367c2b702ee1b3a3cec33f07fd1e1622d8c108ef30ec423b424b851a092a1c7c395071d08b60fc826d04591dce2b3875e8ee3112c382476d80160024444476384f6053a2b0c4590ad60b4c2b0457f87be2ed41ed42e1828215fc170475f88822d623adc459012d1d6602580450019016e02d801915f51cde240826f03f2120c23d86f48d831484360472780620c6a382c43108c51bee22b8a6e8de7115c1e1872688eb10fc1da84748dd725c45854075821e044c03a46cb863a12041b046c988b6147c2ae4387870e1ffc1c28936870f0e0c1c387fa8d2302d4588464184de272a104c017061906561048195041f003c37981b70e3d082e584840084131d443af8715041614c40ca853704121c4438f81a90e09082600782a3052a08ac215829d083212943668b73179212f4127848f147e0dfc1048755041b132c348420b8d42065400786f3036a1c7a104c00f04121bac37d820d0d910826104820b041e1b2a313c4a516e506560ca87590ea1086e10d86748393067427341958e2a1c440d6875f039214cc3ac86750842109c38286270c82065439b46278052189c05f8147157a1d6c62441c98ebe1c5421084190a9607220caca4f0329072617481c88eb710842138a5b032b100c0ca47598a7a1d7a028c013004e050c0284757838612f203ac06f00e91d360398a7e8e971d2c4158785025a202a3a5c8050ee604ac3bc4747800a28822a9c3eb10d515461578b4287db2d7c2ee423588a615241e0843108be16e44b385b10aa615441f6828704691d0e1d78c208e830abc13282e08e7b0eac35186e08e7711642ae473389b6256238dc2cf0e351cc613589ca8e5f113c370472d859a30e2395c0d702c51c9615c88808e3709ac56b470f92c61c3c0d4879c85df0bbc02c46ef889e1bba38cc4cb0ddd1c4600786f28e1f22fc0d688e48e1716d44f546ed85961bb2175c2bd05d51c1e09d88068dff0b4c2b48b7e8af7220406d857a8dfb27b417046e38a221bf236dc189111d1aee15d86ba8d7f111c5c346b783f20b5c35b46bd809a054a35dc1f904d608b235ac99d08151ace13182808d630b5c57a46a393c2117a34ec3eb107119b604f80a10ed902963b880a50f99194e22b83fe8c37144c2a343bd877a23aa2b7c457080113f6220847287170e2c47d441185760bc2204c0110ec50ef647e83eb10690e2623d8a3086ef267422f42f391e206dc4704293867e2a4211dc26f13a10726238856e801f2bac11d800f180e07241c883770a9e152c149873d09e20bca11dc1c9001e08ec39d83bd09ea1cf211dc23b0ea20e241de854f0c361d921dec1c907220ddc149438989e6072211dc75109ea07260078747071208ec1de873b03921a8a1decc0715fe1a7211dc389001e0ef439d823b0a7a1d0a11dc00f0476275c38d84a5035e1bfa1dec389189508fe013823e87130e24007873687130ef43368756839307241a1867485e72edc3a042938a9e304a007c00f05e60a4c38f875b037606c43508705005212bc558854f0a96139c3ab838b0d7e075438a42f3801e1d6c299875e846b) (ReplayFast.packedGroup 6 0x302a3d2c2fd13e60d6c1bd8be315891e5e0028001024d17962f28797036e06a446e4797917206c444545e5923a22840d688d0835f2d2c0d781b103761e920d7c8dd035e1f2a2e6c5cd0bca06d40db87ca8bcb1ee40dc891c8b9b228445c81bb0f2d00b601685cd0bc92d2e48e87b90366234259ecc330f812cbe010830e948b00d408f4941948a28e4289460f8006183a3ffc049008600321c2c9370ffe0e144a0412382462842593c00101fd1d2623d898f0e910c96192867492f700cc0a845db92f60b7a0a5cbe10295072e2ed81ca898b131418e424b851e092a072c1ff01ca2cba58ecba3006a0d4251ac27514692c5652b81e8959b0f0c2bf49938382264a552c04d0766030a531c259180525f64ee85428b0b10dc06f8584912f062444b4469858e11a243fc27517d20542424ca3b01de2fa40a7456585ae15923a6c04100191cfe0fc8bec8e6f1f6455d815281c7038c078800c8e5f115c5e2461f8112187a391c43d07bd071606b81c48df30a440df873e8a2f145c18c45dd857e1bc4073874d02e108ce18e8233182d145e39384c5895228a40f1440d86ae128c1a8438d8ace2e5a144c51f164509ae13585690a420a242af8a71098a0e32143cc1f17e2047a054c44f0596145c143840d01510fb61f686e08b33046c33b428785f60434143454985762c72255c2d30a422c741398a6287e3043432f411b823606141f485dd02350fa62268aa4871b2f7c27484ab0e61046e1c6866f0b0e046c33f82ed09a60af42658569163a0484332810d10910e36337811b09a615a4265887e85db05e432142898ad20bb20e2c2af0312071414482108237046c342413f821a04fa1acc10d0be90a1e28b83f0831700cc08f411b874a046c227843308be16e42dd89670b5e15241ac84db13162d2c1c683e9050e166208dc5870cfd046629382d502ae0afc137873703f22f04566811b145a121c08c8505165a062c006822b037e2c52130cc45079904fe01d8261027d161e0348676850b132c158897d050a161a034c0690c5103e60c4889480d303e403486f9147e27fa37cc0f908ba1be41d383bb09a6132c43746f9873603e422e83bb0df101a607c80690d8b060c3004069874a03e4391860300d21b12391c433099630da37cc4d30c2a21ba36ac2d50e451b0e03585e88cf30e94226845e81f319e407c81850da919e62e2857501f217760c286f881f3177433740e981f203a4327c08b011a00322eec5dd03d6134c26588f88bbb193c51f85ac83970b240e545ad8b5a19e42ee86508cf316b433c41cb8332072a2eec44f0e5e17742da8c1916b916b632a8685089e16b22c3c6c300d6161a4ceca5f08091e864ce87248bd701a403585ea8dab113436a465789b6195a28cc7a10c05069e28c81a6958b110c6004a17828e2b122dbc4570b6d04960928a16962b08845c34a9784ee311a3d1c2fd0f45247e0998a968e8306143a048a38576228a012c02516291cde16a87368dd710f4375464f873619dc327891f0c5210cc17389f78b8a15d437c464f8c9e247c334844d086611942df857309be132c27c491f8cde0614314491b856227da287cbc10a1e121a201c53308051bb626d86ec91e310ec5a348c1918206b447848cb826a20fa203c413080d230e20a8413080122ee00b801307b92156013802b164d1ece44888c3035a23da3d0c0890cad1e7e47188f70362230a0d5c8ad0f3e1ecc0d588ca8f3f06d43cf47578eae1e840da81af110d1d5e59e88cc8a47148c3ab484f909e06c45d6484f909e06a442a488d923e22ec0d881b71119237e45688df036e235e0d488d691bf24340d688ca8f4f1e9c48d48bb91be22ea62acadb07fd285e50b878698a7104c20f837e95a3150c520c47f147b120c25e49d595a2101243bcb1707fd186e407887707a221a227fc4ff0c351e8659e87a0934f0d541a881c306251fc620a8acb0fe20ffa08dc19b0236290228cc9d5094a299451e41a7934e14c425281a70809118606e851908c131461a7801706a925261e183ff006a289a4a3c2c70586199a377c3af0ddd182e20183ff022a297a2f7c017150913be4a384ef129116960ac85a48bcf008408345718ae217bc2f380d90c15181e131825d0c0d313e2898542989b11ec1894c4986a20d545d7c4bb06252cde261805f80be0d82552c5a10b6a1b52102c205090606923e6cc3114521f3237ec2c30df911165528444959710545654aa5966e2a92594cb2918911d061638740972314fc10f8544970f003c5d74579897212ec24343c98792100a056c40b0af202b2365c6cb085d278608a89e08dfb113412f86fc8d5b0f0c22186ac93c3044400645ad886616b24efc11101c2053a2d9c00d0eb22e422d6c5b30e5d1636227872f075627844f5410580120004082451993be2e1a207c3b105fa0d421b2c5190e05071e15883af086601a42658c4d0daa103c1b285ad0aea16340e34c4d856216ec2e285890aea071e0e3828505c5071e03484cb038d073626f81cc959b09bc5664c4b895e14aa53cc47f14f129fe21f846b07622f0a34cc54114fe1a642a34c4980460dfa623c0ed029d30b606a800c966310fc1d88b30895b0d3c256871c91a72b9c4f48a6691470b4c2b48b6e833f234c0cf88a28e371c6c61687309883099461cc2c71805306e158857693e30b144f84aef8736)) (q (ReplayFast.packedGroup 6 0x196c2dd85bf0b8a132c2c485930b5615cc2ba84f909b209ac332856508260e4c03181bd02d909ae1618bee84b3021c33b423b84ea212211cc2b10d0a196c1638b42845b062432d4225810e1a141cd8b8f0ced021e043866e82fb01c40be4087844a021c30080690cb6098c3a142258cde021c0e6c1870c01021e337817f0d721aac14882ad0d7e038406b85a300ee0894043864f0cf61954226839b058a07343858590844b08941c880690cb619ec22689eb0312098c2dd85c50b2615d456b8210844b2a2c3a680c283e3137c32b417f82fe19ba072c10f01c905fe0bf81838736102c0c1819e838b098c36d41bd84c607120cfc0690cb5060e2e285750d6505f613a89c305aa1ee4006416b89b613ea08dc25b0332067a076c25b047102b6157825908d102ae12c82c316bd01a60568069086a10c421980ed02fa02ac36c87bb0c4a060c2fd40ab815a03b422e85e102360aec0b580aa82fb166430e86d90c5d03b60f88069815a01a407689ff01da03ec05680ed08ba01a446e40ed82fa06f45bb807300da03b415f827b04d6308a10bc3a50ced06f605680690379020e3cb8507137a020a0dec17f0cdd05f603480ad0c02061c337414b919e0ba43ab406980d2046c15d814b02d709e45bc414b80d223c4056406980d22acc33b816b12ca052c32a86650592228c2c3416b80d22acc33b897308261054076816b04ee0aec30083a711461a1422784cb0dde1954168822d04762eec33281530ec60a7c1658a250aba30242e44069914609dc0be896501ea195403486430d0a163422581bd05720b3446886e109ba19d44b786770bae1af402683b3010e160c06b8b9482fb05f4056c0ad015207c660c8ab3117102b610b80ad0caa07c40344217815a1954451872c815b02a407a80ac8217199434282fb0cfd02b6054810b045a02b44da822505cd02b605480ad12ca19ba056c0ad0152042c4da822d042e19fc22582250ee227c423242258b8a15d417182c30cc9085e054810b01da08b405689b5044a0e6c5ae85a10b6a11942278684815b02a408580ed04f6054c01c80ad042d09ae02089b917c108b607682bf02ae07e416a8725045908ee13d80ed02d62acc5f88c1f0e7e049c54b414b84da052a0fdc5790a85042e32186b50c9202a4300867b12ca19bc142867706ba2bbc342844d07360b9c13d81fb170e16e416180d70b62199411281f90d6e0b5c44c867f021600341e083ef008e0c5c33a83b30601089613d8bc10a3e26fc27284e30e06143c5f38542842f02a455984d30c2a21ca056c0a901da19bc559816b0cee018c1d380ac8317267c0d284a506a904fe4cf8b1f034904661128216815302a407dc5990c5102a631480a901f622d407386d9136a19bc1588119089a27bc16382c30d0a199435b818b0d61046613581190dfa199207dc62901522d942c5826b0c020ebc07d867f0896102c2dc85bd0b6215f411d813f0cc908ee33f82d104f20afc0ab81f909c228b433d85050d761b543b6871b037e003428a897916a103ee5b28601075e09ac51f811901f61a143768664815318a4054823b0cfe190c33789f70ba108ee45c86430d5a1a1411d87a08d5b02a433788b915dd02a645186290152222c34088b90cfe190c3c886ad0b76304c2c1872a8153222c054867e8d5b1c14356488b8d0a113c44547058b0616ec382867a91172dd444580d707362e1e45c84650b76190c2c18c2696eb22e43d0864296bb251c171435d837e022c1ae806f00c12d2e4cf8b73163f12bc2024ac588ce139a36ac1f90daa003c115488f865a24ca392ca2d0a091c1e625854485db20fc1f5892e823709ac31482ed023616645b288f08237061422e89ff11ba046c334461f88fe11ec295426b84d618a22f1c61f0bc50fb6383877a84d70fb432a872504d6223c27088b90e59223e13589b50e5909ae15d854b04d51c961f68069114602a633280a90d091ab632187250cf50fb6034865507da22e40f843ed83e21b644da41f18f2217142ba8c150cdd01a633f81f10caa0fb41b18069147e161c16482cd0876199a2c3c8d10d090fb60f886550b0e0fb433b41cb859a072c447458d8d0a163433d43ed956628fc3568649089a0fb4342417d8c0205f43214a31808e1d324fdc05b02a11ad635a8642873b0e74300458783e219542c389fb16ca27cc51f80fb0e5927ee51f88f101f61804518868481f726d407d88b893e70bb431447a185ce1e8433d439d873a190a478c6c50c5122e621a86428f0b031458f80c883f70ac44f741f18cfe195433787850b0e07c40fd88b882ff05fc32141f198320e6c22e81f10776134c4f988f3030e18523c2c9fb0f0a1eec0bf845d11ba09ec478843b0c6a09740cc88cc93f72b1435689fa958b2b145a5872d87361cb43424b4b886a26d436c8642958b08ec4fdc9b513e72ef460a49b5886219ea3c2c9ff15662e6a11dc45b0a3e1e145ec83c3111625241ff89b5138a08ea45cc8b90c8527c61d785fa84d71adc60286b104d6108c121414b83f20afc0768b7717d2052a48ec0e302a51cae15c872a91bb1eec2f047af8e1e2aec3d744fb896e13ea35ac3af0d6a2e7a468c44f09ba132c5ba48b9856605fc21a844d073627c2450c51d13f5222e2888bd28887006400980c0860f110c18347cb808e052461642d785ae148413a87b9821e) (q (ReplayFast.packedGroup 6 0x19bc085c02f0cfe02a422b8773021626cc3e689470d0a196c5318664821702a43b98677171a1a1207dcb3d01f624f4199892681f70cdc56340f9803e19ca017c02f00e32e24054402f805e196a034c317127100be0548069170602a401787730d0a01c433740ad8b36259c0854071815a1992017c0a9088209d401784fd08ee107403880ef01f628ec1ee815317e22af2038c0a9005e13f420f8275088201a403885a30ef207d40bc8b1102a6054402d8699152612141bf4071815209d4220829f02aa03e2017c069015203b42298071147605bc15680fb08821be416a8a5503ea00bc26c80f9058e15542ef8575168503e60fa80f880e302a413a844100d20f9c0ab814b0b4601c40fa817913ce2c440a981510226016c4e08b3f032a06320bcc2750ee6060c0be818505222c12038c0a90296168c0768275088226cc1d88179083e125c03889a31626281c0fa84db112d052e0548773088201a40a583b909a61be414f81f502fa155c5018b11014e066a0bec27505aa060c0ef81e51322263c54085130a8609240a7815101d6014a0a5c0ed08a602a413a806905aa1dcc22083e702ae1be40e68a67160a03ac070828f052a052c44c829f03ea07244e0819f02fa029c0a1824f0a2a03e416381c5169d03e626981bd01f105f6235842f0a060f3c2808543096a19bc163817c840b147410041c985aa01840ef81e5098607220e6c0a9088201a437c80ed08a60b540fa802f09b219bc1638555038b177c2ba8550837b132c349419f89a6066e30a81f501f106362358a7f13ea140c56883ce830b168c03c805301c2054a0c1c2d5033628dc44c41798b4626cc0a5841d01c209620b9c2ab15f208144c8898682ab07d40e2406980d202a45c4864b02aa11540548773171201a432e415581522e2403485f281f703bc533827501ca301c0a740698caa01a411280ed08a613742aa85df0aea0732076c0a90ee61a12034c65500d219bc05482bd09ba15b413880ed0cc902a600f868280d301a437f868480d3007c34a87730d2d007e034818300d20b24034801f058a081a00fc069003e05ca034c0690cb603ec22780a9086a118c2dd8583079a0b0a054c0a90c8503ee07d843504c205e207dc0a901f61912054c155058602a432d415582aa0b0c0c28bf30e8105560cf8185075e102c2dc896702aa06343378273058606f405483e3045a099c426418d833e061416183af089e063433d419f8cde0b14300418581f61a120bcc0fb003e18aa07dc0fb02f2060e0c282c282f3060c07d4173847218b207dc66f033e0b0c0b980fb16ca05e43214173833e05cc103c6c5058505ce1618207059a0af40de84470ad205cc42942cd858628fc33f8a610c8505e621a817904c10b2e1d987a48593007c4f942c596ca03ea161c01f0c510ad610282aa82e728543ec8172855f02243f9429f942a1f640b641f7856a06240fb825b0b090a2e181871c850b2a4418d826b8062030212cc10f153d08e60c2866e81f7007c07d423589fe28f428942178ab2182a108c51f0c161b220e6c2af169903b60fb80ec8397239440741c7856e2e12054c129015106f6094859883770dac1eb418d886211820c3c4130fe105f626d85d282370ed45874087816a2e4a00fc087003e1b5c08d839c82971d644b6800c8237067c08d808704fa15a40348737031222da08dc11b010e07ac034808704fa1cdc0cf81891121046e043801f0dae067c34288b900d209f439b827d02360c8c0268151031230f40a5889d0f2629940dd8b25115d046e08d8654803f19ec043801f030e180437f868502fa115432a417d803e061c0c68087033e18041d782bd00d21b7c11688ad04fa227412d8665037a111c2d1899b05ca01c40be80e10b6619fa0dec4d30cee132c458417d8dfe1a1422e83bb046a168c4cd851502f9063600f81870cea18041d6801f010e01a422e82bd0dbe08b45ff4187803e0e720bfc7d511f105ae483891707a2206a055c9fb02a5007e043801f147e021c0558b6502fe16b20aacb690cc902ae0cf801f010e05ac21d8685015619940aa828b0ca902ae31880ab0c6905ae13e82d103d62de41478bc70cca096c471411b889e1cf433a401f8236007c04386ff0d0205ac0bfc2bd04fa2de208dc069003e196c08d844b0cfd046e321843306c6085c08d867a82d70d8c34282170e32195208dc377086d007e043801f16ca19da00fc08704fa046c167801f0a4215a42af8b21095609c4089828f0baa093200fc11b010e09f4034816b0cea1af40268151021e041c13e86bd003e0084026867707660d44528814b15bd05ae34086490d0a0eac22f85bf0ae605aa08dc08704fa01a40bf865b0cea061c2b48b2103d61994116811b0ca9061e324868107561a8c085417f84fa1af40268bfd02a2032c09340ab89ba072a043c66f010e09640bf80ab010e07320bfc0690be6061c0e340ab87d21aca043c0690cb6021c02680ab029a054406b825704ea0ac4332822d058607dc2ed82108157096403481bd0156196a043c06902fe021c0de82590cb619d411c8001088a0c340c6867b05f208b44524239837a0964219806904d619e42e2857504c6246c32a82390a3e26744df426b84b206f4055c433022e19e42e2857501561992112c2c50ca906f633f817f00d208942258259010e30641d282b108be) (ReplayFast.packedGroup 6 0x3fe3df813d12110276065811d0a4e282204ac095047e027407f8353010e0ec435340ff8ada032c4ee80350a8a09f447e409d8ada151c13e827304f203fc04e409595ba02542b68535049a0aec177424d8a6a26dc11f8b350247134c17c40ff8e5e0bec0904095812a09f413982790a76027439780fe813b040c091843d1599025656e856d089e0b445b380810a822ba411f809514fa134c04e861500ca1f4204ec2d116f6027204ac56d089e0b445b380ff049a021456e856d089e0b445b380ff049a040c26984110a82115c57480010aae288c04a850505b61754214841b085a170a126c8bf06821bea04ac4b90976025460689cb049a15e408183d50542261c2618aa881ff1d1c07f444f8ada2db21e6c457079903fe065812105f61c6c07f4399873219d21f6c8f5089e0fb222ac4791439113e47a84f309ea241201bc4b1006e115c190432b93fa0cac2fb43f586362c0c0a889f8858b054c092862881a71d2c22782c4819f033c069814c87d327e41f4414d829a0fa212ac429084a0fcc1fa825488a700140048054888b111442d445191961f0204cc00b00120262055c0ab019103ee07d83570ce90e8e1d18674889f04bc09a8774889b217442d84f510ad0c5e18b867488970d044eb403f807e19d21aac61f132d021e1aa80870ce9111e01a8aac888b215c279885e8877149c0fc85450e62165c546407d80fa303a21bc4590ad611d221ac415185510ce22b8a2080cb019436185f887d3072c31442b586b217f2130c41f08e503e613082b513a608f40198a4f0316021c07c83b388ae0e842ae432b82ee17a215ac261047a0ad42ae832388ae02a215ac23d0066051c069811c84c329444e982b506aa098433a42d985b22d4a15ac23d028e0482130c9d3047a0c8c50b808683c3013c02b802b069d02be1db80ae833f0ad40f440df80820982043c62107660cac3df405983d6016416882f105220fa431480870e9228fc09081cb01be2e4a043c19f03d60b44208818f0c52212c02c82f105220fa423b80870396048422b8b0d082a15740f08a810f05016616881eb05e20a442088059134a0fa4081843d16d6212c28b8b6308ee0ed43a48b2f175614ec0438431935219d2205c1310eed037e06f80b503950fbe0ef899303c50eee04a875c815f0eec02680af018d0fb648084f112050fa613981eb00b20f8e2b680a887af239c44a81b712010f46095881e879f238442b813910290e3e1c784ef09e213cc4ae43cd94b211ca1e0c83d121204d43df43bb809a0edc06443af875e025a195c32b0f850ece19b888e875f28e41d6c089148d0eae31d81770cd107ce0f983950c750ea649b8a43129d0e9e1d381f110e90e9e0f883a5922a04cc42243a1882a2b0a1cec9190d3a2422096c8310f1604b440841cb91ca072a1cdc863123e20ba0e5c1cb0f0e04b44174393938a2b6c004800102a2053413d8106871f25844af84f512950dde20b8a9c86e32b2c50e436b887e2fd45a24365971218a2167c441005e0b3a181c45917310bee15e8c20846b018451841d5876a26120c6c27b123902be05780aa82d32dcc4bd81a4813b0634168809b0ada2e045bf8a010e6e0bec0eb81d50606027421f8779161a11cc11a836502d212bc5df436594f20b245448706846b1074148828f113206740b4848506e20394545830682d30a4456c8bf7046a12642468c530a8a05a44db814e813b075404d808109a6027415680a506d60d94490436b9006027c3f14365836e22f2052c85110ca06dc43e409d813602042698239055a02943e887e9013a1e2a181ca010ada15042a389b7077e054217dc73705a22e04148828f140215b45bf818d01360bec21f8779161a11cc34c841d06ca07a42ab83030d220b24544878c86cb26444c78a810a2615143c6858f1176226402943038aae28345808a9318a50bee2b684d3111a08e417cc2ad1875063616882f50ad62bdc0eb818d16c609f40e1843f0e6e134c173c2ad0bc90b8e29883a0848b056450582450f710b6e16882bb03f21c9411540678752019a16bc02f0e5e19fa167cb0d0bf90b363d1841f14310b2623d8bdc858b0fb441c42c393762b12157c4cb0d350ab6265867684cf0a8c007822884c7007c13f4261828e1f2a127c93d12660c944934239869a2f52116c34b002e0c42112c45908f211c2103c89d122206b60d688cc83e718a40bb83950cd1079e301864502f619c20e6c66f02ee190a0e4c44112e6052a0e2c52913b5068622b89b283332abc0f240958a9a153c24340898ace1d7c04486c1097212ec0cf81a116622ed40cf86c109a607bc30a80950bea06644634095810207bc30285eb0fad022625d819f0caa022436084b90976067c0d0809b012a07bc15740898976067c360864d038a2cc425a86c101120b4c32f40898d82159c0f3867f08a2198404484df073e0e3c2d785c7099613da0e2c4bb033e159c04d82db03e623fa0cfc567031a066e16c8af6831b0d942b1418388821bc206fc56b08ed007e00f868300d306145b1843f0cee01a40c2856716c610f421f8477076e060c33d86750cfe196c17c831701be248c4f4882080d306145b1843d0ace11dc1db81830c7e01a431c41858d0a0b1c32d82631805060e581831b15222ff40a6417d95aa19d20bcc031155905be2a9887882ab28d41a18c308297))))) (q (q (q (ReplayFast.packedGroup 6 0x6be22b899f0aba15ba0c7c31b0e4e063a0d5c0330c5201ac13d82630cdd064623d8321149a063a09fc2ad022904663e28929066a253208ac9e900d31f144948327126900ce0548629006601a41db804d14561af415083b3047e048a034c0690152115c03581ed022a287c23b83a108fe0464298839307fd046616289e901f50456054845700d607b405f8151058a04540c8816903a6267c09f81cf0aba120c23d86f3094a150c21384290232144a0c8c0bf058a134c0c8823f05f1064605f84d3035d020e4e3853107fd01a6054845700d607b427e8afb13be0edc05f80bd016e05441628b05022a03ac1468291001a0e34212835f0aba085c0f440338c5202a403480bd017211dc0a882c5010611041b2829f16fa00d401980870a6e064425d82da832302e405e8333035501a631480a900d607b40c880b3017e01340208a6d07420ddc5ac8a31090a0d542448a91045e01a431384d3055a093c0db8912845f03845334069815202fc536835508ee134c24b84ab00d208bc29b82e6895701ac337435595762bfc1aa8afc892f013403581ed016602a405f837716b20104441801f0cdd0646314806b015207b40a882c50f2e032c093864f0066030c1db84ab0ace12c425b819115062afc24b8069184a2c520c8c5430c3e06443c644b7858a14dc574878c89630d940778b05051a0a440f48a81131e264459c8c4e895702a431481510f2e01ac0f682c50196193c06183b7058a1a6457481510196049c0198798892f134c0de8c3a890b08244d78396835f0ab40d7447f81520ddc05980b9009a011c5ac89e10415085e0ec82170c161bd4273440b82a20b1407d80cb0bcd0eb60bb826907590d8623e830506c104b605484d3055a04b405c8a6700d607320dec06b037904b6096840b026e04ac3be440b8816202206ec67b01b60374319447992a60a5c4a24469925a251419887c888cb045c2938aca87a70d9c1e944638f5a0c9c474446191ee23a418088ea84330a3410c445f88ae30d2176c2ed1285117640087e707d61fea09fc9b7027d116e29e8086886f1fe43fd83010ff90ebe0a48b4886d31f7c3ed83010fb90b4e017867e80bb0174169407b837e01ea1b1c3170f7d0b4e1b4836083ef2fe454341eb95221c9c063418f8a0e030a035c06b015207ac21680bf076a134c15681f70eb6025c1d78a3905a61b044518595031e2bd20fbc56d09be2582035c0a903d60d8c03584370d8220cc45186470d161a2434681f70d0d01ae1b181eb00d61a3a1b1c0a90ada0af422e8b0480d707ac31881eb015201ac50083b50ca101ae054856d06c6132c035845b08bb02f423b445b89a607ac26d80970fc910b650080a887bb115c21e8473078613341ee84990a7214b4162879d085911464a4831c83c3078407d444b95d62a9c00d89a0885b0c3c54988bb05891046220802f161a19fa1d6c03f0af509de15d827705dd0dc65d78ba285cb2bac1a742cf85aa190215bc40506860dc20a4c27d028f0adc17280a9028e09d4167801702920c34188843f08fe11ec5b18a49075a14ac228414985ca02a40a381490b6e2a4433f811d0a66112a167c0a90292104417282cf0152052443d85390ace186c31e866b168219f215bc0a905ca21ec2b3814701520b3c1728275085a013433f8039056e095c056c0ad05010ade13d82750bee18dc32c865f056e019c3348779166214cc5db867088a7056c0ac875888a3047433f444f90e221ac1808868889714bc375442d885a115c1d6840306860e82216c45708ee11cc1a18b18882f115c55e833f082d104621e8410882f0e8420043ad88ae0eb2208c3dd07c2107429c8472872f005c1ea830c85cb0e5c16782e50c8605ec30042e58c220b9431b43d5887a14321cbc0a9059e09ec1cb80690cdd0e5e044804d0152051c10583d5009a010405f80b5098a0e5a1eac0a908ae051c1d6c401082a2d84586420b88ae0e84105837084c3105c130439783e207b404b88fa871b193c5ac436b866e05ba172c17b0cdd0b3e054814702920724533801101be00bc1b582cf0cfe06845f58b6081bf052422082e5051e299c05d806d0742037a1b5c0a90292299c00881c9028e00bc5f882cf0cfe014c5b0834315f50ce619c8674866f12dc33a4335866a19d201ec03d0ce90cce1cb867486630ccc33a432f866219d2196c32f0ce90ca61968674864f0ca433a4301864e19d214bc3370ce905be0b7893285130ed41b540959096025202cc56d00b1099e251844a8393026c0e4414b8136052a123c29504cd08b6247822c838b116c0e2423180020c02114c44114ce004c2e7400980122c9a10ec45317f504063a38a10811302a41c682890ace022428f8b6b161a29b41e68acb006a271c4a0853e8133183c04c810081130224054421188a2242a0c3ca2707863152044c45b0a3e159c360821d17220224114846f086a08440c342298a3e159c10e8b9101120f5462183b8843b28fc1c681ed13da0a3414b838d0d82159c22d821d046208a429d82470f6508764f6828d052e0a242b3851f043a2cb41d68544843b159c10e853f01122bca1eac2890ace147c58683cd176a25dc56543c982f6190a16dc3b70742013457d8a1b01d60c4c58e42a1876e01340a886bd010e0d5c353897c849b146c1e4423f8922278a0b7c84107d6254208ec16f105d) (ReplayFast.packedGroup 6 0x28e2004c01f001219fa00fc01f025201ac05480a5016610fc220846d09a60ab405c80bd83e624fa05cc86f015210fc1ca8676816702a422b8b45055a02a422b8471017a02cc0b68a7b017e0edc5a284d3014a007c09480b9129a14c40c38105138e045205cc0a908ae11c41db8336816f11ec1b08007063902ce0548457168a134c04484ab016621cc60d82ae8167007c03583ab055a05dc5c586448163209c0c340ad89960eaa052c0a908ae11d4046c4d3055a255a045c745052e1d3a03ac4410bb9018e01a8a09024900ce41e883f06521dea004c06b001200cc031866f0cb603b4620801e80c70f9c00f81290152018c32286c10042048431a810301ba0434403406380d618dc00f8c410c6501861998b56806701ac3378009015200cc36086430d0a1eec5c68676806700cc1f3801f0252048432186650f76097c08682ad09a620ea019c3e7054a09bc00f86430cca1eec08682ad006500261f3801f001212ac0bb806101b619ec010807504ae09bc0564061803e05dc15c826900c219ec39a888080c3007c134817705720084140859d0b06058c0b086770d0a018c16582c700c101d600f80d701b619ec2888a688067134c4214009801219ec21c801f095605dc32d82650d9e0a0c0c481c680130f9c00f806b004200cc00482b9007e19bc134807501b2196a03ac177028215f42cf82dd058e1a12030c03f05c10026054815d076e002423d84bb0515002605483b714aa0024284806117ee133c2bc807505fa0f64156806b03da007c09480a908ee14e42f280a5033a0484096407581520edc2068aed13a22944166853905cd018605483b70902018417e871d0a6e11da030c06b03da070405484d300e9002603580a9076e07b403082fd0012134c0e0807586ee131a030c0a9076e25a2004c0a9076e133c3808a5500d607b4010801f02520024243857900ea14940ce853f09660a4c03040758af20ab452a827f03f6312c2f2400981520edc38082ad14aa007c094806b090622841e2827f02421c8c0048321034a01d418f85e480eb25541088383078100ce0108991131e02a40ae8033076e01ac0f681d703a207640ed8a55087a0f9c00f847708e20ddc21084230582265415582cd00c202e4021804916b22ab400680cd01a207fc0968b39023901861568c3b0a7a2bd2019c06b03da075c52a802107ce29dc4c78a81006602fc3c140338152007c0948087017208741d08aab072e26544b84021906602a200fc6290152008400f836501ea00cc05483b506ee10fc05c804d008e0de459d877e806701ac01981ed01520ed4061835d011a0632019c0a900c612ac15881d5113e035c01981450c8a30e412b825d02a201d431a403381522d1422481d50b02160c4b3859d0066054403a894705be097459586668067095c136894705bd007e0548021087e0ed450e806b0066013411881ed003e1afc03b80e10c9e2a9200fc0a9087e0ed450e801e806702a421f83b5143a046c00fc01f0955008603580a90c5200cc078806101be022c1db80bf016e07b451a801f004206f40598a29016102ce2188a85039d02c658d8a7716062622010c001063610c401082750589022e054837701be0184035827503da0b0416a80b101d602cc045808d1796102a075c2d501862d640268a31032a0912058c0a9016202e4283840b010e054416289af0b960fec01b876681bf0184054806b160e03ac23b81ed05aa037c05c82750a6228d45388151058a1ee416084d3003e006408381bd0b961d4c21082430245037e03580eb03da018416a80a906ee11dc13a8531138629c43dc80f3018628d416280df0c9e00845d140f3816608d206fc0a908ee134c13a82d50a621ee40618a35058a2734327801f01e6037a075c061015201ac1db80bf016e209c0f682d50d8209d40c28a8102a229c40f48bc9058206f40ca875304850186054806b047601840898167160a299c117828f01d609d40f684d31132193c51a80c3076e273c09f416780c221fa089c061015208ec08983b701f6021c43f8afb0186299c52680eb1899044e054844102ae01ac46980fb086202f405b8a29160a07b4147828d05220a540f48a5f14ee001c22b825513c9018605480b3017202fc0238041160a08bc1bb800d05220182078c0330c5203c402080bf017202cc05483a106ee044c51880e304b1044e13681f900c22d6414c829117c2050c46440f18c5200cc13680a906ca054416284ed022e044c0b3818f14a203c404384d3055a0dc408a418f858a02a41db8b0309a604fa0b3c26d0152054408b84ed00d6059c1db86af160610c441382cf03d9059e13682c501e213b40358167010e07b416a89cb134e209a0b3c26d02a2044c16280f1022e13b40c78ba303220c4a0a2c167087219ea06fc1bd022900ce01980a90c5205140d583b7017a02a453384d3147627a406f8441042e14f45868ba1027d085e2698118835718a40548033028a037c1b2844108ee11c414f853d09a6021c01b82ad15e9051601986290356051405483b708ee0e8402684d3055a06bc29e835715d62bd20a2c1ab006602a4314806b028e051410b88270a7a0e4c1e642178152085c0a2c45707ba2dac1e181450805085e035814709a6085c08cc2ad0231085e035814709a60c34185800108f60c740e9c2ad039f253449a832d0f89)) (q (ReplayFast.packedGroup 6 0xc8c020835f002e05241b088a911360d940298029036222121b2c32300820d7c116836111520d2418e88ab11590d861b0832300820d7c0a4890886c308b4191804106be06dc499435f802e00ac55843578a460c0c4ea43558a621012003c003000e014a180c30112a50b6610682d90116000c365415b836a056c4c04353872a0e7c2fc432b87860b3a18ec23f036a134a0e9c53d03b1049e00481f4819f1e5c093830d019e0b62026c04709a6074a023c04d008e0bea181c48d03861502023c009008206f447f4041809a010414180470606271c529800914920e245ad4303863a0c0c023431d80120a0c02680471486292423d848109aa0fb2181c04d0082297a023c047009a0a0c18180bb0d22002447587f7063a007c1c5431d88c20db44e4817e8607013417dc009066623ba17cc8eb11de0c9447440fd81fa24944918bcd124d03f607e892f060224f207ec325065e24ca054c0fd0151042e08580a8803f007c05440cd819a02a217ac7ef015101ae03580a8835f06bc054407580ea02a2175c41701510b8620880a885bf30fc05442b7856e02a216ec44b01510b6e2b780a885b30f5405442d7872e02a2167caab01510b3622f80a885970c0c0544037806e02a204ac095015106860d080a8845308a4054420b841602a2163c9a101510b0e55380a885831c8c054426184c202a215cc80b01510ac61e680a8855f10d405442a995f602a2153c433015102be05780a880b3016405442a3905602a2150c2fb01510a765d280a885130a24054429788aa02a2146c3a10151089611280a885170ddc0544183830602a2141cb45015107260e480a8850313f4054427f964602a2138ca6d015109b64d980a884d71dfc054426992e202a2132c8bf0151098e4b480a884bf212c054425d8ac202a212cc6fb015109563ad80a8849f1de4054424b94ba02a2123cae5015109165c080a8847f2874054423b960a02a211cc999015108d658680a884672dac0544231961602a2117ca7d015108ae53380a8843b2a0c0544217943e02a2109c2f50151083e4d180a8841b10f405441fb88b202a20fcc3b7015107961da80a883bf0ec405441db8ace02a20ecc4770151075623980a883a311c405441cf88de02a20e3c46d015106f623580a88373110405441b5887e02a20d5c00910b1069647483350f5905e60bc80c6833b0b64054419b81520ed400480c9018e021c5a280fb0062115c1ba8aad07d905c61eb80f9118d0506054843f093e1fb423384e8825b02a421f849f0585035e05483b5001203241a582888197194c054401996c602a2007c0a908421064239842b0552109c53f806b076e003c00c87390196152c0a040cb81520a7421582a9084e108420c847300d60edc2a782a70a9a152c45981df0da6079200cc0a90832003c0b88421055210ac213847300d60edc53f854f054e153414e854b05461ce42698bf10196035c17580190c2a1bdc39081b7036a1d841a686a481af07d43c481e5131e142a065c54f0a9a07bc2bc870d0dd206dc38b400f801e032c0548421055210ac213841908e601ac0a4854f0a9a15e43a886a103721c42065c0a908420aa42158427083211cc035854d0a9e15e4107875080fb06dc402400f81521084154842b084e1064239806b076e003c151807d01960d0c06b82470456004c0968085080219fc2b6852d033504b600782a30a2208aa06cc64302ea185206bc0a908420aa42158427083211cc03580cb069201f41db800f05462fe4462821f07b61fd2065c6a10152108420c84730c521b9c388813d0e3e14f40dc875080fb02a4065842b0552109c210841908e629fc314806b076e01f42698755041a190c0ba80d90d8d01f621084190552109c03e810307f2019415686a8819702a421582a9084e108420c847314fe18a403583b70196035c09285390da20f7c2b840d78552108420c842702060fe430a8754819702a4210841908e615b421582a9084e01ac1db83430692035c368810317f60f6c065812d0a5a19fc0cdc1130239035e06b88930ae1064659980a8831f00ac556418d85da251429988de83130e641d185f8826b0d4c21840f3826a03ca0c3c40f015106162548177863a0024015826a82e7002447f41678f6214f40b1c8910f5206a40da879a82c30c5c41e415d8012128c11941458f5a0ca4475413f80022a8a04dc109003b002400b801c80770064054813f013600ec02b856d0f9103ce079877a803302a417d809b03de0b440548aa1133200642208bd1057a055c1f18b670ef213f45ed8c1f17e21be4210821302e5050604b84d3055a07c43b2413f8152026c16b403b8152026c01d82d70c5104d64448863026a20ba096c3cb0add048e1388a950495046e4c783ec8117022c34f40fd84e615b415d851103f2304c07e8547157e08aa08ac115047212e40b48c3a822b13fc2f285cd08f62dca085cb890215007600e80c882270cac3144107862e24e2019c3c10066084419480f3923e1ed2078c31711d503b64748bb911d503ae30080a91712038631481810cdd037e47185330779036e471813d0f59034649f8929064a24d200fc49f097a2a0454181c3003d03365488a4908f61152061c009019102fe494894d060224d205cc78710d20c9c43540b3924a1f04193892e814b118c475406b88da2f0a00fc73b0336) (q (ReplayFast.packedGroup 6 0x2d420e8a4b000614dc0ec40b580ba0074141831e81570f0c60e409b803a0174191809b0506082204dc003042d00760018009003a031a019c14511dd00864a287c9065224e200ec05d0006007406180b50042021c551809b051a0764004853d0a6e02ac525862900b600ca05ac20d036a2b9a02ec00300120be4001815d0006002402e88ee810704e4436406b8006074a034c9d30a6a14f4153405d801223dc19788e8809b06d44d688bb12d50086001800903a20c8c0f5400381da083402e81f90012000c0108315050a2c2402983230786289c45d82528043000c0f28021063e00241b68b5b004207e40f28003002e0c3c0bb80ec804307940fc84d3017e05cc0fc804d003e0082026c003008e02d407681f9001200a429b805508860f82010c0ed000605cc026853d008e18a405a800903c6008429b83e100bf1b741d3404d837a0f0c42a8082800701740fc80090182000c05280ed00ba07940fc800901760a14331848100be01a2001c04d0012000c247849516b5000e026800901da07940fc8b2f061e000c03584c104c230a429b8b5a80d700240fc81e5061e00043898b2f01da01a4162814d00d609d4067406b83ca07e459780ed00120c3c0008713000a01a408f814c809b017400480c101da07940fc8119166e007c0268629030a01ac597830f0e2601a43a381ca80d7079459b80ed041a07e4184898f1472193c0fd815900d5061608c81f9003e04d20bfc139104903b6076818502e603b40fc81e502fe0c2c00480a50a7a011c471862900eb011c0048859026604e441a8817004e004c50280750109061602e800914862b4c06040ed830a03b4004811916b5061607681f903ca05fc18580bf837e02fa0bfc185131e01740f2800909a62d6c248817e830b076c0b941778042263a08cc05d03f20612035c3c700d502ee02e81f902ed01a6191820d078601aa02ec1f9017601740348323037a04645d0817c80d301a40e3820d0372017405d81f903de05f44e28adb07260fa20f7c1c700ba02ec0fc87c912a60cd44964069817607e408c81d50a7a01a456d815101e618a2034c0bb01da01740fc8069037f0794156411981da07e402e80bb03ca0462076c1e509a501ae03581d480bb2b840fc81e515ce0024539847d00ba11ec05d88f705ee1eb4106832d0e261c5407688eb06460fcc228404d83ca07e402641a9801601b411441a591ee1eb419688ea827f1d1c3e940b7834a23da059c8710f0e0cb4435408b811604fc4e2408b81662ee40ca83c306460834045842f016e0c3c597800105b102ce4ec830b04120c3423d85ff010d019e05980670f7a0c943df4165801204440fa415f926e24ac19387c682b70ccc4364111822209f41f184a5093e00244bf8088822310b413e83e309420444252849f090200241dc815f036a054c0a8826106fe016c044411187c609f40888699022f2a4c0a941118012005c0a48b0115261a62085c1b50615038e26d81e6811300240f782ef05a2260a033c0b306520cc449140618c8619bc33b82b302f6019a020c053062a0c8c0da826d000e0f0c45d82df04b206540ad4007822e0f8c1918041000e042c337400780c2014c18a8117000e1014298844f0416022419180410a2a079c1c880d1866e2632030c117000e014c18a8323008204440b28061063a0a2c06882c301c5018619180410222045c0b2808903ce001c0298315077206a40df82150a6221dc26480610bed06fe08b8111064601041dc81a90112079c01387cd0442132458b8083037d08860308b550cbd085600381bf86460104029831503ea11820d4c143064601041d741118222009c0a1832300820aa411580790771045e1918041022e07620b2c053062a001c2278143001b14dc30d867a800f05240d48209036a0c8c11f8367032a169400b84eb06222cec1168041000e00340b280290112263c0df81f50f5d06fe5718c2514ae07a40f68b5a800f0c8c020800682b70c8c4f083f702b506a61048155836a0c8c08dc3e303a9045e11a81b50771014e14b8155022e014c08d81a9035f0c8c216828b063a0b0c1548041035b038c49f41a985160c74161832300820d4a08dc86d063a13d443940e38c2a0f2433740538646055408b829703b20a3402982e303520d3c0a480e3029e0ff42a1849b15f9038e0ec831d02860adc0718a2f085a07b41f640e382860adc0d48abb0646074420d8419063a076402080e3044208540df82ab05a2156c57e81f5023506a619181d108ca0a340d78149122206a4457405382aa045c1458297063a0b0c1468323029201043e68053035e00540d68a43031222b446b890c835b0764146832307fe14c4499415582920c8c013802b00520b6c20a81d502aa0d54499415586ca242208bc149022e012c00a87cd02aa22741b88909133e06b21b8c911148624220aac11700961f3400a8155133e290c0d8c1b1036e06a60d488d886c30f8c2a241b1910e06c44574155802a229c02587cd02aa189c0d488d482ab00541b08932822f0c8c020805306860d340aa89330292242408b83658362235208bc117029224245b9847b15fa0d860db88a682ab0c8c0208053069a0d0c0a4815506c224220aac32300820554029436191aa06c4499415582aa2d2a14bc32300820a5c10b885515790a5e00b8361093a091c14b4361845a) (ReplayFast.packedGroup 6 0x184022831b06320004564404582aa011202ac1b50235011605d80610f6e015402281f5016d014e029805680c30154514806115221e0a030c0bd00aa28a43d9405594522e8452184a3097a124405e8166808b169c0228a2915d61e0a028caf104d5012e0da823e808b00ac1af833f002e00c402a404186a2019a007c2bb04f210ea006c00d0722018400780410002012c077831b08c101060a48031008e2c04006839100c20144007c14900c223dc47181b715d62242006c14900c201042298045009623bc006800f00fa23dc038810f0f3e06dc12488910346150c1218223159d01c603081490f3e01c442c800d008201140188007025226dc3848781033a046447d407180fa05240238031000e08dc04f80710296047a04fc149008e08dc03088590082011401880070f3e2d1c0b48781038a038c47d407d8292238a020c07d00822a44078867e80fb23bc01883b880c300c4030867f008201f4477834d077101f6020803106a5018603083e7151e03c2030c34d11de01841a5833280c300c41a9807d006209b40fd806080fb0e44018818905f20104547405181f60d3c003831500a6051c528879e808f050c00640318006011c0a680fb015e09ec01180bb0012031c043803104ea062c3c7400d80a2012c02380890072076c006834d156e14c415b867f05da027c030c34d0516012c55b834b025a083c1c08386801b02240ed8051029201140238007025201f4030804103be19fc4d584ad001a0464066839f0c01033649e80cd15d60632066cb9d15d622b417981b703ae243a006c05100c20104023867f03be0034436406180fa05240238007019a01840dc82d300e2149c14f81f516961c3a030c08903b6011c01c800700c217a43378b410c31033603e8149008e00e406684af02d2149c04f40cd808e00e406680d1013f001c169809e81a302240288045008e00e41758353035e071c0688071053d0346003809e819b0524023800703ea1c3a03ec04700a20adc0a4814f0a862ba433f807d019a0d0c528835311bd03361a180cc80fb0e7403e816e80a3014418a805315210146023805107720104003867f011204a40ed80d1096a14c408e8119062e08741d440d1808e01441dc80410cfe0dac0a4814f0112076c0238051077201040e381bd0722065428a80d101ca1b941b3842f07a62dc2072c2f70772010416980070cfe0e4401c81e7062e262c2ec85a9066e0ce2068c51503b60b4c003844f01a2079a028c08902520394298805101f9039610581370cfd0226003817305c200e40ec808903be027e0308600811302245488097820e19fa044c053046a0c544614007800e10b203dc1b503a1001e0038115008e0b4c03d81df00ca0204269811680f704440df815300f6263c00381151522011c4bf8089012e07c41f181451275025e08a8111029212641f185468113054c4c78007022a2a440888151008e0b4c0a48bcf013e005c1828ae309322af409d8a9517fa261c54c407b81ca001c08a81111522011c0a98151045e0b4c044897f013e10dc00886cd02ee129c04b82d100f607a2044c115008e08bc00b8a95022205244bf8177094e0f8c04440e5822206fc0da8115008e001c0a9814912fe0f8c53581d50a92070c20e84ff11760394091802702860c1c1678a731515070e14c8291048905de08a814906c104461178115029205dc0888bb0837f045402383b8813f10dc227809f06d1054e11781150292084c12e82cb0fd62a6c1df81b509a62aec1734151822a011c3004117855a1f8208ac27d07c6054408a8007022d054613e81be822b0f8c13e822f0606054c0a8809502ca12f2003c1c3008e01040298315029207ac1f1842d045e30c400384d304ee2aec1568114800f070c00381eb80a60c54191820d078608cc53782df0286283a003c007038709f40e141e58676032a0e1c15502a2054c057842d012a0ee20dfc153012a0542057c009015e02ea0d6c90b12120e0c48a4185800610b20bbc48d03860f8c2a0400f852a003a045c0fb0116021a0aec3630cfd05662418975049902f60da8009046a0f8c0fa401d829a18a4519800302b2076429e801d037208fc1568913026604f40ad88430dba1f1200ec003029a007412f82ad0179056e09c8009102d05661568a3310e502ae05580ca829b0074001800903a602ba08bc5450a8e2c6c08b8134828b0c04496413b8176054c00b8b008137026c43540ef81f603bc07e411f8c0e183412d860881df0c5402940cd808a0a2c066400d872201141f3828b001a033619f832105920b0a006c39103b20a34066814301de26b4006834e819b0f9c1c8811d05ea12b408e81d905ea0332077c34b019b0f8c0fa8445140e1132028c15b0176076414683e300a218a410482d70bde062407781ac80a3076414680bb002e06d411f80cd0cfe047c17a822d0a6e0b04028813786660bb208fc1b5047e19fc00b80cd062e0ccc19b89308233038c1698628821704341f88635128e258c33d407f80fe08aa058c3230161025e28c809707c61cca076c3e3049d033e1f182f08187030c40c813d1019030e09b813b10c10306118810b03a902fe00183b88177000c17d409b90e22f34436405d85aa0fba00ec01d0136017436e809b00060764298867f003a026c5478009077902d629e83a680bb017400e822d063e)))) (q (q (ReplayFast.packedGroup 6 0xa41a28025035600b401781f314f20002017c0bb09a601dc06b402d806218a405d8029068a0094001828b069605cc0d582c303e606e414e823f03f614f429b853104c606a43ff82030af2131c14881c100be0642014c02d005202ec0218321090211ec0018009099e0fb2016c0030176068400484d307d900a601480250706002447d40298052009427989368053002447680250706253a013c0030012063c0bc40258006009c41f80030052009443681331215009e01280290006009c016802f121500b605d8049008600c40018a0906460a7404e80aa804f009c016402f8006020c411402580d6000c012802f115a0a340658009118203e4176867e805f02ec001806b05c900b600187c0804f000c013803900d6021a013c0310c52009c001802f027a00b4416402f8006009c41b802d8072000c00480c70192016c0614027804e00a60188628804f000c098886c804b14cc0b9401f803e0d0c0ec401181761dac0084021908e00840978133102500861e88866803f02ec008808900ae0046008802108d2007c23c87c8803f2e841918265039e06d44ec401180221f244a9832d127228a40d988da8023007c18a817d004a19fc008882712b5009624783230181008e0038628803f24e4514826715bd00461f58846800b00140088228802f055c1b7823b04560afc1e981ba802b13640898213002a136c30181750c89005626d862a801b1d4410d86a080030054000800d03be005c00f80870082049c5758166803f000400b800d002a077c0438041003e049c5758768803f077c29a806913a619fc09383bc8037074c06d400d802e005400680010036008c01280270c5200a405d801f104e09fc26d86130be20acc1d6861701620572014c00d00460054013801f0f8d009e01f8628804b00f400a8017024e1eb2011c001002a008a00dc0150002006c011c0170089006e00d8017002a003400081b5104e008c058867f024e009425283bd014a04843a3836f06ce138459488ce8047005c0938015003600040118025897a123c0524023814a129412388ce8037005c0938015000200ca00bc0ed001a18a401f801507c61f2200ac00d002a000400d80170126008c017834f05fe31440da81d1044a09540f88384802f003400b8023000200bc00d834f05fe0bf46288015036a0024314802503a2089412a844507da0dd4062802d013220d409581f110490096004807703521e1200dc00d0046003400d802f00c20054006801b005e050400b8001036a00940e8828d03b207ec2988027008618a403780290dba013429b853d00ea05ac33d4029801a005400d802f028206d40e881fb0c520e9c006802f03a5009e5fc867f150e117405a85e2802f0c8c0068028802b0054004800d0122005400b8127001a006c00a800900ae00bc168828b041e0b0c00887cf0916023c14d8ab9057a261c16483ba802f000400a8017001a00240178057069e314455c82ff00fa188c0284017801a0054017812705d2076200ac01701760684023800d005e012c013801705fa016400a806700ba0fb2033c047001a00bc000801504ae076457587b301f2037c33f405d801a18a442c854309261eec0e6404b801a011c00a802f0096076457585330e1d012e013800d005e011c000801515d6296c44888f7036e06b2013c0170e260d743ff804705fe00040da802706460f2c5d48c110195009e02382ff001a18a400a802f004e048436e8aeb0096065c5d9823d02e223dc27a83ce8097011c0068aeb002a1eca013c001016e011c17f8703001a00bc00b871306ba1ffc00a81b5094e2ce424389bb05aa07fc1ad837d145a009410c8aeb14b623dc1eb84f505e5005e02380170002003401780571572013c55a82ff03c6009c381804b0cfe0ef402e8b3880b3019c006805880cf0b4402380170002003402b8ab9009e2ad417f81e3004e1c0c1f78405016d011e000800d002a00bc1a7800d00450056017801b002900be00181df00ad006e1a58022802b006c00a802f03c6189c25282d5033100be01282c7083e00a613680238176015a00dc1b50916101c1bd8025003600a40f184bb043a073a00dc0110506013a00ac70302590036000802f001a077c00a834f003615e200acaeb005d00360178031000200343ca8015026a124425e80a502ca04d2006c02f001a005601180f515c500360178001001a011c00a8135092229d425e816503c500560188014808f00040178031003e04d400ac0150292011c580400d800e07b400680a4805f01c4017406185160b1a017c02f03b200bc030809f0af202bc0338001097214c405e80a70a7a07743b78859019a028405187aa819b00c430040bd834e299405bc3bd0cfd029e03380010082123c5578ad906ea00c40538600815f018429e8007024e058a04fc061000200bc020848f097a12940ec853d0ead00be0308001013e00bc33f81df017a0292017c06103be209c000809f006200bc00f815f04fe001c07180b8813f077c24784bd094a1d5c0ef848f097a129429e8ade80fb06c4103406180020184038c00d00cf001c0934061800e021c0ef8045824e0692000c00100c20114033812704da00dc3d9406781da0002030c00103be10b40008045024e018401b826c80c3290c0ef81d302c5006e0da835b08ce006c16340458002077c14582dc8003) (ReplayFast.packedGroup 6 0x1600083e30046002c00280110002000c1f182810101004600083e30502134c08b800300c9003601183e30041002e003801b0046049400080070e8e0f8c140810101520212002c2b900210006000800507c600344ac400580060014000800703f607c416880150016004c000400b80060004002842d07c6003400381fb084610842098017001607c400a82d104720af45b38b6f0012077c39c8c1f0df22fc40cf400b8006002c19180010046005c1ac800702420034422401780060004002842d07c600341918023000e09cc1508549002a0e94080817f005a15c440e400d80061804000825505a20034009c03b057a033a006c0050002008c0ba864280170c8c33f4005800200a4216400180060c8c00082d30c86000c300866f02f60acc2bb81fb0d0900061918413083a002c0008005002600240068035148a111c50483210dc60f7c5f2847b09020cec29c84d1071d00360058001000a004c00b8629001a06f4013887a801b00242f6800c802f0c8c209841d052600741ed8539003d004e00180050002002c1918413083a004c5488293068622ec0f04013800a000400586290646018c00183230026151c2a181bd163617b41a982108027034c1ec80fb037a2e9a002c001001618a41918413083a128c5218ba1067a0c841ed80350a7603ca000c003001618a41918005002e0004089802f00561d1c0098024805f001400b8001001618a4191802f024a0fd44fc8321135612e42a1402f8006001400b8001022618a4191867f03f6095c152826f021620ba000c003000206f4075887a80030c8c005818301ce291431480f7005603cc20e81d90a6607f4000402b800600ac02740178006001400580370c520c8c017818301ce087c52280f31522290c1498343005612b426b825106a6005c41f402f8006001400586290646044c0178747054a021400d8124805f00bc0e5821f073500be01b83231522290c1a181d90a72284c4318227109d0016001800b0c520c8c01780050226040c01881cb14262a441a1853903b100c6017800b064600d40194005805e18a4209803902da001409281cb001214e41278030800b000c005802b000a013a01cc02f00160c8c08280338642120c23d8512805f002c191802f0066041419089ab0636120c25c853f037a0006000800c8067002c3148323082610740c8816d051e00cc0e580d515220d0c0158079001900ce191841d024200c41028000805f000c00580370c520c8c0898103004a1d1c01a8b030642006c23d84b9032619b2012c323083e072c5488a43031e0a4c1a1802b001a0b1c2e0844480170094014802f0016009431483230cfe00cc0ec811d0a6614c4509834f18a2000c0438413009e2fe44fc85cf0e52049c226403380160094191867f03b20474298809a805f002c01283230cfe00bc001841d023a21b40ec852d0a620d4c5eb809a80170094014800a805b000c191841d059e04941a4813e8017002c01281d9005a14dc00e8086805b000c191841d05821b74436835317ae00b43c3400b80160c8c3a38629010a00bc0ec801d08b60492017c02500510076191801a80170c8c00d8025001600bc19181210e8e00cc00e8c49010e0c8c090841d03b20bd429b8201000100760de81df003a30bc29f82410a8d00ce012800b005e00a41a8403180060c8c143402f80060c8c3a3813f01720424059400b804a00a40018323001604fc012878710da00b6194886a80170c8c20e802d0dba2f94005402d8006061c1a9802510da00a60de887a804f211c09887c8804b00940de802703be0232005c00306461d1c36e8a87001601fa012c629064619fc0ec802504ae14cc29e802905da006c04340258c5200b40998025024e20d2012c0030c5200b409c813d026600bc1a9802503b100be19188230f821b7441f402d921600a60018029073e17da014c00303f6060461c8602804f0024191867f004e0c5c48440278006002431483230cfe04cc013813f02c1009e191867f062e03fa012c323024206f420e801b010e000429b8204803b0d1c4ec401b800607da00bc67f021a1992006c00306a610b409388ee8013000c00d8009001a0074043400d801a001c004801b004a0112006c003004a002400d800d004e00241f180bf036a08d404b400d8012006c012800d026a02fc00b8323037a025a013c11301650096001801d8292015a004c0090036009418c801d09060002012ca9100130094001832302b20022012c32300f6000c00d831500a6022a00ec0030772022a00dc0030a7a29040ec800980020ee2001c0310c52000c01484d2800700a400d8003004a06e411f80270012007404340098036000c01280bb053a07ec4c7800900e600a40dc823f004e00b4189801d069d00b605d80430006009414681d9001201b401481ab13620b04156853902b6244a004c0290036000c05d8025037208fc0138009019203141158049053a07ec12a801d131e03a4189834e8053006c012807704d2281c1444025800609c40c28025003626440004025803606ac018800303e602b401284bf127d006e01481ab0062000c004802d003618a2016c1850012000c01480c9035602ec0188629005a0c8c0d0823f042e0a7407d840903e602b41b988f2805b00240018029018e021c526847b09020fb40cd84d0805302ec12f80310176)) (q (ReplayFast.packedGroup 3 0x2415c8629001e134c005400f801a0004003800504f20f8c14080dd0c510036000800500120f8c151800d144e0b7c297833b0495003600083c307c60a8c106800504f200241408007012a15fc195852f03c9001600083e304620012005c81301b220a2002c00100060f8c00580230502001c0028095001d00160118125000600140038ac10019003e4fc83e5174d002e001800b077210b2005c00100a9001600386290002000c1f180050a4e0d841818281000e002c0078057097a128c12c81030f4d002e00283e30a4e0d84005809500220abc1668a430f4d00461f180050a4e0d841a082b080171014153834106ad) (q (ReplayFast.packedGroup 2 0x2400283c88013000c00080e0800f000c1cf80090d0a001c00c40098002306c337400790f6071c436400380061802002c007039100060018009000e0014139812107c618a442382b500020f8c140800504e6001c31480090242211c33f887b021a05d431a40098002000c00383e30502001413c800d0206) (ReplayFast.packedGroup 0 0x43378003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18456 : (runProg 6 (evenMask 217) (s18456,get4 s18456 0) p18456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h62 h64 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R (R (R (R Z4246 u15 15) u62 62) u79 79) u126 126)
  have u33 := (R (R (R (R Z4247 u15 15) u62 62) u79 79) u126 126)
  have u97 := (R (R (R (R Z4248 u15 15) u62 62) u79 79) u126 126)
  have u20 := (R (R (R (R (R Z5206 u15 15) u62 62) u79 79) u84 84) u126 126)
  have u22 := (R (R (R (R (R Z5220 u15 15) u62 62) u79 79) u86 86) u126 126)
  have good : Claims4 f s18456 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7156 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1293 93),(R Z2237 u108 108),(R (R (R (R Z4782 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R Z297 u86 86),(R Z7489 u24 24),(R Z297 u86 86),(R Z297 u86 86)⟩,(R u29 Z1468 29),(R u113 Z2511 113),(R (R Z5302 u15 15) u79 79)⟩,⟨⟨Z507,(R Z7673 u24 24),Z507,Z507⟩,Z1751,(R u113 Z2927 113),Z6418⟩,⟨Z794,Z1976,Z3451,(R Z6780 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7258 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1350,(R u109 Z2320 109),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z358,Z7517,Z358,Z358⟩,(R u93 Z1494 93),(R u113 Z2603 113),(R (R Z6004 u44 44) u108 108)⟩,⟨⟨(R Z561 u79 79),(R Z7726 u64 64),(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1817 u97 97) u103 103),(R u124 Z3032 124),Z6516⟩,⟨(R (R Z984 u81 81) u84 84),Z2041,Z3618,(R (R Z6811 u44 44) u108 108)⟩⟩,⟨⟨⟨Z172,(R (R Z7377 u44 44) u108 108),Z172,Z172⟩,Z1396,(R u109 Z2359 109),(R (R Z5068 u15 15) u79 79)⟩,⟨⟨(R Z400 u80 80),(R Z7570 u24 24),(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1552 u86 86) u126 126),(R u113 Z2713 113),Z6146⟩,⟨⟨(R Z591 u44 44),(R (R Z7799 u44 44) u108 108),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1850,(R u124 (R Z3101 u108 108) 124),Z6588⟩,⟨(R u93 Z1083 93),(R u45 Z2084 45),Z3762,(R (R Z6856 u44 44) u108 108)⟩⟩,⟨⟨⟨Z244,(R Z7436 u80 80),Z244,Z244⟩,(R u20 Z1421 20),(R Z2457 u44 44),(R (R Z5249 u15 15) u79 79)⟩,⟨⟨Z486,(R Z7635 u24 24),Z486,Z486⟩,(R Z1629 u64 64),(R u39 Z2807 39),(R Z6290 u64 64)⟩,⟨⟨Z692,(R Z7845 u64 64),Z692,Z692⟩,(R (R Z1920 u97 97) u103 103),Z3260,Z6656⟩,⟨Z1196,(R Z2186 u108 108),Z4733,(R (R Z7017 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7183,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1321,Z2241,Z4827⟩,⟨⟨(R u39 Z310 39),Z7495,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u29 Z1477 29),(R u49 Z2530 49),(R (R Z5530 u62 62) u126 126)⟩,⟨⟨Z511,(R (R Z7698 u44 44) u108 108),Z511,Z511⟩,Z1758,(R u124 Z2975 124),Z6434⟩,⟨(R u22 (R u20 Z894 20) 22),(R u39 Z1989 39),Z3528,(R Z6787 u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7286 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1354,(R u109 Z2324 109),(R (R (R (R Z4935 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z368,Z7533,Z368,Z368⟩,(R u93 Z1498 93),(R u113 Z2613 113),Z6084⟩,⟨⟨Z565,(R (R Z7749 u44 44) u108 108),Z565,Z565⟩,Z1822,Z3042,(R (R Z6542 u44 44) u108 108)⟩,⟨(R u20 Z991 20),(R u56 Z2046 56),Z3654,(R Z6818 u24 24)⟩⟩,⟨⟨⟨Z180,(R Z7391 u64 64),Z180,Z180⟩,Z1406,Z2382,(R (R Z5176 u62 62) u126 126)⟩,⟨⟨(R Z405 u80 80),(R (R Z7577 u24 24) u64 64),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u29 Z1564 29),Z2734,Z6180⟩,⟨⟨Z605,(R Z7811 u64 64),Z605,Z605⟩,Z1857,(R u45 (R u29 Z3121 29) 45),Z6606⟩,⟨Z1167,(R u109 Z2121 109),Z3829,(R (R (R Z6868 u44 44) u64 64) u108 108)⟩⟩,⟨⟨⟨(R u22 Z263 22),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u22 Z263 22),(R u22 Z263 22)⟩,(R u20 Z1430 20),(R (R Z2461 u44 44) u64 64),(R (R Z5259 u15 15) u79 79)⟩,⟨⟨Z492,(R (R (R Z7645 u24 24) u44 44) u108 108),Z492,Z492⟩,Z1650,(R (R Z2836 u103 103) u120 120),(R Z6356 u24 24)⟩,⟨Z714,Z1954,(R u124 Z3297 124),(R Z6719 u24 24)⟩,⟨Z1200,Z2203,(R (R Z4751 u15 15) u79 79),(R Z7077 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7197 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1328,(R u45 Z2312 45),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z7505 u24 24) u44 44) u108 108),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u93 Z1486 93),(R u113 Z2552 113),(R (R Z5623 u62 62) u126 126)⟩,⟨⟨Z542,(R (R Z7712 u44 44) u108 108),Z542,Z542⟩,(R Z1762 u97 97),(R u124 Z2988 124),(R Z6460 u24 24)⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),Z2030,Z3542,Z6795⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7302 u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1358,(R u45 Z2330 45),(R (R Z5059 u15 15) u79 79)⟩,⟨⟨Z382,(R (R Z7547 u44 44) u108 108),Z382,Z382⟩,(R u29 (R u22 Z1502 22) 29),(R u113 Z2617 113),Z6120⟩,⟨⟨Z570,Z7770,Z570,Z570⟩,Z1830,(R u124 Z3083 124),Z6556⟩,⟨(R u20 Z998 20),Z2067,Z3716,(R (R Z6828 u24 24) u64 64)⟩⟩,⟨⟨⟨Z189,(R Z7406 u80 80),Z189,Z189⟩,Z1410,(R u45 (R u39 Z2393 39) 45),(R (R Z5226 u15 15) u79 79)⟩,⟨⟨(R u65 Z446 65),Z7583,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1581 93),(R (R Z2783 u86 86) u120 120),(R (R Z6208 u44 44) u108 108)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7821 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z1866 u108 108),(R Z3232 u64 64),(R (R Z6632 u44 44) u108 108)⟩,⟨Z1178,Z2156,Z3875,Z6954⟩⟩,⟨⟨⟨Z282,(R (R (R Z7468 u44 44) u80 80) u108 108),Z282,Z282⟩,Z1445,(R (R Z2483 u80 80) u108 108),(R (R Z5267 u15 15) u79 79)⟩,⟨⟨Z499,(R Z7661 u24 24),Z499,Z499⟩,(R Z1656 u80 80),(R u56 Z2843 56),(R (R Z6374 u44 44) u108 108)⟩,⟨(R Z721 u80 80),Z1966,Z3326,Z6743⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z2212 u44 44),Z4767,Z7091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7240,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1345,(R u109 Z2316 109),(R (R Z4903 u62 62) u126 126)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z7511 u24 24) u64 64),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u93 Z1490 93),(R u113 Z2556 113),(R (R Z5809 u62 62) u126 126)⟩,⟨⟨Z554,(R (R Z7716 u44 44) u108 108),Z554,Z554⟩,(R (R Z1812 u97 97) u103 103),(R u124 Z3026 124),(R Z6480 u24 24)⟩,⟨(R u20 Z941 20),(R u39 Z2037 39),Z3594,(R Z6805 u64 64)⟩⟩,⟨⟨⟨Z141,(R (R Z7346 u44 44) u108 108),Z141,Z141⟩,Z1382,(R u45 Z2336 45),(R (R Z5063 u15 15) u79 79)⟩,⟨⟨Z391,Z7552,Z391,Z391⟩,(R u29 (R u22 Z1508 22) 29),(R u124 Z2662 124),Z6138⟩,⟨⟨Z577,(R (R (R Z7781 u44 44) u64 64) u108 108),Z577,Z577⟩,Z1841,(R u124 Z3091 124),Z6578⟩,⟨(R u20 Z1005 20),(R (R Z2079 u103 103) u120 120),Z3758,Z6834⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R Z193 u84 84),(R Z193 u84 84)⟩,Z1414,(R u109 Z2411 109),(R (R Z5236 u15 15) u79 79)⟩,⟨⟨Z471,(R (R Z7612 u44 44) u108 108),Z471,Z471⟩,(R u93 Z1594 93),Z2787,Z6258⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u45 (R u39 Z1873 39) 45),Z3242,(R (R Z6644 u44 44) u108 108)⟩,⟨Z1183,Z2182,Z3883,Z6987⟩⟩,⟨⟨⟨Z291,(R (R (R Z7472 u44 44) u80 80) u108 108),Z291,Z291⟩,(R u124 Z1452 124),(R (R Z2487 u80 80) u108 108),(R (R Z5284 u15 15) u79 79)⟩,⟨⟨Z503,(R (R (R Z7668 u24 24) u44 44) u108 108),Z503,Z503⟩,Z1723,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6386⟩,⟨Z790,Z1972,Z3399,Z6768⟩,⟨(R u93 Z1281 93),Z2232,(R (R Z4775 u15 15) u79 79),(R (R Z7130 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7158,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1299 93),(R Z2238 u108 108),(R (R Z4783 u15 15) u79 79)⟩,⟨⟨(R Z298 u86 86),Z7490,(R Z298 u86 86),(R Z298 u86 86)⟩,(R u29 Z1473 29),(R u113 Z2512 113),(R (R (R (R Z5305 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z508,(R Z7674 u24 24),Z508,Z508⟩,Z1752,(R u113 Z2933 113),(R (R Z6422 u44 44) u108 108)⟩,⟨Z795,(R u39 Z1983 39),Z3452,(R (R Z6781 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7265 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1351,(R u109 Z2321 109),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z362,(R Z7521 u64 64),Z362,Z362⟩,(R u93 Z1495 93),(R u113 Z2604 113),Z6008⟩,⟨⟨Z562,(R (R Z7734 u44 44) u108 108),Z562,Z562⟩,Z1818,(R u124 Z3033 124),Z6524⟩,⟨(R (R Z985 u81 81) u84 84),(R u56 Z2042 56),Z3619,Z6812⟩⟩,⟨⟨⟨Z174,(R (R Z7378 u44 44) u108 108),Z174,Z174⟩,Z1400,(R u109 Z2360 109),(R (R (R (R Z5071 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R Z401 u80 80),(R (R (R Z7571 u24 24) u44 44) u108 108),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u29 Z1554 29),(R u113 Z2719 113),Z6154⟩,⟨⟨Z593,(R (R Z7801 u44 44) u108 108),Z593,Z593⟩,Z1851,(R u124 (R Z3102 u108 108) 124),(R Z6600 u64 64)⟩,⟨(R u22 Z1114 22),(R u109 Z2110 109),Z3763,(R (R Z6863 u44 44) u108 108)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7437 u44 44) u80 80) u108 108),Z247,Z247⟩,(R u20 Z1424 20),(R (R Z2458 u44 44) u64 64),(R (R Z5252 u15 15) u79 79)⟩,⟨⟨Z488,(R (R (R Z7636 u24 24) u44 44) u108 108),Z488,Z488⟩,(R (R Z1630 u24 24) u64 64),Z2828,(R (R Z6304 u24 24) u80 80)⟩,⟨Z694,Z1924,Z3261,Z6658⟩,⟨Z1197,Z2187,(R (R Z4734 u15 15) u79 79),Z7022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7191 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1322,(R u45 Z2297 45),Z4831⟩,⟨⟨Z329,Z7496,Z329,Z329⟩,(R u29 Z1483 29),(R u113 Z2549 113),(R (R Z5557 u62 62) u126 126)⟩,⟨⟨Z512,(R (R Z7705 u44 44) u108 108),Z512,Z512⟩,(R Z1759 u97 97),(R u124 Z2976 124),Z6436⟩,⟨Z929,(R u39 Z1996 39),Z3531,(R Z6788 u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7296 u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1355,(R u109 Z2325 109),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z371,Z7534,Z371,Z371⟩,(R u93 Z1499 93),(R u113 Z2614 113),Z6106⟩,⟨⟨Z566,(R (R Z7750 u44 44) u108 108),Z566,Z566⟩,Z1824,Z3051,(R (R Z6544 u44 44) u108 108)⟩,⟨(R u20 Z992 20),(R u56 Z2047 56),Z3672,(R Z6821 u24 24)⟩⟩,⟨⟨⟨Z182,(R Z7398 u80 80),Z182,Z182⟩,Z1407,(R u45 Z2383 45),(R (R Z5222 u15 15) u79 79)⟩,⟨⟨(R u65 Z434 65),Z7580,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1566 29),(R u56 (R u22 Z2750 22) 56),Z6192⟩,⟨⟨(R Z612 u80 80),(R Z7814 u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1860,(R u109 (R u93 Z3147 93) 109),Z6608⟩,⟨(R Z1170 u24 24),(R u109 Z2122 109),Z3830,Z6869⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u22 Z267 22),(R u22 Z267 22)⟩,Z1440,Z2469,(R (R Z5261 u15 15) u79 79)⟩,⟨⟨Z496,(R (R (R Z7653 u24 24) u44 44) u108 108),Z496,Z496⟩,(R Z1653 u80 80),(R (R Z2837 u103 103) u120 120),Z6360⟩,⟨(R Z718 u80 80),Z1961,Z3300,(R (R Z6724 u44 44) u108 108)⟩,⟨Z1235,Z2209,Z4754,(R Z7083 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7201 u64 64) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1336,(R u109 Z2313 109),Z4858⟩,⟨⟨(R Z349 u103 103),(R Z7506 u24 24),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1487 93),(R u113 Z2553 113),(R (R Z5723 u62 62) u126 126)⟩,⟨⟨Z546,(R (R Z7713 u44 44) u108 108),Z546,Z546⟩,(R Z1763 u97 97),(R Z2997 u126 126),(R (R (R Z6466 u24 24) u44 44) u108 108)⟩,⟨(R (R Z933 u81 81) u84 84),(R u39 Z2032 39),Z3564,(R (R Z6799 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7313 u44 44) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1359,(R u45 Z2331 45),(R (R Z5060 u15 15) u79 79)⟩,⟨⟨Z385,(R (R Z7548 u44 44) u108 108),Z385,Z385⟩,(R u29 Z1503 29),Z2626,(R Z6124 u24 24)⟩,⟨⟨Z571,(R (R Z7776 u44 44) u108 108),Z571,Z571⟩,Z1831,(R u124 Z3085 124),Z6572⟩,⟨(R u20 Z999 20),Z2069,Z3722,Z6831⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7410 u64 64) u80 80),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1411,(R u45 Z2394 45),(R (R Z5229 u15 15) u79 79)⟩,⟨⟨(R u65 Z447 65),(R Z7587 u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1583 93),(R (R (R Z2784 u86 86) u120 120) u126 126),Z6224⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z7822 u44 44) u64 64) u108 108),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R Z1868 u108 108),(R Z3234 u64 64),(R (R Z6634 u44 44) u108 108)⟩,⟨Z1179,Z2171,Z3880,(R Z6974 u24 24)⟩⟩,⟨⟨⟨Z284,(R (R (R Z7469 u44 44) u80 80) u108 108),Z284,Z284⟩,(R u124 Z1446 124),(R (R Z2484 u80 80) u108 108),(R (R Z5272 u15 15) u79 79)⟩,⟨⟨Z500,(R Z7662 u24 24),Z500,Z500⟩,(R Z1657 u80 80),(R u56 Z2846 56),(R (R Z6376 u44 44) u108 108)⟩,⟨Z722,Z1967,Z3335,Z6753⟩,⟨(R (R Z1252 u84 84) u120 120),Z2229,(R (R Z4771 u15 15) u79 79),(R Z7095 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7241 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1347,(R u109 Z2317 109),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨Z353,Z7513,Z353,Z353⟩,(R u93 Z1491 93),(R u113 Z2557 113),(R (R Z5816 u62 62) u126 126)⟩,⟨⟨Z558,(R (R (R Z7717 u44 44) u64 64) u108 108),Z558,Z558⟩,(R (R Z1813 u97 97) u103 103),(R u124 Z3028 124),Z6500⟩,⟨Z979,(R u56 (R u39 Z2038 39) 56),Z3614,(R Z6806 u24 24)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z7348,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1383,(R u45 Z2338 45),(R (R Z5064 u15 15) u79 79)⟩,⟨⟨Z392,(R Z7556 u64 64),Z392,Z392⟩,(R u93 Z1527 93),(R u124 Z2668 124),Z6140⟩,⟨⟨Z579,(R Z7793 u64 64),Z579,Z579⟩,Z1845,(R u124 Z3093 124),Z6580⟩,⟨(R u20 Z1009 20),(R (R Z2080 u103 103) u120 120),Z3759,(R Z6838 u64 64)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7428 u24 24) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u20 Z1415 20),(R u109 Z2420 109),(R (R (R (R Z5245 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z472,(R (R (R Z7617 u44 44) u64 64) u108 108),Z472,Z472⟩,Z1606,(R u56 (R u39 Z2795 39) 56),(R (R Z6268 u44 44) u108 108)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u109 Z1905 109),Z3244,(R (R Z6648 u44 44) u108 108)⟩,⟨Z1184,(R Z2183 u108 108),Z3884,(R (R Z6994 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u124 Z1455 124),(R u113 Z2506 113),(R (R (R (R Z5296 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z504,(R (R (R Z7669 u24 24) u44 44) u108 108),Z504,Z504⟩,(R Z1736 u33 33),(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6392⟩,⟨Z791,Z1973,Z3433,(R (R Z6772 u44 44) u108 108)⟩,⟨(R u93 Z1286 93),Z2233,(R (R Z4777 u15 15) u79 79),(R (R Z7138 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7177,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1304 u81 81),(R Z2239 u108 108),Z4817⟩,⟨⟨(R Z299 u86 86),Z7492,(R Z299 u86 86),(R Z299 u86 86)⟩,(R u29 Z1474 29),(R u113 Z2515 113),(R (R (R (R Z5312 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z509,(R Z7678 u24 24),Z509,Z509⟩,Z1755,Z2942,(R (R Z6424 u44 44) u108 108)⟩,⟨Z796,(R u39 Z1984 39),Z3454,(R Z6782 u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7274 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1352,(R u109 Z2322 109),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z364,(R (R Z7524 u44 44) u108 108),Z364,Z364⟩,(R u93 Z1496 93),(R u113 Z2605 113),Z6012⟩,⟨⟨(R Z563 u79 79),(R (R Z7741 u44 44) u108 108),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1819,(R u124 Z3034 124),Z6536⟩,⟨(R (R Z986 u81 81) u84 84),(R u56 Z2044 56),Z3620,Z6813⟩⟩,⟨⟨⟨Z176,(R (R Z7379 u44 44) u108 108),Z176,Z176⟩,Z1401,(R u109 Z2362 109),(R (R Z5072 u15 15) u79 79)⟩,⟨⟨(R Z403 u80 80),(R Z7572 u24 24),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u29 Z1555 29),(R u113 Z2720 113),Z6156⟩,⟨⟨Z594,(R (R (R Z7802 u44 44) u64 64) u108 108),Z594,Z594⟩,Z1854,(R u124 (R Z3103 u108 108) 124),(R (R Z6602 u44 44) u108 108)⟩,⟨(R (R u22 Z1117 22) u24 24),(R u109 Z2115 109),Z3764,(R (R Z6864 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z7439 u80 80),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1425,(R Z2459 u64 64),(R (R (R (R Z5256 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z489,(R Z7637 u24 24),Z489,Z489⟩,(R (R Z1631 u24 24) u64 64),Z2831,(R (R (R Z6322 u44 44) u80 80) u108 108)⟩,⟨Z695,Z1948,Z3263,Z6676⟩,⟨Z1198,(R Z2188 u108 108),Z4738,Z7027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7194 u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1323,(R u45 Z2298 45),Z4838⟩,⟨⟨Z332,(R Z7500 u64 64),Z332,Z332⟩,(R u93 Z1484 93),(R u113 Z2550 113),(R (R Z5570 u62 62) u126 126)⟩,⟨⟨Z522,Z7706,Z522,Z522⟩,(R Z1760 u97 97),(R u124 Z2986 124),(R Z6452 u24 24)⟩,⟨(R (R (R Z930 u81 81) u84 84) u86 86),(R u39 Z1998 39),Z3534,Z6793⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7299 u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1356,(R u109 Z2326 109),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨(R Z379 u24 24),(R (R Z7539 u44 44) u108 108),(R Z379 u24 24),(R Z379 u24 24)⟩,Z1500,(R u113 Z2615 113),Z6114⟩,⟨⟨Z567,(R (R (R Z7753 u44 44) u64 64) u108 108),Z567,Z567⟩,Z1825,(R u124 Z3079 124),Z6548⟩,⟨(R u20 Z993 20),Z2048,Z3679,(R (R (R Z6822 u24 24) u44 44) u108 108)⟩⟩,⟨⟨⟨Z185,(R Z7400 u80 80),Z185,Z185⟩,Z1408,(R u45 (R u39 Z2384 39) 45),(R (R Z5223 u15 15) u79 79)⟩,⟨⟨(R u65 Z440 65),(R (R Z7581 u44 44) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1568 29),(R (R Z2781 u120 120) u126 126),Z6202⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7818 u44 44) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1863,(R u109 (R u93 Z3150 93) 109),Z6616⟩,⟨(R Z1172 u24 24),(R u109 Z2128 109),Z3848,Z6896⟩⟩,⟨⟨⟨Z275,(R (R (R Z7461 u44 44) u80 80) u108 108),Z275,Z275⟩,Z1442,Z2475,(R (R Z5263 u15 15) u79 79)⟩,⟨⟨Z497,(R Z7654 u24 24),Z497,Z497⟩,Z1654,(R (R Z2838 u103 103) u120 120),Z6366⟩,⟨(R Z719 u80 80),Z1962,(R u124 Z3309 124),Z6726⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R Z2210 u44 44),Z4755,(R (R Z7088 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7230 u24 24),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1341,(R u109 Z2314 109),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z7507 u24 24),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u93 Z1488 93),(R u113 Z2554 113),(R (R Z5745 u62 62) u126 126)⟩,⟨⟨Z547,(R (R Z7714 u44 44) u108 108),Z547,Z547⟩,Z1765,Z2999,(R (R (R Z6468 u24 24) u44 44) u108 108)⟩,⟨(R (R Z934 u81 81) u86 86),(R u56 (R u39 Z2033 39) 56),Z3566,Z6800⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1374,(R u45 Z2333 45),(R (R Z5061 u15 15) u79 79)⟩,⟨⟨Z386,(R (R Z7550 u44 44) u108 108),Z386,Z386⟩,(R u29 (R u22 Z1505 22) 29),Z2628,Z6132⟩,⟨⟨Z573,(R (R Z7777 u44 44) u108 108),Z573,Z573⟩,Z1834,(R u124 Z3087 124),(R (R Z6574 u44 44) u108 108)⟩,⟨(R u20 Z1003 20),Z2071,Z3733,(R (R Z6832 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z7417 u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1412,(R u45 (R u39 Z2396 39) 45),(R (R (R (R Z5233 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z455,(R (R Z7598 u44 44) u108 108),Z455,Z455⟩,(R u93 Z1590 93),(R (R Z2785 u86 86) u126 126),Z6242⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7823 u44 44) u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1869 u108 108),(R Z3235 u64 64),(R (R Z6636 u44 44) u108 108)⟩,⟨Z1180,Z2172,Z3881,(R (R (R Z6975 u24 24) u44 44) u108 108)⟩⟩,⟨⟨⟨Z286,(R (R (R Z7470 u44 44) u80 80) u108 108),Z286,Z286⟩,(R u124 Z1449 124),(R Z2485 u80 80),(R (R (R (R Z5275 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z501,(R Z7663 u24 24),Z501,Z501⟩,(R Z1658 u80 80),(R u56 Z2852 56),Z6378⟩,⟨Z788,Z1969,Z3339,(R (R Z6757 u44 44) u108 108)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),Z2230,(R (R Z4772 u15 15) u79 79),(R Z7107 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7244,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1348,(R u109 Z2318 109),Z4912⟩,⟨⟨Z354,(R (R Z7515 u44 44) u108 108),Z354,Z354⟩,(R u93 Z1492 93),(R u113 Z2558 113),Z5996⟩,⟨⟨(R Z559 u79 79),Z7718,(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1814 u97 97) u103 103),(R u124 Z3029 124),(R (R Z6506 u44 44) u108 108)⟩,⟨Z980,(R u39 Z2039 39),Z3615,Z6807⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z7363 u44 44) u108 108),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1394,(R u109 Z2356 109),(R (R Z5066 u15 15) u79 79)⟩,⟨⟨Z395,(R Z7560 u64 64),Z395,Z395⟩,(R u93 Z1529 93),(R (R Z2677 u84 84) u120 120),(R (R Z6142 u44 44) u108 108)⟩,⟨⟨Z582,(R (R Z7797 u44 44) u108 108),Z582,Z582⟩,Z1847,(R u124 Z3096 124),Z6584⟩,⟨(R u29 (R u22 Z1044 22) 29),(R (R Z2081 u103 103) u120 120),Z3760,(R (R Z6841 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7429 u24 24) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u20 Z1418 20),Z2435,(R (R Z5246 u15 15) u79 79)⟩,⟨⟨Z475,Z7618,Z475,Z475⟩,(R Z1627 u24 24),(R u56 Z2796 56),Z6270⟩,⟨⟨Z671,(R Z7836 u64 64),Z671,Z671⟩,(R u109 Z1906 109),Z3258,(R (R (R Z6650 u44 44) u64 64) u108 108)⟩,⟨Z1193,(R Z2184 u108 108),Z3885,(R (R Z7002 u44 44) u108 108)⟩⟩,⟨⟨⟨Z295,(R Z7474 u80 80),Z295,Z295⟩,(R u124 Z1458 124),(R u113 Z2507 113),(R (R Z5297 u15 15) u79 79)⟩,⟨⟨Z505,(R (R (R Z7671 u24 24) u44 44) u108 108),Z505,Z505⟩,Z1749,(R u49 Z2895 49),Z6414⟩,⟨Z792,Z1974,Z3434,Z6774⟩,⟨(R u93 Z1287 93),Z2235,(R (R Z4778 u15 15) u79 79),(R (R Z7152 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7181 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1307,(R Z2240 u108 108),Z4826⟩,⟨⟨Z300,(R (R Z7494 u44 44) u108 108),Z300,Z300⟩,(R u29 Z1475 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5519 u62 62) u126 126)⟩,⟨⟨Z510,(R (R Z7690 u44 44) u108 108),Z510,Z510⟩,Z1756,(R Z2970 u60 60),Z6428⟩,⟨Z797,(R u39 Z1987 39),Z3455,(R (R (R Z6786 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1353,(R u109 Z2323 109),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z366,(R (R Z7532 u44 44) u108 108),Z366,Z366⟩,(R u93 Z1497 93),(R u113 Z2612 113),Z6070⟩,⟨⟨(R Z564 u79 79),(R (R Z7748 u44 44) u108 108),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1821,(R u124 Z3035 124),Z6540⟩,⟨(R Z988 u81 81),Z2045,Z3639,(R Z6817 u64 64)⟩⟩,⟨⟨⟨Z178,(R (R (R Z7382 u44 44) u64 64) u108 108),Z178,Z178⟩,Z1403,(R u109 Z2364 109),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨(R Z404 u80 80),(R Z7573 u24 24),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1557 29),Z2731,(R Z6176 u80 80)⟩,⟨⟨Z599,(R Z7807 u64 64),Z599,Z599⟩,Z1856,(R u124 (R Z3104 u108 108) 124),(R (R Z6604 u44 44) u108 108)⟩,⟨(R (R u22 Z1119 22) u24 24),(R u109 Z2116 109),Z3826,(R (R Z6865 u44 44) u108 108)⟩⟩,⟨⟨⟨Z262,(R (R Z7443 u64 64) u80 80),Z262,Z262⟩,(R u20 Z1427 20),(R (R Z2460 u44 44) u64 64),(R (R Z5257 u15 15) u79 79)⟩,⟨⟨Z491,(R Z7638 u24 24),Z491,Z491⟩,(R (R Z1632 u24 24) u64 64),(R (R Z2834 u103 103) u120 120),(R (R (R Z6324 u44 44) u80 80) u108 108)⟩,⟨Z696,Z1951,(R u124 Z3296 124),Z6694⟩,⟨Z1199,Z2189,Z4744,(R (R Z7061 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1327,(R u45 Z2303 45),Z4854⟩,⟨⟨(R Z347 u79 79),(R Z7501 u24 24),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u93 Z1485 93),(R u113 Z2551 113),(R (R Z5586 u62 62) u126 126)⟩,⟨⟨Z541,Z7708,Z541,Z541⟩,(R Z1761 u97 97),(R u124 Z2987 124),(R Z6456 u24 24)⟩,⟨(R (R (R Z931 u81 81) u84 84) u86 86),(R u39 Z2001 39),Z3540,(R Z6794 u24 24)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1357,(R u109 Z2328 109),Z5022⟩,⟨⟨Z380,(R (R Z7546 u44 44) u108 108),Z380,Z380⟩,(R u29 Z1501 29),(R u113 Z2616 113),Z6118⟩,⟨⟨Z568,(R (R Z7769 u44 44) u108 108),Z568,Z568⟩,Z1828,(R u124 Z3082 124),Z6552⟩,⟨(R u20 Z997 20),(R u56 Z2050 56),Z3680,(R Z6823 u24 24)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z7405 u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1409,(R u45 Z2385 45),(R (R Z5224 u15 15) u79 79)⟩,⟨⟨(R u65 Z441 65),Z7582,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1580 93),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z6206 u44 44) u108 108)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7819 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R Z1865 u108 108),(R u109 (R u93 Z3151 93) 109),(R (R Z6630 u44 44) u108 108)⟩,⟨Z1175,(R Z2133 u97 97),Z3861,(R (R Z6934 u24 24) u80 80)⟩⟩,⟨⟨⟨Z277,(R Z7463 u80 80),Z277,Z277⟩,(R u124 Z1443 124),(R Z2482 u108 108),(R (R (R (R Z5266 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z498,(R (R (R Z7660 u24 24) u44 44) u108 108),Z498,Z498⟩,(R Z1655 u80 80),(R u56 Z2841 56),Z6368⟩,⟨(R Z720 u80 80),Z1963,(R (R Z3314 u120 120) u126 126),(R Z6736 u24 24)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),(R Z2211 u44 44),Z4761,Z7089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1343,(R u109 Z2315 109),Z4888⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z7508 u24 24),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u93 Z1489 93),(R u113 Z2555 113),(R (R Z5752 u62 62) u126 126)⟩,⟨⟨Z548,(R (R Z7715 u44 44) u108 108),Z548,Z548⟩,(R u39 Z1770 39),Z3018,(R Z6472 u24 24)⟩,⟨Z936,(R u56 (R u39 Z2036 39) 56),Z3575,Z6801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7345,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1380,(R u45 Z2334 45),(R (R Z5062 u15 15) u79 79)⟩,⟨⟨Z389,(R (R (R Z7551 u44 44) u64 64) u108 108),Z389,Z389⟩,(R u29 Z1506 29),(R u56 (R u20 Z2647 20) 56),Z6134⟩,⟨⟨Z576,(R (R Z7778 u44 44) u108 108),Z576,Z576⟩,Z1837,(R u124 Z3089 124),(R (R Z6576 u44 44) u108 108)⟩,⟨(R u20 Z1004 20),Z2074,Z3735,Z6833⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z7426 u24 24) u80 80),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1413,(R u109 Z2409 109),(R (R Z5234 u15 15) u79 79)⟩,⟨⟨Z459,Z7606,Z459,Z459⟩,(R u93 Z1592 93),(R (R (R Z2786 u86 86) u120 120) u126 126),Z6254⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z1870 u108 108),Z3237,(R (R Z6640 u44 44) u108 108)⟩,⟨Z1181,Z2180,Z3882,(R Z6977 u24 24)⟩⟩,⟨⟨⟨Z288,(R (R (R Z7471 u44 44) u80 80) u108 108),Z288,Z288⟩,Z1451,(R (R Z2486 u80 80) u108 108),(R (R (R (R Z5283 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z502,(R (R (R Z7667 u24 24) u44 44) u108 108),Z502,Z502⟩,Z1712,(R u56 (R Z2863 u24 24) 56),Z6384⟩,⟨Z789,Z1971,Z3393,Z6759⟩,⟨(R u29 Z1255 29),Z2231,(R (R Z4773 u15 15) u79 79),(R (R (R Z7111 u24 24) u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7247 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1349,(R u109 Z2319 109),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z355,Z7516,Z355,Z355⟩,(R u93 Z1493 93),(R u113 Z2602 113),(R (R Z6002 u44 44) u108 108)⟩,⟨⟨(R Z560 u79 79),(R Z7722 u64 64),(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1815 u97 97),(R u124 Z3031 124),(R (R Z6508 u44 44) u108 108)⟩,⟨(R (R Z983 u81 81) u84 84),(R u56 (R u39 Z2040 39) 56),Z3616,Z6810⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z7370 u44 44) u108 108),(R u20 Z161 20),(R u20 Z161 20)⟩,Z1395,(R u109 Z2357 109),(R (R Z5067 u15 15) u79 79)⟩,⟨⟨Z398,(R Z7567 u24 24),Z398,Z398⟩,(R u93 Z1532 93),(R u113 Z2708 113),(R (R Z6144 u44 44) u108 108)⟩,⟨⟨(R Z590 u44 44),(R (R Z7798 u44 44) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1848,(R u124 (R Z3099 u108 108) 124),Z6586⟩,⟨(R u93 Z1082 93),(R Z2082 u120 120),Z3761,(R (R Z6849 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7430 u24 24) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1419,(R (R Z2456 u44 44) u64 64),(R (R Z5247 u15 15) u79 79)⟩,⟨⟨Z478,(R Z7622 u64 64),Z478,Z478⟩,(R (R Z1628 u24 24) u64 64),(R u56 (R u39 Z2797 39) 56),Z6278⟩,⟨⟨Z682,(R Z7839 u64 64),Z682,Z682⟩,(R u109 Z1917 109),Z3259,(R (R (R Z6652 u44 44) u64 64) u108 108)⟩,⟨Z1195,(R Z2185 u108 108),Z3886,(R (R Z7016 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R Z7482 u64 64) u80 80),(R Z296 u86 86),(R Z296 u86 86)⟩,(R Z1460 u84 84),(R u113 Z2508 113),(R (R (R (R Z5301 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z506,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z506,Z506⟩,Z1750,(R u113 Z2921 113),Z6416⟩,⟨Z793,Z1975,Z3437,(R Z6779 u80 80)⟩,⟨(R u93 Z1292 93),(R Z2236 u108 108),(R (R Z4779 u15 15) u79 79),(R (R Z7154 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18456 ok18456)
