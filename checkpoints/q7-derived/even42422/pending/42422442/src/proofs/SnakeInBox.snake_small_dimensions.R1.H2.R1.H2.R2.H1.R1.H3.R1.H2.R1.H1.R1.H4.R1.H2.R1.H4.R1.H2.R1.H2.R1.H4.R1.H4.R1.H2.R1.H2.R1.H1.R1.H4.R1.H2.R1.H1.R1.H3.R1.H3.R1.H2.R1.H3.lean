import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7231916401692590342182) (lf 57349)) (node (lf 7181033515) (lf 918839882200670272) (lf 7181033515) (lf 7181033515)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3178841) (lf 7674728341350577111096) (lf 1138699)) (node (lf 131403519221903) (lf 17046683688) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 882790748511567884) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 8781316789903305113614) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 11544059948) (lf 1153051260938453072) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 138553498501216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 140754333892628) (lf 7852433429) (lf 7852433429)) (node (lf 65428660084791) (lf 9002803822876323872788) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 237593) (lf 878307490923020316) (lf 237593) (lf 237593)) (node (lf 1564827) (lf 7896161312436369653788) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 9076861016248450646038) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3391797) (lf 8560181054193896308774) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 963886881576763476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 9298059832039456702516) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 1130537662458789992) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136196747268) (lf 3309923) (lf 1153049060304551992) (lf 81000834017453136196747268)) (node (lf 4362477615) (lf 112161863598126) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 1130484879860072462) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017630382) (lf 1153011674090078222) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1677910035) (lf 13691805772) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669463) (lf 7895981166252251250712) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667603) (lf 1130533258909286422) (lf 7986667603) (lf 7986667603)) (node (lf 140204310421687) (lf 9002902902068126203924) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 98966985670696) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 900818886352863272) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1130534360165761072) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 6789194542823244169252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3506491) (lf 8707691961886615994416) (lf 1613957)) (node (lf 103915460010125) (lf 105563317338136) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044231) (lf 9298059833138968330294) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 6051171644292049518604) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597698182) (lf 3162487) (lf 9076734940747651481668) (lf 9597698182)) (node (lf 16308953267) (lf 109963377180726) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 1130517865209397262) (lf 7449665551) (lf 7449665551)) (node (lf 1657384043480219696) (lf 8781541969884674048014) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 963870386017198214) (lf 17047249022) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953558569) (lf 7896161310237346398232) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272597) (lf 1130512369127571492) (lf 6510272597) (lf 6510272597)) (node (lf 135256306679992) (lf 1153011674626949142) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 954875276826345512) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 1130533261190987832) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244301) (lf 9002839860469435924516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3260743) (lf 9076689893756261417008) (lf 1368199)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047094345) (lf 8265096220299510841420) (lf 7047094345) (lf 7047094345)) (node (lf 8389501035) (lf 1153018271025725452) (lf 8389501035) (lf 8389501035))) (node (node (lf 15944596496403) (lf 3383707) (lf 9003056051943247773766) (lf 15944596496403)) (node (lf 101716973740181) (lf 117661166649416) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097868) (lf 792718756500865044) (lf 15034097868) (lf 15034097868)) (node (lf 16980549875) (lf 7674584206371291693076) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416393365) (lf 954846689523949592) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 7379508363183486566428) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 1130504672680280102) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 7305793441184017317910) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1035923583015338118) (lf 918841538044854318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1130534361507938372) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 8560226089090658467876) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 9076590809066900946982) (lf 548871)) (node (lf 11745452171) (lf 1008913531800387648) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 7896026217641687826484) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1130533262801600592) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3293529) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 105564659515436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 936833944040112140) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 9076473702282449567758) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 12080930868) (lf 1153051262549065832) (lf 99516071190661)) (node (lf 65424767508519) (lf 6420169582758764707864) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1130494776001740822) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 7305739396888977145876) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 794649) (lf 918841536836894748) (lf 794649) (lf 794649)) (node (lf 2056371) (lf 900814488306286632) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1130504673351368752) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 9076897045045469675542) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3408183) (lf 8560226090190170095654) (lf 1597587)) (node (lf 97318390292645) (lf 1135024762163740739) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 9298077846437966217268) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 3260777) (lf 1153051259327840312) (lf 95118293049477)) (node (lf 4362477609) (lf 138550143057966) (lf 4362477609) (lf 4362477609)) (node (lf 130305886822541) (lf 1130493675953225742) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976881) (lf 8707655914397899292686) (lf 7449976881) (lf 7449976881))) (node (node (lf 5838659603) (lf 14362001443) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322663) (lf 7379508360984463310872) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130538756467507222) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 9076843000750429503508) (lf 16577896681) (lf 16577896681))) (node (node (lf 29139809902597) (lf 109964249595944) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953559221) (lf 1135006070465789992) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130538758212337712) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 8560081973902582349860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 117657945423896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 8265060184905422045248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047028777) (lf 8781325796003048243212) (lf 7047028777) (lf 7047028777))) (node (node (lf 95667109314694) (lf 3342711) (lf 9076861041537218084932) (lf 95667109314694)) (node (lf 64325255864371) (lf 123157516910646) (lf 64325255864371) (lf 64325255864371)) (node (lf 1504262753647902734) (lf 1130533258372415502) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577896691) (lf 8781713106670514438158) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 89620398538776) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 810733698323644444) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272537) (lf 1130531060825522212) (lf 6510272537) (lf 6510272537)) (node (lf 1024123) (lf 8560036930209727168534) (lf 1024123) (lf 1024123))) (node (node (lf 56628003282983) (lf 900814494413422636) (lf 56628003282983) (lf 56628003282983)) (node (lf 516151) (lf 963886874261880872) (lf 516151) (lf 516151)) (node (lf 140752589652176) (lf 1130538758749208632) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 8781587024572645507120) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 139648446742556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 9372081013107238862932) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389500973) (lf 1153022669072302092) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801155093) (lf 3506559) (lf 9076861042636729712710) (lf 46732801155093)) (node (lf 103916265447573) (lf 116561923440716) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1130511268542185492) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 6494001592850987663380) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 1008889885857701912) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 7822239228152575868956) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 7674737329858134196246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241189) (lf 1144009973803499566) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744825) (lf 9371810775139363586092) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 9076734923155465437220) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 7674674288259443916838) (lf 1138821)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130537660848177232) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 9076689898154307928120) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 117659287601196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 1062934733606715404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909359) (lf 7231862345302922264590) (lf 909359) (lf 909359))) (node (node (lf 117110136348821) (lf 12886237248) (lf 9076897092324469669996) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 8264843990133075312664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 1130504671606538262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 1153022669609173012) (lf 16577880279) (lf 16577880279))) (node (node (lf 6510092313) (lf 1008913529384468508) (lf 6510092313) (lf 6510092313)) (node (lf 9224227824150015983770) (lf 1135001672419213352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130512369932877872) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 6789149506826970382372) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 1153051258119880742) (lf 2483134469)) (node (lf 130303739125925) (lf 1144052854756982908) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 9298113875234985246772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1130538762238869612) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3375473) (lf 8560181070686570725444) (lf 918820095354028164)) (node (lf 12886352046) (lf 109963242962996) (lf 12886352046) (lf 12886352046)) (node (lf 8707854109071898132620) (lf 1130500273023090702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 8781478919489890746382) (lf 7315726417) (lf 7315726417))) (node (node (lf 118207768879251) (lf 15033720928) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 7896071238244798824472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1130494776941264932) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798329) (lf 6125057705276382412822) (lf 16577798329) (lf 16577798329))) (node (node (lf 88255274414891845003001860) (lf 116553870016547) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 963870381587218472) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 9076590807967389319204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 8781532981377116962864) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 10469310492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899528773) (lf 9298113881832055013440) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542600) (lf 7674584201973245181964) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10109185075051545919507) (lf 3375485) (lf 1153055658179723332) (lf 10109185075051545919507)) (node (lf 64325255864357) (lf 112163071557696) (lf 64325255864357) (lf 64325255864357)) (node (lf 663625) (lf 1107970730014720014) (lf 663625) (lf 663625)) (node (lf 16309182643) (lf 8707538824106122330132) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410071) (lf 810737553325326360) (lf 3825410071) (lf 3825410071)) (node (lf 11511056563710483300376) (lf 918820090991149084) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5704851481) (lf 1130534359360454692) (lf 5704851481) (lf 5704851481)) (node (lf 2056435) (lf 7305703369191469744150) (lf 2056435) (lf 2056435))) (node (node (lf 88859811084653856798556166) (lf 1008913530458210348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1040447) (lf 9297942734051098345516) (lf 1040447) (lf 1040447)) (node (lf 942183) (lf 936856485035114564) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 1153029267752779812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490135175) (lf 3359055) (lf 1153049059767681072) (lf 13490135175)) (node (lf 91277957943849737030778894) (lf 12214255656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399365) (lf 738675560435449868) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639725) (lf 1153030365653811212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840616371656237074) (lf 10201096216) (lf 9076897071433748742214) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 139651667968076) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 1130517865612050452) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 8560036929110215540756) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386137229) (lf 89620666974236) (lf 103914386137229) (lf 103914386137229)) (node (lf 11585104751533025017898) (lf 7896071240443822080028) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810587) (lf 1130531060959739942) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 9002902903167637831702) (lf 2089087) (lf 2089087))) (node (node (lf 31339370061861) (lf 1135006073083625524) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728433) (lf 8265096202707324796972) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293473) (lf 9076843009546522525732) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1153022670817132582) (lf 1138823)) (node (lf 59926672416805) (lf 1135019269370642508) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 8265006135112823734324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3514795) (lf 8781587028970692018232) (lf 42334217805837)) (node (lf 35737416622125) (lf 98967723868206) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 1098963530625744908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017663206) (lf 8707601871202370748430) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230218758660702340) (lf 13422362691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 954846689523728408) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1130517865746268182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 9076680871163843870740) (lf 17114783927) (lf 17114783927))) (node (node (lf 352291) (lf 94568939094056) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 963865983540641832) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1130531061630828592) (lf 6241755165) (lf 6241755165)) (node (lf 17249050817) (lf 8560036937906308562980) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3326265) (lf 7231952435987167510576) (lf 4630814725)) (node (lf 130304007577765) (lf 94568200896536) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839069255) (lf 7822284278442500816950) (lf 5839069255) (lf 5839069255)) (node (lf 16577847527) (lf 140754334629998) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 3195253) (lf 1153030369411907652) (lf 918828892453707908)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1130511268139532302) (lf 5436399631) (lf 5436399631)) (node (lf 1657385143260479568) (lf 8781532962685419290638) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 819738705199775878) (lf 16912449603) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 8265042148516679974936) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 1130504672546062372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248886969) (lf 7674584207470803320854) (lf 17248886969) (lf 17248886969))) (node (node (lf 810742502000967812) (lf 138549404860456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091053) (lf 954873077803057192) (lf 16980091053) (lf 16980091053)) (node (lf 794705) (lf 1130517868027969592) (lf 794705) (lf 794705)) (node (lf 3514795) (lf 7674674287159932289060) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 8560181059691454447664) (lf 4764917767)) (node (lf 61026184060971) (lf 100066027552796) (lf 61026184060971) (lf 61026184060971)) (node (lf 7047028807) (lf 9372081002112122585152) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 7305658327697637818380) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3473789) (lf 9002947965552190685254) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 138551351017536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 738675560972320788) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 6493992585651732906004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 466969) (lf 900809545872900120) (lf 466969) (lf 466969)) (node (lf 106115288719513) (lf 7084324429206577840156) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054145634328) (lf 140754334023716) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14020088513050675347516) (lf 8560117995003019984918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005875364007) (lf 810743601377476654) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 8781541981979301953572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13422870660) (lf 3424597) (lf 1153051258790969392) (lf 13422870660)) (node (lf 105015240155303) (lf 14227767336) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 792718755963994124) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 1153051256375050252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 10469531676) (lf 8781695128555888640080) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 139652204838996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933445) (lf 1130533258775068692) (lf 5704933445) (lf 5704933445)) (node (lf 9298262528114529304756) (lf 7674638249566820237332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990895282651873420) (lf 783715955829489692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 7527172387765978988572) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1130534359494672422) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 9076734915458884042774) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1400875) (lf 1008906383028650038) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 9076870031144286797860) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7674638259462424887334) (lf 155653)) (node (lf 11745468587) (lf 918841539252813888) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 9372080992216517935150) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1044949473161969744) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3211609) (lf 8560172056890246201400) (lf 1006739467)) (node (lf 105015105872015) (lf 95669054717996) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 1130511268005314572) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930401964) (lf 6051207674188580175886) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86321931657349) (lf 13087637548) (lf 1153055658985029712) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 139653010145376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 738675561106538518) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 9076590799171296296980) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 532509) (lf 900809546141335580) (lf 532509) (lf 532509)) (node (lf 2056383) (lf 9298113862040845713436) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 140748629696550) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 1153051257046138902) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3424565) (lf 8707755006783841157158) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 1008922875703066708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713432342661) (lf 9371846808334429126708) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 1130538761970434152) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3342691) (lf 8781713129760258621496) (lf 95118293049483)) (node (lf 35737416605737) (lf 116559910174766) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960662733) (lf 698140415144149006) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983726) (lf 7305658328797149446158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691192343) (lf 14228414548) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 9297933715856727310360) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 1071941933532561430) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 9076689878363098628116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 100066497314856) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 918833285130780712) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1098975076504469552) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 7231916400593078714404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 8781478938181588418608) (lf 10000375941)) (node (lf 130304812884133) (lf 109961363914776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 9371909859828724056118) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 8707529812508821061644) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 3252619) (lf 1153035866970128452) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 112162400469046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754050588742) (lf 1044920335231418382) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1990771) (lf 9076689875064563744782) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 734172511369134104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558553) (lf 8265096191712208519192) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167561) (lf 936838892849070116) (lf 5839167561) (lf 5839167561)) (node (lf 140753999036600) (lf 6494001593950499291158) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 1008918473160097832) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 1071957876786708536) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260685) (lf 1153022670682914852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3293511) (lf 1153030368069730352) (lf 1630343)) (node (lf 61026049810447) (lf 117658213859356) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 7231952416195958210572) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29139004465171) (lf 3408255) (lf 9076843028238220197958) (lf 29139004465171)) (node (lf 99517816152213) (lf 123158724870216) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097864) (lf 1130500273425743892) (lf 15034097864) (lf 15034097864)) (node (lf 16443662549) (lf 8560027921910960783380) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338640532) (lf 954870333587488792) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 7822230220953321111580) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 882796796832153638) (lf 761931) (lf 761931)) (node (lf 139104664527069) (lf 8560172038198548529174) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035927981061849222) (lf 954870335063883822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 9371756731943835041836) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 8707800041680603316260) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 1153018272770555942) (lf 155659)) (node (lf 15772016811) (lf 1135012667535679552) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1071971070926241872) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3342681) (lf 8560181064089500958776) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 109962706092076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1130517865075179532) (lf 44535388872717) (lf 44535388872717)) (node (lf 909419) (lf 6125057700878335901710) (lf 909419) (lf 909419))) (node (node (lf 117108257235077) (lf 12080144436) (lf 1153052362060709992) (lf 117108257235077)) (node (lf 65424767508503) (lf 7084252369413516525592) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 792718756635082774) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 8560117993903508357140) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794689) (lf 954870333855924252) (lf 794689) (lf 794689)) (node (lf 1400987) (lf 918828887084204072) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 882802294390292528) (lf 6510321741) (lf 6510321741)) (node (lf 17249067261) (lf 1153055655092715542) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 8707908129171172032550) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1144031961552699459) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 9371864822732938641460) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 1099008061853302892) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 3309929) (lf 1153052358839484472) (lf 112710479093893)) (node (lf 106114751783085) (lf 139649654702126) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 747682759824424974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 8781442890692871716878) (lf 7449944145) (lf 7449944145))) (node (node (lf 5838921751) (lf 14362001475) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 7896017195049270280216) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 140747891458070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577896633) (lf 9003074038853966594068) (lf 16577896633) (lf 16577896633))) (node (node (lf 55528894341157) (lf 112155286634531) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559213) (lf 1144013269854748712) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 140749300785200) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 8707655926492527198244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 7674728336952530599984) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 123155503644696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 9298077853035035983936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 6493992581253686394892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 3449251) (lf 1153051260133146692) (lf 1204243)) (node (lf 64324987412517) (lf 138550679928886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1071941932995690510) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9076861011850404134926) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910037) (lf 107212584583192) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 819740897712603164) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5839069209) (lf 1062939682415673380) (lf 5839069209) (lf 5839069209)) (node (lf 1040507) (lf 8781397859094644441110) (lf 1040507) (lf 1040507))) (node (node (lf 56628540153895) (lf 918828892922937388) (lf 56628540153895) (lf 56628540153895)) (node (lf 8523341879) (lf 1135023662652096552) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 140754334187576) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 8707745998485074772004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 9076734929752535203888) (lf 11208417415)) (node (lf 91277957880799342247591950) (lf 11543085096) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399367) (lf 698136016963354636) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 7305793435686459179020) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465157) (lf 3539327) (lf 1153051260267364422) (lf 29139004465157)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 891797948303196180) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 6789149498030877360148) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 1134990677303123992) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 7379562406379015110684) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 8560181045397803286550) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31339370061863) (lf 819754099167117364) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197744817) (lf 7527172396562072010796) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 936857584546742342) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1153035864822644772) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8560118003799113007142) (lf 1204357)) (node (lf 26941055131685) (lf 954875284275494988) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130538760359821392) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3490139) (lf 1153030368606601272) (lf 1155085)) (node (lf 8781505959233624260750) (lf 123156845821996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 1130533258238197772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 7305649321597894688782) (lf 8523735087) (lf 8523735087))) (node (node (lf 6641530511650192507012) (lf 12885450816) (lf 1153055660864077932) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 9297861658262689251352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 1130511268676403222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 7305793440084505690132) (lf 16577880247) (lf 16577880247))) (node (node (lf 1297089473536032792) (lf 1134996726765027356) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548349) (lf 819750793317302312) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 936845489918836784) (lf 8389369941) (lf 8389369941)) (node (lf 17249067201) (lf 7231871364596804927524) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 1153052357631524902) (lf 4630618117)) (node (lf 130303739125901) (lf 1144052852273938499) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670170696942895236) (lf 9371900851529957670964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3408241) (lf 8707755023276515573828) (lf 918828891447050372)) (node (lf 12886352044) (lf 112162266251316) (lf 12886352044) (lf 12886352044)) (node (lf 8707854107422429315212) (lf 828747553117241358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726385) (lf 1153022669206519822) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 8265006119719660945432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 792723704772952100) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 6493992586751244533782) (lf 17248985321) (lf 17248985321))) (node (node (lf 88255274414894044026257412) (lf 116561319460904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 1135012667535654952) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 891813891691561016) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 1153018272636338212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 9076680886557006659632) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 94568469331996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3391869) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 64325255864341) (lf 116561118134336) (lf 64325255864341) (lf 64325255864341)) (node (lf 794705) (lf 1130538755930636302) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 8781325800401094754324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 819744752580083736) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 954848888546983964) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510157849) (lf 1130537657895387172) (lf 6510157849) (lf 6510157849)) (node (lf 2056427) (lf 8707655918795945803798) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120682653817520134) (lf 1135001675037114412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 9371729710346070769708) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 936856482887630916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13490135173) (lf 3408207) (lf 8781713125362212110384) (lf 13490135173)) (node (lf 97318524510375) (lf 12885426216) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 1130493675819008012) (lf 15638012101) (lf 15638012101)) (node (lf 130307900154029) (lf 8560226075896518934540) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840614172431630340) (lf 13087473688) (lf 1153055658313941062) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 117661971955796) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 1044920335634071572) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 6789194534027151147028) (lf 16443416757) (lf 16443416757))) (node (node (lf 846763051944411276) (lf 107212853018652) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 8265006121918684200988) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1062940781927301158) (lf 1827027) (lf 1827027)) (node (lf 1720444884832141422) (lf 1153030366324899862) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 57727649128485) (lf 1144013272338382900) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 7822230230848925761582) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1062958374113345606) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 9003074047650059616292) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 7305793449980110340134) (lf 1204359)) (node (lf 59926672416781) (lf 1144026463994478659) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 9298023803242437673012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1071984265065775208) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 1153035866164822072) (lf 9887652997285959254020)) (node (lf 3288719405) (lf 100067235512366) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 1130537656284774412) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 8781388847497343172622) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 963853888912687128) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653250196) (lf 1044920335768289302) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 8560181044298291658772) (lf 16577781975) (lf 16577781975))) (node (node (lf 417827) (lf 107213926793256) (lf 417827) (lf 417827)) (node (lf 8389140541) (lf 1144009971319816232) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1062946279485440048) (lf 8389369885) (lf 8389369885)) (node (lf 141304224555201) (lf 8707610890496253411364) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1155205) (lf 3359035) (lf 7305739412282139934768) (lf 1155205)) (node (lf 103915728511117) (lf 95667712540696) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 7896071254737473241142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3277173) (lf 8560226106682844512324) (lf 1171471)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 891797947900542990) (lf 7449747471) (lf 7449747471)) (node (lf 13577299093589848621104) (lf 1153029266276384782) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 963853893275631750) (lf 16913031292) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558581) (lf 9298059816646293913624) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 882795697320525860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134952) (lf 8560027923010472411158) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1026919682631049378) (lf 139648916504616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16980091037) (lf 963880277192015912) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490641) (lf 1044936279022436408) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 8707755012281399296048) (lf 4765048839)) (node (lf 26941189316623) (lf 105563585773596) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416069) (lf 7896161336625625464904) (lf 5436416069) (lf 5436416069)) (node (lf 16040943787) (lf 7305703363693911605260) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3506557) (lf 9076734941847163109446) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 139650862661696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1130493676355878932) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781667380) (lf 6789140490831622602772) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10268893333) (lf 918817891968114712) (lf 10268893333) (lf 10268893333)) (node (lf 12953526455) (lf 7527046286976412385308) (lf 12953526455) (lf 12953526455)) (node (lf 1549285556453179416) (lf 792724804284579878) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 14020088513050675216444) (lf 8781478923887937257494) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005875298439) (lf 819750800632234030) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 7822230229749414133804) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1062957274601717828) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 9002902910864219226148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109961364422788) (lf 3359063) (lf 9003083061446384140336) (lf 109961364422788)) (node (lf 97318524477583) (lf 14362001448) (lf 97318524477583) (lf 97318524477583)) (node (lf 630859) (lf 1130500272888872972) (lf 630859) (lf 630859)) (node (lf 139104127393965) (lf 9076870017950147264524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 13087506460) (lf 8781713142954398154832) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820693) (lf 1130534358286712852) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 8560081965106489327636) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 878297595318222876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 9298059818845317169180) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1098969578946330662) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 1153035863883120662) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3154485291) (lf 1135007172595253302) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151792) (lf 7896071250339426730030) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 1130537660177088582) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1153052357497307172) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8560081975002093977638) (lf 90119)) (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 7379517383576880857140) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130531063778312272) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3227993) (lf 8781532985775163473976) (lf 5033517067)) (node (lf 131404458746023) (lf 98967589650476) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 891797947766325260) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 7305586271203111387150) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339658901) (lf 11678277678) (lf 8781713156148537688168) (lf 99516339658901)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1130493676490096662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 1153018271562596372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794653) (lf 900805692213452828) (lf 794653) (lf 794653)) (node (lf 1466539) (lf 783720896249823272) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 140754334040102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 9076870023447705403414) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597579) (lf 3522869) (lf 9002902911963730853926) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1135023662652096579) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377215173) (lf 7822338320538517733428) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 140754334580840) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 3178857) (lf 9003074058645175894072) (lf 112710479093899)) (node (lf 3288703017) (lf 117659421818926) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323533) (lf 1130485979371716622) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 8781397854696597929998) (lf 7449976937) (lf 7449976937))) (node (node (lf 5838675991) (lf 14227767363) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 7895990173451506008088) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839052823) (lf 1130534358420930582) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 8560226080294565445652) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 107215269134376) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 954862082686615592) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130537658700693552) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 7305703376888051138596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9076626843361478115376) (lf 11074117765)) (node (lf 130303739076749) (lf 112160387203096) (lf 130303739076749) (lf 130303739076749)) (node (lf 963880284776317062) (lf 9298059838636526469184) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 7305586270103599759372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11678113930) (lf 3277175) (lf 8707908145663846449220) (lf 11678113930)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588686) (lf 1130531059349127182) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986913395) (lf 8560226076996030562318) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 702645109250031640) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 774704900767809564) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839167513) (lf 1130517866685792292) (lf 5839167513) (lf 5839167513)) (node (lf 140753864818872) (lf 6789149499130388987926) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 30239724216359) (lf 864785697394393132) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523358271) (lf 1135019264605519912) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 1130534360702631992) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 8560226095687728234544) (lf 10134610055)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 9372081008709192351820) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501029) (lf 7305739392490930634764) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004497941) (lf 3441023) (lf 1153049061244076102) (lf 29139004497941)) (node (lf 134702322573477) (lf 138551887888456) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 828747553519894548) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 8707601874500905631764) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286299) (lf 963853888912908312) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 8264952078723155656732) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1130511269750145062) (lf 680011) (lf 680011)) (node (lf 139104664527037) (lf 9076680872263355498518) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26940786663461) (lf 1008901984982138926) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 7822284272944942678060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1130538759554515012) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 8781587017975575740452) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 1144019866924638272) (lf 15771984011) (lf 15771984011)) (node (lf 1663171) (lf 9297978767246163886132) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1130534362313244752) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3359067) (lf 8707755016679445807160) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 112161729380396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 1044920335097200652) (lf 59928820162573) (lf 59928820162573)) (node (lf 1040495) (lf 6493992582353198022670) (lf 1040495) (lf 1040495))) (node (node (lf 117110136316053) (lf 13087703092) (lf 9076870070726705397868) (lf 117110136316053)) (node (lf 30239992635415) (lf 7379400274593406222360) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 1130500273559961622) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086115580952630) (lf 8707691946493453205524) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 6509797401) (lf 963877533110681628) (lf 6509797401) (lf 6509797401)) (node (lf 2056363) (lf 954857684640038952) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130511270421233712) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002337) (lf 1153056754604359702) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1089541) (lf 3473719) (lf 8781695105466144456742) (lf 1089541)) (node (lf 130304007577771) (lf 1135030262339436640) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172896167502018) (lf 7896161325630509187124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3342697) (lf 1153055657374416952) (lf 112711552966797)) (node (lf 11879694508) (lf 100067638165556) (lf 11879694508) (lf 11879694508)) (node (lf 8117504253868195217548) (lf 1130494775464869902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944113) (lf 1153018271159943182) (lf 7449944113) (lf 7449944113))) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 7379562404179991855128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 140754333909014) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249001705) (lf 9076861015148939018260) (lf 17249001705) (lf 17249001705))) (node (node (lf 88255274414894044227608610) (lf 112161125400616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 900819985864507432) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 140754334122032) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 8781442902787499622436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 8560172052492199690288) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 138548666662936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 9371864829330008408128) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 7231862344203410636812) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 3187075) (lf 9076870048736472842308) (lf 1543675923)) (node (lf 64324987412501) (lf 139650191573046) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 1071934784895041550) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 1153051256509267982) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410071) (lf 774708756306296856) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 864776894657396764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510256201) (lf 1130533259848810532) (lf 6510256201) (lf 6510256201)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 918841537910636588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516143) (lf 1144030862041055272) (lf 516143) (lf 516143)) (node (lf 942181) (lf 891820488761327684) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 8781532974780047196196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8707908134668730171440) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 11677319208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 698139315498287116) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 8560172032700990390284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 109962102112323) (lf 9076870049835984470086) (lf 46732801187861)) (node (lf 134702591025317) (lf 123158993305676) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 7231871355800711905300) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946329101) (lf 1144003925751349272) (lf 1946329101) (lf 1946329101)) (node (lf 516139) (lf 7527136358968959959068) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 8707754997987748134934) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727649128487) (lf 954862087988478004) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557171377) (lf 7822338316140471222316) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990851) (lf 1130517868967493702) (lf 1990851) (lf 1990851)) (node (lf 3211553) (lf 8707908128071660404772) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 8707691956389057855526) (lf 1335429)) (node (lf 24741897609229) (lf 1008918477656555596) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943860034904130) (lf 7822284277342989189172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 140754334384208) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3539291) (lf 8560226100085774745656) (lf 24740957888523)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 1071941932861472780) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485231) (lf 7674584203072756809742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 13087801408) (lf 1153055660998295662) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 774702701744554008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 891797948437413910) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783975) (lf 7674728321559367811092) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 1134992876326379548) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 900815587817930792) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1130517867491098672) (lf 6241820701) (lf 6241820701)) (node (lf 141304358772929) (lf 7305658340891777351716) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 1153055656166457382) (lf 2483200005)) (node (lf 103915728511141) (lf 85772107743256) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 9298122882434240004148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3457393) (lf 9002902928456405270596) (lf 918828892453707914)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315529777) (lf 7305793436785970806798) (lf 7315529777) (lf 7315529777))) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 7822320290746845429784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1130500274499485732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248985273) (lf 6789140491931134230550) (lf 17248985273) (lf 17248985273))) (node (node (lf 99517413499013) (lf 117660831105064) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 1144019866924613672) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1130512370469748792) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 1153029268558086192) (lf 4764852231)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 5436416071) (lf 9371909865326282195008) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 8781388846397831544844) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3416479) (lf 8707800060372300988486) (lf 12013707411)) (node (lf 64324987297813) (lf 117660629778496) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 140754333843470) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 9002686729286012026900) (lf 2007157) (lf 2007157))) (node (node (lf 204821) (lf 864774695835664408) (lf 204821) (lf 204821)) (node (lf 101717107974297) (lf 963856087935942684) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145634376) (lf 1107975678689460260) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2072701) (lf 9076590800270807924758) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 1135014320024813612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130517868833275972) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 8560181053094384680996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10201645188) (lf 3457359) (lf 9003074054247129382960) (lf 10201645188)) (node (lf 97318524510351) (lf 13422362664) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 747682759690207244) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590605) (lf 1153035863212032012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371656237060) (lf 10469269532) (lf 1153056757825585222) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 123159530176596) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929188018558074372242) (lf 1130531059751780372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 7231916391796985692180) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990878240020267148) (lf 774708756574732316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 9298023790048298139676) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130533259983028262) (lf 1827019) (lf 1827019)) (node (lf 1720444884832141374) (lf 8560226081394077073430) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 57728185999397) (lf 864791194952532022) (lf 57728185999397) (lf 57728185999397)) (node (lf 869299194305118384) (lf 7896026214343152943150) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 9076861023945032040484) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 8560172046994641551398) (lf 1335431)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 7822320306140008218676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 8707908139066776682552) (lf 9887797112474035109892)) (node (lf 35737416622121) (lf 105564793733166) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082829) (lf 140747891376140) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 9002749776382260445198) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309060) (lf 13691543628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 7084324427007554584600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130531059885998102) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8707754996888236507156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 95668450738216) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 819754091852234792) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130533260654116912) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 8781397866791225835556) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1220741) (lf 3391803) (lf 7674674293757002055728) (lf 1220741)) (node (lf 130304812916909) (lf 98966247473176) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023060679) (lf 9298023804341949300790) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 140754334679156) (lf 16040911015) (lf 16040911015))) (node (node (lf 385039) (lf 3309941) (lf 8707800059272789360708) (lf 385039)) (node (lf 16308936883) (lf 139650057355316) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 1130512367651176462) (lf 7449698375) (lf 7449698375)) (node (lf 1657385143260282928) (lf 7674737325460087685134) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 963870386017198226) (lf 17046986878) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772813353) (lf 9371846792941266337816) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 1130511269615927332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153056760913526968) (lf 8781388851895389683734) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1026915284114751620) (lf 783720904101576748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 1135017065582231592) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 1130531062167699512) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178765) (lf 8707691955289546227748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1171591) (lf 3162439) (lf 8781541988576371720240) (lf 1171591)) (node (lf 61026184060967) (lf 109961632350236) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 8265105225299742343240) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 8560081960708442816524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 8707908146763358076998) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 112163608428616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 747682760227078164) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 7231862348601457147924) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462613) (lf 918841536568459288) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 7822194192156302082076) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 1130500274633703462) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 14020088513050138345532) (lf 9076626829067826954262) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 819750800901554310) (lf 900815593925050414) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325167) (lf 7896017206044386557996) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130533261996294212) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 9076689887159191650340) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13423018118) (lf 3424599) (lf 1153052358302613552) (lf 13423018118)) (node (lf 131403519221927) (lf 15033172008) (lf 131403519221927) (lf 131403519221927)) (node (lf 876619) (lf 828747552983023628) (lf 876619) (lf 876619)) (node (lf 1135037413930598604) (lf 6051198666989325418510) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626131) (lf 1335336) (lf 9003074071839315427408) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 138552827412566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 1130537656821645332) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260759) (lf 8707655917696434176020) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 188431) (lf 810737553593761820) (lf 188431) (lf 188431)) (node (lf 1564851) (lf 7822338307344378200092) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 9076843001849941131286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7181017131) (lf 1144014371850010678) (lf 7181017131) (lf 7181017131)) (node (lf 1153027620231119024) (lf 9371810776238875213870) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 1107994370387132486) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1153055656032239652) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 8707655927592038826022) (lf 155655)) (node (lf 15772000427) (lf 963875879145463872) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 7822239241346715402292) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1062963871671484496) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3277145) (lf 1153029269094957112) (lf 9597722763)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 8781325797102559870990) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108525703317) (lf 13087653934) (lf 9076861061328427384936) (lf 117108525703317)) (node (lf 31339772698647) (lf 6346382606463792283672) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 747682760361295894) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390102) (lf 7231952420594004721684) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 532505) (lf 918820090991370268) (lf 532505) (lf 532505)) (node (lf 1466523) (lf 864785690750451752) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 828759098861748272) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 1153052356557783062) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1153030367398641702) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 1144030862041055299) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111478853765) (lf 8265060178308352278580) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 1071986464089030764) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3211625) (lf 9076861034940148318264) (lf 112711552835723)) (node (lf 4362477613) (lf 123156980039726) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 738675560569667598) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 7231916388498450808846) (lf 7449976913) (lf 7449976913))) (node (node (lf 47832447000599) (lf 14228676692) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 9297942723055982067736) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667543) (lf 1130537656955863062) (lf 7986667543) (lf 7986667543)) (node (lf 17249001717) (lf 8707800032884510294036) (lf 17249001717) (lf 17249001717))) (node (node (lf 29140078370853) (lf 109962102112296) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107741) (lf 1008905279020367912) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1107982275759226928) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 7674638258362913259556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1153022671488221232) (lf 13221601413)) (node (lf 130304812884109) (lf 116558433779736) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035937878814244998) (lf 7822338327135587500096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 8707538819708075819020) (lf 1908841) (lf 1908841))) (node (node (lf 11678113926) (lf 3309943) (lf 9076843027138708570180) (lf 11678113926)) (node (lf 31339638579237) (lf 117659958689846) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754050555918) (lf 1062934733740933134) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679251) (lf 8781587005880947834894) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677910037) (lf 878287699444989976) (lf 1677910037) (lf 1677910037)) (node (lf 35737953542185) (lf 783712100156768284) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272585) (lf 1044925283906158628) (lf 6510272585) (lf 6510272585)) (node (lf 2056315) (lf 7305658333195195957270) (lf 2056315) (lf 2056315))) (node (node (lf 25841275035655) (lf 878307491996762156) (lf 25841275035655) (lf 25841275035655)) (node (lf 4228309039) (lf 1144026463994478632) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 1130537659237564472) (lf 140752589668560) (lf 140752589668560)) (node (lf 3358995) (lf 7674728330355460833316) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 8707800048277673082928) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 138548935098396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490512069) (lf 9371909876321398472788) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 8707691942095406694412) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190542357) (lf 3473791) (lf 8781713137456840015942) (lf 46731190542357)) (node (lf 134702322573461) (lf 139651399532616) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 1130504671472320532) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 8781388850795878055956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 1008895936929988632) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 9297969746852769595420) (lf 516157) (lf 516157)) (node (lf 1558312547454173258) (lf 891803996086911014) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9445872513900345131228) (lf 1153029266813255702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338833174565) (lf 1135002774548742190) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 8265006130714777223212) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 9002947946860493013028) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 7305739406784581795878) (lf 1106053)) (node (lf 8633859947400709554314) (lf 963880277192015939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 9371765743541136310324) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1098992668690514000) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3391835) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 116559775957036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 6789140487533087719438) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626117) (lf 12215148598) (lf 1153052362329145452) (lf 99516339626117)) (node (lf 65424633159703) (lf 7895909108658213191704) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 828747553654112278) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 8781478922788425629716) (lf 17114783987) (lf 17114783987))) (node (node (lf 6510092317) (lf 1008895937198424092) (lf 6510092317) (lf 6510092317)) (node (lf 2056347) (lf 963864884028997672) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 891809493645049904) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002305) (lf 6494001601647080685604) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 9076861025044543668262) (lf 1409392645)) (node (lf 95119232770189) (lf 1144037461594194016) (lf 95119232770189) (lf 95119232770189)) (node (lf 7822338331541218279556) (lf 8265096207105371308084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1108015261108060268) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3285391) (lf 7674737355146901635140) (lf 774704907278172292)) (node (lf 105564995961004) (lf 105565196386356) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707800064226900869260) (lf 792718756098211854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449747505) (lf 7305739393590442262542) (lf 7449747505) (lf 7449747505))) (node (node (lf 100615582834835) (lf 15033172003) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 7822284261949826400280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001657) (lf 1153051256911921172) (lf 17249001657) (lf 17249001657))) (node (node (lf 88255274378863047984037892) (lf 112163272884264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 918834384642424872) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 882806692436803640) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 9002803831672416895012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8707746005082144538672) (lf 1105927)) (node (lf 8707709976289488486540) (lf 139648178307096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 7896161332227578953792) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 7305649320498383061004) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570224147) (lf 3219847) (lf 1153052359644790852) (lf 5570224147)) (node (lf 31339638464533) (lf 109964048269376) (lf 31339638464533) (lf 31339638464533)) (node (lf 663629) (lf 1130534357884059662) (lf 663629) (lf 663629)) (node (lf 16577880275) (lf 1153052356020912142) (lf 16577880275) (lf 16577880275))) (node (node (lf 204823) (lf 783715955561054232) (lf 204823) (lf 204823)) (node (lf 11511056563710617518104) (lf 900805692213231644) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510256153) (lf 1071946881670430756) (lf 6510256153) (lf 6510256153)) (node (lf 2089211) (lf 6789194535126662774806) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952419553314) (lf 1008900885470511148) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341871) (lf 1144031961552699432) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 1130512371275055172) (lf 827427) (lf 827427)) (node (lf 3293461) (lf 9076680879959936892964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 8781695110963702595632) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 12080021544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 1130484879725854732) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 8560181039900245147660) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83418980732527781374738436) (lf 10939990040) (lf 1153052359779008582) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 138552156323916) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 936833944576983060) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 7305658332095684329492) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038557708) (lf 1143997876692082712) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 417835) (lf 7822284264148849655836) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1044926383417786406) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 8781541974282720559126) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728185999399) (lf 1008905283517022260) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197728441) (lf 8265060173910305767468) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (node (lf 3244321) (lf 8781695104366632828964) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 8781478932684030279718) (lf 1597573)) (node (lf 26941055082509) (lf 1135019264605519939) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926090784102505085681668) (lf 7896071253637961613364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1062977065811017832) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 3318163) (lf 8707800052675719594040) (lf 42334217674763)) (node (lf 26941189365801) (lf 139649520484396) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947084) (lf 1130534357749841932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 8560027918612425900046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309074) (lf 13423108168) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 918817891967893528) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 1130512368188047382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 8560172037099036901396) (lf 17114783959) (lf 17114783959))) (node (node (lf 319523) (lf 1144000075715338268) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 918829986595848232) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1044931880975925296) (lf 8389369933) (lf 8389369933)) (node (lf 17249050849) (lf 7674593222366639472676) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3309881) (lf 1153056755678101542) (lf 4630683653)) (node (lf 97318390243469) (lf 10200875032) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 9076689904751377694788) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 882790748645785614) (lf 7449747527) (lf 7449747527)) (node (lf 7047094321) (lf 8560172033800502018062) (lf 7047094321) (lf 7047094321))) (node (node (lf 118209782161559) (lf 16912769148) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7896107267041817853976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 828752501791981604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443580601) (lf 7305649325995941199894) (lf 16443580601) (lf 16443580601))) (node (node (lf 125906229502117) (lf 123156241842216) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 918844280247222312) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 936849887965347896) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7305739405685070168100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 7674737344151785357360) (lf 2617434119)) (node (lf 26941189349391) (lf 98966515908636) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874311) (lf 9298167925027583557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 1153011673955860492) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3441021) (lf 8781587036667273412678) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 123158187999296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 1130485979774369812) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415221) (lf 1153003977911222292) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825410069) (lf 878307490654584856) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 6641602571436743295004) (lf 12416639157) (lf 12416639157)) (node (lf 12691792315561036808216) (lf 1130538757407031332) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 14020088513050675347548) (lf 7305739397988488773654) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100617059360903) (lf 1144008874291871788) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 7379508371979579588652) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1044942876092203076) (lf 1925349) (lf 1925349)) (node (lf 3326231) (lf 8707755005684329529380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 109961364422788) (lf 3539279) (lf 9076861030542101807152) (lf 109961364422788)) (node (lf 131403519221931) (lf 13690830888) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044949476249747652) (lf 1130494775330652172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 9076861010750892507148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657363) (lf 10940022812) (lf 8707908152260916215888) (lf 86321931657363)) (node (lf 134702322458773) (lf 138552693194836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1062934734143586324) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 7305703368091958116372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651873428) (lf 878296495806578716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 9371810766343270563868) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1071947981182058534) (lf 2056415) (lf 2056415)) (node (lf 1720444884832075838) (lf 8781587010278994346006) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 57728186064937) (lf 900819991971561526) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595545776) (lf 7379562416274619760686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 1071965573368102982) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1153029267886997542) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 963886874261880899) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 8265042163909842763828) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 1099005862830047336) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121270128132100) (lf 3260771) (lf 8781695115361749106744) (lf 9887797121270128132100)) (node (lf 3288719401) (lf 109962840309806) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 140754333827084) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663150) (lf 9076536752677232869390) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7379472332187444281368) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 1062934734277804054) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 8781541973183208931348) (lf 16577650871) (lf 16577650871))) (node (node (lf 1368227) (lf 107214061027368) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 864790088797028392) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1071953478740197424) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124213952) (lf 1153012775078117412) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1351813) (lf 3473723) (lf 8560118009296671146032) (lf 1351813)) (node (lf 130304007577741) (lf 100065759117336) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 7896107283534492270646) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 140754334695542) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 3342709) (lf 9002947964452679057476) (lf 95667109314694)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 5033746447) (lf 936833944174329870) (lf 5033746447) (lf 5033746447)) (node (lf 1657385142991847472) (lf 8560181040999756775438) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7896026202252887867526) (lf 17046683715) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 8265060162915189489688) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 891802896575283236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999134904) (lf 9076536757075279380502) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1026919682161262724) (lf 878297596391964716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 1144024264971190312) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 1062950677531951160) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 8781478931584518651940) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3211591) (lf 9002902917461288992816) (lf 1237127)) (node (lf 61026184060943) (lf 112160655638556) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028805) (lf 9371909869724328706120) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 8707655913298387664908) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3359103) (lf 8781695123058330501190) (lf 1220629)) (node (lf 101716973740197) (lf 116561655005256) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423944) (lf 1130494775867523092) (lf 14027423944) (lf 14027423944)) (node (lf 13724936101521842143284) (lf 7305649324896429572116) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12416393367) (lf 954852741401444376) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703129) (lf 8264916049926136627228) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054011318296) (lf 828753601303609382) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 114852565098911132447113276) (lf 1153022669743390742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1035927981531652258) (lf 918829992434565166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1144019871287656622) (lf 8264952087519248678956) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 1071964473856475204) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1153030367264423972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13423018116) (lf 3490135) (lf 7305793459875714990136) (lf 13423018116)) (node (lf 131404458762415) (lf 16912449576) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 6493920524759159963662) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670547) (lf 1597480) (lf 9076861048134287851600) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 139652339056726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 1130538756333289492) (lf 5704818709) (lf 5704818709)) (node (lf 69826975260727) (lf 8781442893991406600212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 157234323701774) (lf 864776894858919964) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564843) (lf 8265060165114212745244) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1107976778201088038) (lf 1728667) (lf 1728667)) (node (lf 140204310388927) (lf 1153049058022850582) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3154468875) (lf 900825483422752832) (lf 3154468875) (lf 3154468875)) (node (lf 1153027620096901296) (lf 9371846805035894243374) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 6789194543922755797030) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p36093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e2942c0d302251a1e2ce85c08d071a1c2eb8682a507136c2cf84b4a5032364407c8b7101d49fe310864aa4fb3fac3938fe6a4f71c9c7f552798e4e145293bc1fb04d949d630c81c0a4e708745ed45098a121612938c74b0d1a47d2937c3d9065949b6069813aa4d717542eb869aa4d318442548686a4cf425484c86a5212d497e3a7869ea26f09b43a591369017497c40552658c2245fa931c6550f3219fa0d7c195006208740d75261810e02fa834c0870165419e83390690d4a4192914c3712452234292fc8d511c549763ce85c689330f5424c45c9881216742cf84348b8f17242b485c6a4b723ac421c371109e210a92cc8e51057232c415417982ca05e23bec77d24af0f5434d5255810e02c2929c16902ca02c2928c85f1173233c45c524f810e0302926c1a1040a00aa925ca35030a292a924c30903a5491e1ea83f4a48b095434e5243803a17c2920c2ab245548fe201805b087548f63fc88bb915e22ea91dc2b9072148e60258114a46f067c31e85f0a46b1a844525233830a2942918cdc7059e33f243cc8d7119621e2896c749225948be0208432a45b17c43a886cf0b0948ae528818314e548a6470883aa44f06548c781b2a44b0f041f2522387361d62910c58d0ead10662008418a43f233442e521d8ae2160c2564bad86122eb290dc195035d2dae5b5818716191d663a48758a433017c03b521782da294290ac1831481484e144869c8eaf1d243ab5211949204ac51f520f99e6051c02f8d1aa41b1d241d087588d971d44365520b880217e422e84188fef1f043fb4b4382aa13fc5a15209845a0e42365c6cb0b09481e16785fb006a06c2902c5f908be192a901c34d0ffe2334418520181a6045205cc47b0b16124a05ac0b5002202e28ffc5a5083e12b28fec74f0b6a1c8c3c251fb87ae1d3c38787930f0947e61d2866d0eb947ce2d991f28933080c155828e892b12542b18498a3ef1d342d386eb0edd47d62cb8667225947ce3a7879523e30f5c3c3476d8b561db208ec74d0ed61db4364860f0be1045e08b801302390ffe0058003091602721fec19d007e185c17681be80ff0ffc1b983fc80fb01fc007807ca3df017c03e47a78042006c06047a5801a1e9c3d244858cb2121224ec08b093a02ca8e3c06d23dd458e15591628013002400091c6a3df102c299863f089547b61ee8788a3d7183432851e98bf606ba8f3c19f063a078a3e7c3db0f051ebe3d787ce8a17141c28585848f57067c31b81e08f4720c441a87a30f56230445491e58e16173432551e38b4a12c28f0c6f30e81477e3fa8832a3af233445248878f56221c2ad4007800e00048eb834ca37f05948df51dd81a604fa3c4c74f0f11476e4578834a3b310240ce804d0055475e07987cb1065129e30884a7086947568ea864a906f001c00088368f97233c3e548bd8f5e22f2665cccf199616128eac7f5114d474e30c804d0861474644b8858906f03cc41b855aa39f220c3fac8cf0fe9473623487fd8c6a46ea3d9c7b30ff91f4644580ef0f661f428e5c1690121472613c82730721471e2ad918b0835471645491c3915e221a8e0c08f018146fe2c2837b02f546f62058444a377102c22351b78c76190c1455135881646da3f3c7b70fcd21d689a8874a373195434c51b78c86111a8dac64103c546ce0698138a0bb1a9482e51b189b6170288dc5a3223546be1db8176a35b03ec085802a82ef16a40bb51ab8b4a144a8d4c40b0895469e2058643089546960b29192a347167c26d84aca34321543e0c8c30f81467e1d783faa33b16a4083851aa32305948c8487191c221c28cdc8570f9b22bc3e651898b3e12b241bd1890f95209641b83508f771eec41251998e9a1db28cbc8cf10a5465632181e290f7238443d47b78f6e21d243fc8d5101521f644c887e8f6b1ed443e518182ca46028c9c5ad23230eb40bc518f90b2225c3fd518d8ab6462e4299189919e220a88ec5ad2239447e2e9911f10a146062d791808f071d3c3c15187801200042fc84190c96461642988cf114d460e0b480c0a3030eec0bc517f8caa19fa8bec8df0d7945ee41188cb11ad45e631c8698a2ef17842f38698a2eb17542eb8698a2e71ee446d51718d1a45948b7c6bf11bf237c47088b0a2db1d2c346916ba29219a446c91698d7a22d63db88b4a2930e8c8a45167a24a23428b2c74b0d1a1dca8b1c3ab07e945861af9122a2bf0e14149515d8342068c1c8515b8406093a8acc7ff119a21428abc377052545562408584a2a71d341dc867b0edd44f63a4913ca2a3017403c801101811f6646a87d8a29f450c1f2482191aa20828a6c40d081e1612895c91b122e00aa360d12b0d81452e3348224a293166c334875ca28f0ae48a2c20307620e428a1c8d3109145061d98105223144fe0bc81750766046289ec59b0eb544ee30a84328d4323343ff469f8d3e177c35040c5818a0064063513991d60f94426c7bb109920763dd881c8eef1d2c3bb489b8f46226c2e95137a2661dda89ac8b711cd44ce4738819916e2062898c10d02c5204e4708812a25f13ac28a512d8d7a1d74895c8b311a72354469512980ba03023f1c8e10fc5449e47487e991321fa2892c8e111bd448e1d483f4a2430ec4125511f919a226a88ec165015a446e1db81788f731ee43ef417782ca041c0bb511982ca05da88bc47f0955) (ReplayFast.packedGroup 6 0x17cc7f38fe30b6e3fac383870b0ec21dc4182879f03c607741ea85df22c619fa93ecfb91dc2146c310934f1f2e07bc93e8f390a4a052293ec51b08b23ee49a78f9703de4bb47f4930d119a2294992927ca61b065c28d862108061ffc42e81d3261a10ea9aac6390caa17c29a7c51b08b23b843108403033e01849a78fe90c824d5479c852508762184975c8af0faa4bac99053559dc24d3c7f4935380c246d29a8c037240a4614953534f8a36116429192cd10ba2334440855b09fe3f1c020934d80c201d29a5c1ef24924d2691a864aa68f01d400880c2a36b067c19591b4a547100c95147a38c420c2c29487a3069d4d163d2885ea68701bc3218f39267f4cfc0f047d78fae04b29a0c27b01890c7e0cf831ea54f10042fc92a6a67f09ec963533d8a462eea934d2690ec23faa997c403265d001e6a28d4309ee001c169850b1fcd4cee365858501b213d2934c23f24d14ce611f82b28a1b01bc8d345098a1a1422996c51b265a192a8f2c61f23c9106e200841aa66f065c0e942e9832e188c174408d8cae023296ac1dd04f609f496a53358c46065c0e98807108a479645688c923c94cce3d192daa653067c99453319fce1cd47f5532f8a4a10ea996c5f724f94ac60cb92b0a6571ab47f25329863a4652993c06923514c962fb927e863f190418f5323a30a49fa990c0cd029604b2988c16126214c7e205806d0a66112298ec05702914ad62d285149fc318d498d451ba56a3f8431a851b089a4c6e2058063088d4c5e3188650a56b3f4c98d805d1d2a3f8495a93171fa54c6e7e9851b089a11447e39319808201e295ac63125694c5e28d84511f8e3f84226860b0ca14c5630085030db94c4e01080c8a62300f403d483b91c220ec1b852bf819a052c27f803701e5146e95f851a84ef09dc1c8530f824e10ea986c51d060a04f2985c5e70d394a8e294830b25454c1618392d2a5ff466c07752e188022cda28dcfe10a364b5e205863508da111a965c19f23294b2638f83329653056c03d451b9fc24b5c7e992ff165219342398fc725923e5c9658fb88a2f145c2b5851aa5933ee40ac819f03c60cac7f485230c560c14964840326122cde27f80370ab6220c44488cf112e214c463841b0b9a1c2a594cfd325fe4b247dc8b371f2e01ec01e8ee102ae2ca439492e11fd14bb602d92ec966f3f4c0cf863703c601ec1958041007a3fa47e38ee10a4613fc0ab8b35166e13ac28985690a694b267dc92c91f2e4b2e96592e18c5e016c291830925c24b32964cfb9033e18dc0f181e106560c9c09b8fe90a464b247d3930514f54b864318897118e1c2c36292e0a6133b84983c03d00e92c861f182a51662458c59052ff9fa63ce497f85251f7205442398fc700b2100c9838f970c5e10ec42e88cd1102156c27e92e0a60f4bfc7e98f390a4a3ee4326819f03c6078497e83d914f64c147d387ab258d4c161f182a515aa458c5485303819a13fc096855b0faf1f5c422888aa5ff3ce47dc814d1e723f4c97f8f971f720c1c31780590806149421d8861115e1f5409680cd1dc24c0601e807896533b847dc8fe705fe0b4c59452ff8c6e067c0f18f391fa6149457092fd8e3e14ea97dc03d25f3055477052b38a3a148c959813e81df00cc06684ff02da03ba97bc40908654bd613a843aa5e716a40ba52f18bae1a72977c38505111f4e1bb82888b9f00dc27f80cd083604b442888cd0fa5172e2e785cb05d30c1c0e9422d8812011c11642e185d20b841c852eda59a09d4924c19724914b66184830725b23fa288fc85309fe233c441855e8ca7194c88f52e790b24b9c38447ab84f61eaa95ec5e30bca00aa13ad2bd10c508b62548430811b09d4116808d041d4bae18281e286531c3c2f84325864a0ca41c852e988ca1942904c51d08952276467889d0ba51d9633e86810eca4822973c897118d4b960cf81e2917b22f442c48c1919a2302971c71f08954b867f387331fd549263169248a5bf1954340431f863e078a96ec6550d3947760ae91dca5b70f8c1a752d98a663ce23bdc77b0d3d4b5e39c8fea8e1b082c1c847098e1a174438452c9a59209ec96acfe509823a52969c1970c5e074a968c63723cd4b3e12a80c8a5974b2c7f452cd880618ac291843aa5971cb47f552c984fa1eaa963c17d1d294b0e96183f31fd54b1614080c4a587065c1588feb04aa0754187872f1fd1480e901929aa583188c183929b246a4ae2115c23b04560e4295fc05d1d2a017c0be8f38a57b225c40252bb8aea12aa95cc5f50c954ade90f88a4a56b13047f252b386423fa2958c25d03a14abe0cb86230ba548be200860109fa106a29ec40b08ce48ba29dc53b0ae614f2956c06f22694aae2758538a5531b2430a85f0a54f13fc20d52a3a53e4a8c096513b881244ea952c30f25354a8e9488860a543149459b529f8c5614a421d43358c7e018c224433386660df419a529d807641a2903c195240d4a6e0cb9294a533004c0078138a52f003c09d52958c46015c0e944438816110a0a4c197019a052418381d3025a4a4e4019291915e1f52947c069088d0c0e38b871902790bfe181837505fd4a362ce928b8b6217028cac06f23294a2608385a90a29306e26d868697ab4a2460d83a517a94a261cd8395072e2f820a0c03b00ea0064059413d8282006c09e47cf8e321f3a943c19d008a)) (q (ReplayFast.packedGroup 6 0x146c7cb862303de35143848f97011a102c005805f088a4b6428d81ef10b2002c0ad8ee1011a102c02f84450262111c2ea85e50a62010429e84310056120400347099f2e0234205800b00be111496c851b03de111c2ea851d238e3fa43119249266a201c3ff845f108a23347e3888b119220c429e870b0e120d3c27b86c50ee20f842ac8fe71fd616dc4294b0d8016057c02f8d430a3601ec988804100763b847e38e5109fe117c0b68b3525e62c326a2c07b008200f47e38ee1166f117c9a848599f8e117c79c48538dd61e7a345c15f23dd0236046800b0897017c01e831b82b601d2046c08d1f2e190c28d84671f8e1134205800b00be3b8427f920110a6233c4419208811b119c7e3844d011a00f40058f390633017c03a408d8016471c7f4851b0c46065c34584671f8e1004226840b00be350c6a28ee124024d4459b885903de07b428e88971f723e9c22588050bca18ec7f286a51fc64a4c0ea80531d2a46d4046831b063249a41c8529384aa4a4a0e9c623032e4d240e95293889a146c2338fc70c463b849a881ed1f4e07bc7dc91b506b60ac2345c3050d164b2c7cb470185ce0e42345c44d08ce3f1c79c868b1dc20c14005805f23651a2e00591c71fd211342338fc70a3617e4200840b00be13fc900885910a6225c46788a11106156c28e870108964abc31d868b1fc946d679c851b0016017c27f920110a6233c44180750ab6004c8da4f398a36188c005815b02be3b847dc81ef26a1094e030819f04f60782126c24d06ee094a005c51b1e724a4c0288e950016067c03080591fa6190c93e81e0a5273ce4005819f0122018432181e1258e002c28d927d84f60a1c9958fa68293119c8dd400b9e72053c79c8f970292002a3ead22f2316157a0a4c0570122018c0a4930900ae02440a480630faa01d20a4c51b00ae02440a484671f8e10042268063032e058477080cd240200dc42888cd0f420034040817d01823a5293dc0632351465602b819726424a4c94a41498292058477087d500ae0244456c06300f11f56020803b0faa3f1c97f8e508fab146c01680411f8e117c953414980ae02440318149061e3fa419ac63f2375052602b8091066a018c28d931100f63b840208fc7080217e422f85ce80173ce47cb80570122018c205851b0c463ee445681ef060e113494d8801100e1ffc40188cf108a233445787bf111620c43ea815108be0d3c1a68fc7058a010419a8149025a3b8406580030016062c0c1855909ee10bc29e811b090e177404e802b014a394219ac40b066922b679c80910816146c7dc8151232a3e5c0cb862303de0c1c94a8807108a222c45692050c963f1c2f984670a7a13dc2ad83358a3a149c19a8fe8a32b46540cf9343012149a628d86a51fc63fac11e83f10565091e1238390a32b146c7dc8fa703ee0244321819f1e7205448ca830524d23fa430f8527266549a6031840b25c54826904855aa40300dc95351ed80c6475e31d91baa327187c9a492a4918f195433e409181224be44638f39007a017c0489147828a01d2496c62123da475c93f48c7829e0242116c611045921760cb8621080649fc45288cd0ffe217498781d290830f648a347df8fbe0dc444c88408f470b1408c470780c20c7a253c845100d0246048851b1fa618842018459094e05840ad8fb91e72149421d8863112e20143838f9705d307bc17447078122129c7e9815b1e72149428d84590c42100c21d8feb10c6225c45581611f721e8c3838fa68f4701840cf8091094e056c79c87a30c824cfa3d1c061033e146c7e984590122129c0ad8f390a4a1884201843b10ba2334440855b09ee157401e86471a8614ec0be81851d2a09ec0f082b124c201e44968a630baa464c21a84768e0f146c22c81f707c64c943d18fe70e4e3fa2253c8c70a363f4c22c86210806129c9008f390a4a10ec4318897100a1c1c9618fa68e0f146c0f692a50e0d4806253851b1fa61164048803d0c42100c02f80d3256610ec42e88cd1102156c27b811906ae46ca41ac56b0a69129e463851b1fa6116431084031f7207bc2538f390a4a4bd417444a79f723f4c28d8459118e07bc048803d0c42350c02f80d3106a3e9c8f688cd114a481499292b91f8e3f9c7f1840924d2143c253913f240147b60cb84030ffe21748f681d2906b0244069805f1f723f4c28d8459118e07bc9768fe90c42100c41a932ca3db10ec18291b58a3a04fa463cf9700c24c1c0484835914a22a446688af10ba20d421d851d027e0c1496d46c382da0272048cfd301223b8436187079fd21cbc7f546c38a36116429192cd10ba2334440855b0a024cc20f1c5b523d902467e980911f2e146c7dc81ef1dc2078c7f382ff05a629ba0f1c51b08b207bc976927b1fd102467e9851b1f72116477086210806067c03080911e72033429292a308763fa4430864125d50246030819f1fa649f428d8fb908b23b843108d451a86078c0fb91b51f4e3fa429192cd10c6217444b88cd118e22042ad84f70a0213fc7f58fe71f8e18542048041086a1c1c1828327064604bc385802b0d86024415882ad07e249341c84091890210240cf81d904fa09cc13d85f1012212a432e47078a3607dc7d38061033e4b547e941e380c2067c28d84590c4246d47f48523259a218c42e8897119a22ac46388810c964c9495c855d0b9a) (q (ReplayFast.packedGroup 6 0x38400385b9000e12e47db81ef14fa497415982b1099e29dc88e924081c3001c03180e1263e3a2a070c063000e038474b86ab26763a6a174c05705d103869608c5d00c6113400392a711c2038425d91a90c7605f479e40e180c649b407043ff85de1442070c063116e1004029819709763fbc8d4863b1dce395401b884f0106214442a87a10f820ffc07084d3223d25a62dc8155223d238662e8063089a001c0af816100a612ec8d4863f0c763b9c79e8ff9061e149c4704945928a446c4b447d18fa2157a953cc5d08ce018c9538006a67f0f541fc511fa23e213a99dc63b23514cd6187852723294b0662e846700c611340038fcd80a612ec7f791a90c7e18ec7fc8fcd25823efa999c59d0a254cc635b8fa30bf2464c7d8872f1f654cb63938fb2a6571adc7d1862300a617e49028b3703a6229418286a123ea3ccc8ee8ed89d330c140e98feb0bea18e474c86550e321a62992c59f09554c7e25d91a90c763e72987c8a524fd3fbe25d91a90c763fba986c5f903a54c268cb88a724094a9e25d91a90c763f32080c10101b94a862fb864aa3df00cc8f751638972001a7e9c601083531769538fd31d06458c62e92951d26053c9508e82a60b096c0e8530380824bfe3058430a5f712e47ca52f98c4618bc7ea52f5830a062c52e8acf25670eb488c4c5da52a4a9c7498fd31d0614949599163000e16e462e85c723a63faa959d29522c605147e98007254e3a0c9598e969e7f148c79f52f388764bae43091c30ab94b8e0308078a5b7067c31e92e500564b6615f80dc9fd31cdc28a4f919fd23eec7c881ed1f414b562d68174a5a715d42e052d180c23f92963c0511f8a393c76f8f95080200cc04180cd01de065c59952c38a4a149c7ee52c18bf2232a959ce93255f01642928621087621848e185b90ab94aa6218842f0c2a1452953d2951fa6001c25c92a382fa3cda94fce4f02da3b7a7ecc4bb09723f6294dc50f22754a5603191bca527018c7cb528f8c6e194293ec4b91fa949d624091caa4d334fc6a08584801b4a44006520b82fa3cea904c30706123cfa903d33724031eb440251e98c0e194289ec05f02753f4e7e9805f23d23e5c8e3803d007644f40034fd380be47a47cb91c700823f4c00351fd9f2a3edc0f58fa4a3d347e400391c7008200ec8f4803d227947a602f91e8a3f3017c8de51e9a37a47a47ea845d1f8947d6029825b0c4607428f8c6b70d5e3fba8f7c48b24151b263a286c90e8547a622b844f1f91479e3088430a3a718c4328879122e9471e02f8078a36b45d498b516b8d6e3a5a8b1c4d1000d454e3ce807ea29718c48dc51498f22171a89fc6b11fad44f689f84b91cfa44f4720513f9c9e3b7c89ec5b902da2b8c52e911b8b4605d27f5c4b9096e3a6a7f4cfe71f5207ac7cc4fe783de07dc7c74fe584fa3f8e31e81e09fa7116c22a8fc49f8f3e9435b8fd496671f340064b119666060c5884fb98e6601fa7d3c64308913e5e31a84488867016c21947658c1e1d922e7c14b0b9d3ce68a6933a91c3052c98140c780ca031a46ac74923e9233e0b2913e919b1d248b548cb8c464d2a077c15501dd23160f792c091870e948a544458812111245bc03b00e922be02e80749147116499245cb80ae172a450c4092551227e201929e9133016c9824897832a47a244ac74923f102e626680b88ebf1d243af41ad832a06b20d9c195036506c60ca81b0882b100420a44178802105a20ec401083907560cb81d4839b065c0e6443b880610ea0e8c19703a1073e0cb81ce8ef31d2c3bc47758e961dd23b9c74b0ee521b63a491488eb71d243ad475d8e921d72427c45f24011fae42787ea8fc3213c3f0483d913220f2422c89910d91ec642287b09073211441c47ad912e1eb2444c8971111218e44b88628fe3225c3f847c5912e1f12435c8b710d5208e46588228f8f23543e347a991aa1ea2434c8d510d120fe470883e81a32384068482791c2209a449c8af11891fbe46187ee8f7f233c3df47a1919a1e822e9c8a30ba5224645085d2911f227c2e94567912a159a446c8910acd20fe4468566907b224c2b347c7911e159a1b8c83f06e11ea641e837081a31f1c068400d8f5200323d0c7a100191eb63d6800c8f631ec40064ee18bce19fa74ac16525e5394602d92d29a8b102c94745ff833a49d20d7c5ff035d121620684848edb1d343b64d4383ea481a59ac3d522c52c363a791f0919301ac8f3485982ca446a06ec16701b91b4e3a886d2841f068410747818e9e1e023c2c74f0f091e1e3a7878683c3067c0f041df833e077a0b9c16502e505d60b2817482f705940bd41c1833a07020dfc19d037d06ee0ce81ba837b06740de41dd833e0772217c409085d10d620484348cbb1d4c32e476b8e9a1daa3b4c74d0ed11d9e3a687668893102c22442c383460b0a27ac40f09e906e60ce81b88edf1d343b74853874e44f2218c409086110b6204842c900f18fc98f47ff80d64b423d5c0670f551c261ed91fc8a6310248e9451b8b56454a219c40908b24b4c0e988070be62114219888b09ee157a223c05500b63a2a222c4a1086102461c2837f065d023601585e303c1002e2758534800f001c7e9809100b63e5c005851b00aa3a5402f927d018d001e00381450016017c97d8074800f0234005805f226a02340038b0d1f71001e005808d00be) (ReplayFast.packedGroup 6 0xdc20081970d163e04066805701de1f243d787cd0f421fec42b921b012e107279ec05d089a11b420d8f3d21d1317602e8079089a3172748c04108e601e2745ce8f1cee3a7c7418f2d00ba2cdc864804100f211c487f816d0b72294488d8a7c9d07017401e807900ea11340a2815b18ba3e04864847108ce11cc87f90e9255e441a62ec05d115e3a2c88387ab205e01e4236847521d23a0c0438c5d10a23cfc796815b1f0214ec2928e911fb70ce4199830717613cfe01b84ff082e106c2438605253a08dc7fa4e9f8c3a188c129902e9d173a3c7458e839d0643fa745ce8b21d2017423580789d1722bc3108e9f243e0a147458f809e7b31744284f35820a0ecc2d691189d3f17e49874e9182c2429a747c05d249d3a2e0ad8b371e593a0e26584111d1512d687f90c9096a3a0c01d8e8b9cee12bc2458a769d0743fc86484b51d96014c2fc86231d06429c9868b370c960c1c79688a71f02056c8cb91ef116e39da3d1c039083606c427b87a29d073b2c03a815f12d305f47c044b583d207bc7fa90a7007e25a4796816100e912be257856d096939f601b8fda98bb18bc02d86a1259e0742590c2871fc5227e2928f3e850b016499742478dc217c204ec247013a317422680071d163a4c79a8e911d06016429282850e0e3a7c44f886125223fac030863d25ca0c1499093071cf90a161238e8b1d263a447418525000e027479a8e8f02a23fac58d8e8f00c218f496881e11d1a0a145904e978d8a48bc385889310ad3a4679a82471d163a4c04e8c5d000e4d4c74f862b00c211342918fef1d2e18dc23987ff25ca3a44747830502b24b8479e4fefa6a63a7c29180611fd618f496892e51d1a0c74747815903ee2c6a79ac2471e6a3a0c7458e93013a0184003852514f63fac31e92d103c24b947468285054a0aa45488ad507563f661ac83f49e6b091c7458e93013a001c0af93531d1e3a7c2dc852315f63fac2e3879d25a22b541f18e8c8467149479a420f872208cc32b820e9faf1adc3558fac9f9b0ae417c4fc78c8207827ddc20b0be13cc630787449133037401548858de61bc421a4247a2c6091a287c50f08691fbe2ef867c841f02241074247813a3cc47458fd50fde091c7db47ef8ffe4a8a123ce8b048e4a8a3e8c72d0b8d091e798800718ba16e47458159048e02747ea806108e61f447e24247813a3cc444c800718ba16e47458fd50c6e018497281e107b211cc7e2824707c63edc39c8fde848f113400392a3028a350469f815b06463b7c27f80370abe47744428487091612243f78e4f1fae064c0b580b50466091a798c0070d6e226274ed2c31e6d226604e80611132001c04e80611fca3f64745c50d013922668d38fa4888f07ac44c409d800e317422684471d1602747468e9d1d261adc74b8ea10e721cb47478e9f03d64bb274ece8d08da45aa720c6f30a21111e8b1844691c318c496e4447800e111c7ca8063263d1e962b98512888f31743d2846d2546317422387a508da017c720815511c1390602f8c5d08da11cc7e280070b721f4622687d111c349b476f47d189fe00dc26791dc8f4b1e9404e8c5d089a001c7e3806308ce1f44470920b26624caa3e8c05f013a3174226800708ce1f44470c4bb1fde46a40f6863b1f591f4608f800726563fba3d2c09d18ba11340038fc700c6119c7e64447800e12e462e8007088e01c498f8f94888f31740398145013a1134003819700a6111c0af816111c211b423985b91e6e3b7c7e292c7019a13fc01b84010fa247742af816b090e220c05880810f49238604e80071f8e23849534447800e111c2368fa50b723edc8fe83e31d39111e0038f911f8e119c2238007089a39047d48fbb07c616e474eca7324ba29f2720c0530c461adc59b85f91f423b640e9815b060e3cca223cfa30d6e3f22070c5251e61027662e80e108da02747458e93088e18bc7204e9989fe052c2ad4e4198ba11b4749844d000e390474185251d323b9c21d4e41800e31742dc84731d2211b4749844d00be3a7445b8e410066122c7fc805f23ba13fc79e51dd8abe462c20b4e9d828a056c73e803709fe157c4418881232e487c91792cd1d3a1ca474f51a19dce3a6204ed16301393f6e27f84169d3316e40a7855c8ec70954156409d98ba038423684731f8a1134003809d0b721d8c8ee88b68ec7051474c8edf006e13fc2af8883232e48bc20d84171fb617f42438fd7047e0acc05a8683075a1d8c88c409d98ba038423684731f8a11340038e4f0916020c04e91a1007a01d48eec05f2545468672780830916027474cc15b2545027672780331dbe4a7c27f809d2342105a4a2c3db0721038607089451d163a5c74992f9088e317422680070b723a64741814f0a4a4bca773d1c310c13a6602f80070b7231742268feb1d323a3c0af88b71c823b9c7fcc1551e7b49b473e4ee79dce3a7c966852325d53b9e19091dd027e1cac73e80cb1d3a00bc0b685010fa13a6600385b918ba11340f792ed1d3e18e40f78c5d089a001c74c8a7d0b8e1e4472ad1770e492516070800725f6038497c89451ca93a6e2d08766928b3a6c00384b92546017c45b926d0972393c04185b9253e3b7c0aa802f128a014c0cb80bd027604f406583050f5a20140ea4e9b800e057c25c8f371d363f74961830f06ba2b1a74dc72f1fbd3956070800724fa)))) (q (q (ReplayFast.packedGroup 6 0x28ea95fc83b10120892922d24503a14ac62f0930aa55f01140de41bb8c2e06ea953c60b25d1490630c9240a3bb01248ee47a38c0a1e8a366c6cd058539f630c804d1cf94a7e024861705ee06fa94dc047085d4a462fd902e890b186402684348117022c242527f81a60bac08c527d85da06fa920c04d25ed48d690f8284888b182c2378444a417012c94d4445808e11128fec49710d622328efc6292561477630691d585d606fa8d0c2d1234143a631a90e8a343180c0d8510d88de1942883c47f0cb943fe8ef834ca1d311a46a240c384f6030a864c6350ca1429e32181e0a0ef1134328502f8062085c90d4ff580ae0c1c99b4f818c2e06fa718c03908a638c40d84f2d8ad214e2765c3b122b53a7e09880dc9d17017c741c15f00f539de0f69305246a4812718c7f5114e49fa3d7c5730b81093642d87b30361003600690770f5e3b2c8748e311d163fd4126802d008200f401d90c91e5a39dc22884ff042e4442126c7af1d9643a47458e9f220e3fd402f800d20ee3a0c226845508a201dc87f90c902b6182c97b8f2d088a39dc1268e95042e3cfe0b68a529d071ebc76590e91d163a7c8838ff51d0618148864e839d3e441c7fa8e3100be3a0c7c0902f2192034c01c8f2d1e7e466a741cff51c62003483b82c5063205140ad815f1e5a429c01a83e31d0606c28cdc4ff083540be718805f1f02432401c902f1e7f216c3d981b100ea056c0af8f3ea21b3e04864502f8072106c27b84ff1e5a056c08c4f8180be3a4279fd0a7059e3cb274fcff50c423a7c0069077005a010401e803b21923cb473b84ff042e3cfa745cecb21d21ebc74591070c4200fc74fce3100be003483b807900ea056c7968b37219211c474f4e8b807e1ebc718805f1d22183403a90c9037e056c79684ff14f21bcc28b4e3180be003483b8e311c5e3e047fa803f1ff2429c0fb81eb1d153e060f981e503e2441c81787ff214d3cfe0f9845f22213b2e3d7800d20ee443402f800d20ee25a476591069e7b0b3c6a18e83a3be0d424b4c05f0ff91ebe7c087af12d23a0a765c6ad1e7d31762928455087525a64b48ecb1e7a31728b5c03f04994446302921b231e106a62ec05d0126003483b8079008200fc8648ff5049a085c62e8a8a9e7b003483b8f3d21d24436236846b1d3e441a79ecf8112d23b2c21b85250a7629ec8868f3d220d4436049847308ea432487f84af09162baa79ec05d001a41dc0f6902f16421ab48864e9f8d6e43fa745d107205e18dc3068e7da5ca07840df884103791d8e30c81be896b2b840928a42812f0eac1fa837f049d003625a902f25a2443404b8ecb001a3cf2096c04108e201e2063c6190379003625a902f25a24434030800d1cee00ec03c846d08d6441c35590fe801b12d481792cb060a018474f8f2d012e3b2c041802f018e11ac7d3807900fa1474020803f028a04dc8648ff51f0210040ca8051019a003409640c7812e3b2c87f80c7096b025c76584b5220e1d8c23a846d1d152cce11b81bc8ec71d8c02f8b3300f21a2c01f90a71fea079c53a47639cfa3e0225acb331d3e3cb404b86230ec607bc0f490a71fea0ff401f91110a0212d48748ff91f02052c8b1c2850a4a221e4438860912f0334041802f112d3fe602f815f00e912d6031807908ce11ac25a489788064d1414247638c462ccc04b8ecb1d3e3cb43b18ff5007e2cdc8648619037a08dc11a8e771e5a05cc90b47638c46014c01a85fb1ff2225c108864b114a1a843b181d09ff3188c8ea4e8b9d1643a27f7c03f03712cce2268b33220e116422f90e921923f8e03193189e7f475c8864b33889a025c7658053032e3a7c7968f3f2192114427f90e900c618d403c8651007e00ec3048ff51cee444428b82d501062ccc7c0868b05fe2ad2599c0370802033459992be9e7f113404b8ecb0c163a4498b8063221a3cf626090e89d3f00f473e8f810637017c18d4e8b897243fa73ec0970f5f05f476545cf80c611b403c40ef80c64b5a063d02f25a212ec886409780ba03bc86480411d2201e403a9107089a11c42338e9f21fe43a404b8f2d02b63e0429291a10509025e02e80ef21923a3c73b804100f2119c874847121fe025c7c0853b0a4a037c2dc816d15f6446c531409780ba025c07790c91d22441c020807502be429c0f7902f04f6031a077c05d1cfa429c2e7807502c2057c7968f810f5e215c3e680ef1d073a3c73b47af9cfa429c02e85cf00ea058479684ff006e3a0c226884f0836441c30287af1fe9173e2e7902f1d06025c02e8011007e3fd40f4910708da11d487490ff096e030c140910c8b9f39f48538e83089a01743d5825304f6441c32181dd0bf243a4182831d1f024d1c02c840102c23cb429285ce9cfb025c79e8ff50f5e441c0f79341205d1ebe02e803f00ea3a0c226841108da11d430690e921fe06f40df8237058a39dc257848b0f5e3cb40ad8f810a76149457547af8066051427f8e7d0f5e215a741c09700ba01e4016803f007a00ec7fa8f2d1cee18147418e8b214e3cf60fa81e7220e1eac8174e8b8d163e0427f80ef2336106a741c05d18bb117c883845b08a243fc8e690e88f93121c26f409780ba3a0c7968e8b220e1eac8178e91219200dc27f8c5d002200fc01d8ff51cee181479e807d028a025c85382cf03621fe43d7c7cd02da03d204bc60509fe) (ReplayFast.packedGroup 6 0x13d2a08c29b272550061d483f8a24f49643bc4b3d82561de458fd12702fd099e25a82670f321e743c98b1f03122b8a59dc09328012ce641d880904412c7e58f8b3b16722cf4a06c3a50b1a501e3348a4387a24f72133ca75096a2a2c1528a43280e0eb49c2940d04ce2b023f3c3cd017a1a4423d84cf0fcd099e1d68179281e446406f8093068a048ca058267153e2ac41ea881786c20fe2133c3c903f6071440b8266a81f197c334919915c9099e05e8266902f205440b887f10564fcc1b48310a81b06242d18ae280d701ac0ee540b873a0adc19e81a705ae203411354098e321e12a03ca430302297240dc7e9103545ee8bd82d8a2e74fc48b9816ea80b16749ad5403854a069c110836f05b1500606f8172a7ff21b49fec8d1224a4fee1e593a6a7f30eb41fc53f786da4e9a408c8110f7205ba9fac6170c261dba9f9c1fb053608929f8c66d0b2e1d7a9f7c3bb23314fb633493dea7d716cc3c885c2912b165c44a53e9877605da406c82310194f9e26e8006a7cb11ec24b53e38f2e4daa9f0c60f25bd4f7e1e293cea7bb1d749d6d3ad11a14f6e06f93b6a4df075c9374775878a1dd29ecc34724494f5e32a860f0cf93f661e98fd8a2a70d948a953d587421b643ad53d387562dec9c84b4f87561e645bd44b5969e12d456753d191a244949e453cd88f620fa9e4c3d1274d12d60c184b514b94f1e1a393cca7870f9442393ada24a4e9a9cec5750961246e30892f6922f20f446d44b583060edc9e285a3270e44649e88105278612d456082b706764f249ce8ae4896b060c25a93c5270e4f441db85a3223204148d78adf2786447448b891b275a037c1e193c7056a4e1c0998add0b220e540308a7524de0d1c54f829d273a2b948a7875aa78f4f0c9e98a74a7871b549e393c315c94f4e1a3839505b6208442493cd85520f929e2c18b15c512d69e2818b096a2b8a5b0c2b7276d12d69e29387278a060c25a93cd056e4f441b18b60a7a30edc2d19119020a2ac29e6c3632799450e1f291430eb94f369e28183279a297457283b727394f3e346917ca79b0ce49e393c8a797199c3ac53c994ba2ac41db911d235e168c88c8add15be037c2c8937ca78f297455891af0db22b7a9e2cb4f159d4f0e1dc87970b421daa9e0c75d277f4d2424853bd8e0a0c549ddd2590ee94e763cb939ca77311ec24853b78db24df29dac10d0a29237e46f86b8a767168c9d653b18b661e342e153af8cce12429d6c8592232010c05180f700554df61d0937d0eb54e8e30a8430965b18f40ef487191a221c426244b5969e12d4596938706ba2b02596d3a316594eae8928776a75313bc06e53a78d1a1dda9d1c35d186d4e361eb85b307f21cac3c24b4fa71a2d3c573939f87ae1e4c9cf46c18d821d5a9cfc3ab24430d941fc4b7987ae0eac3c78b7b07f52d3e9c683ab273e4e8c59a8b4f052a2de43cc8b7b22d32b8c0c28a5c96f746042d7823f23312de657183d1030a2a7c5728a5d0d1e44743bb8add11ce135c3339168969f2cd454f807f0f320f44347877711c6234c5718185274e2d3c5bc8ae50cce2b725bcc07f0f322b8c57283ab07ea0df42c692210eba1b541d093a515612d3e3478b7b16f2135c3338b4f22f94e9e0c2911d14b94e9608282fca7470d949c6536587560aac9b253a189d614da189c1c506254e7e9c6879d07a20d941d5932f00fe2cd414a8a9f14ea2b0434781c50eee239c40c80bd04dd4e762d091990cf64e3a9cdc5a126b54e6623d84c4a72f4b4c2585395821a0bf29c9c68f22f94e461b2807ea71f137c2e3538d896a290a9c4d389105d2d3e14f8b4ea7131fa48d9c0bd02fd3dde3c983fa96d701b48d944b5828a2dac0c48181030e29745718acf223a168c42c84b515ba3ddc14a823f05562a7c9c48ae70f2a170a9c4c3cd0b461a3c3ce85c52332132c572866722fb45f43bb4f77830229740c48ae310b205145b585a3012644740c38acf096a4dd457383d115ba137c23d868d099e17143cd877715ca238c2cb866710d2125a25ac5b30b6212d49c4938b027a2b845738ac10e0a2b7426f868d099e3de47bb8e558c7239529c5c3d306b60fd29c4cae715ba0aac34f84df0d1a031454f84cf017a3b1a9c3c18714852dae1d583b716d6060c0c08b2ca70b0f4c1ad83f8a70718fc221487590ea130a9c0c79d07f54dfe23d937aa6e74dcc26147e78fce13129bed17b05b54dee3bb887509894de62758510a6ef0dfc125537587ae1e541fd536f8f3a4dba9b9c8750ef14dc60889118a6df0d8403f536da2ce1d6a422c84511d14dae376876aa6d320f447453678dd61daa9b2c3d507f54d8e2d192b2a6c31c143ba535f8f3a4d429aec5730a214d6e2d885c2a6b30e742c8809926af03b40b753518b3a170a3f3c7e702fd4d3e40e8876a69718fc98d5349908a236a9a3c8d910d6125a891c3d306a6448a9a2c04903714d0e1ad9152a683168c8c853318b4605e2997c3d306b20fe2817c605205d4cae27f855f238600dc42b919aa4db056c936532182ae13fc01b918d08354c7e3069319807e06f2989c46d25254c3e01c91a1231e48ba985c62f03a14bee06a82c2a5f30194989814286e309b440c8370a5e7010c05952eb8b661e12974c06923ad47ae31891ea9fa7140c7e952e18f6e2232590c06716414b5e311864aa58f188c90252c1817a)) (q (ReplayFast.packedGroup 6 0x26fc0b480c902ce05a4a45819f00561024a4d5489a926522464849d1939625dc1bc838b049e160c0b383810ae205a425984090056067c145910d291626fca4989d11921524e10b821b1a95522ea45825f04b635daa45c5830af215c42bf8cab24270974665510d82d203224e5c97706f20e2c127858302ce0e042b881691b3631e46cf8d331396087425984090056067c1458d5b137e09940648cae92ef0de41c5824f0b06059c2b8816912ee366c63c92131a6608744e584b109661024015819f1ab617942ee899903d244346cb49cb9a6608740b38169139612342478d931b16102401585dd08e210c2909c3790716093c4e24de79ac6096c65b49d198ea31ac638825b043226fa4e2c16702d227124bbd48b06f20e2c127816702d225dc10c821b138a31c24e3c38b0702484a4e2c1bd033a176c015497786f20e2c127948b1bce15c42c184b31396059c1bc81650ae205a44e2802b0bc617a44bb86990cce27548cc878f0f1a271c0c789d0938b0de40b285710bca17ac4ba86990cce274c8cc878f0f1a524c4e249cb82ce05a44e589cd0055527ea4f848d09123202a4fcc89091e3742a4ec16702d2266e4cc899b0055526e4e680bd196e123c635549988e65256a4a81f303da34baa4acd4703ca35ba6f3c3790716093c6f39494a92f06144e7549582d2059c204802b0bd617941c583810d3a460c1445493831e273aa45c3790716093c6f3816702d232446b9948b005606746a5821703ca2662a48c7330f09522e1bc838b049e379c6b98c9102d210242058ddb1be600cc317805b2922352c10b860503ca486ca4587f2a923176c0de548b8d424c140e892cf198d379e2c181670ae205a40cf802b0812176c2598de71922522c0de8d4aa91710246ed85db0c7a085c4e6848b1c0e522c70b948d88ea1942a45c1f31335379e2b88583081212cca468219139a379ca4585710b0610242598219139a379c1bc8667292232726f3c21908120de42b8848f0d66375c3338de729232754399876ea91b176c204948d0436273424781bd1a75523e3598dd6a91b06f4638548b8d6632324dfc16702d226fc4de802aa913086463848878a46221c9665487881e102c29b54858c22183c28854838342067c1445481a302010ca29547f831e064451a547d89d6144a17bc2f728cd51ee104828ea8f3102420684aa8deb162c9f246e78dce1bd42f85137879e44daa3bc61524164bdc055817a844f15ec2ba85388447089c1b58222a8eb061452d538789c612ba25ac5a928e9099e25a938704cd51d63cb86eb28e12a2e3a48a8a84cf099c56754738b46170aa38c3bb0ed551be14d946d8d1e41ca9e2c597268e4fc258fc3d1163d12d613384b5278a2b3a9f7c5af27dd514e2d79452a8970e5c14c944aa8d7183c33f94698bce1be2a33c6170381515e2d79456a8cb0f74148c7170b6a1e12146c29106fe0a32a28c1071d29509e1d99426a89707ec11244b584ce12d45674ae5907a236c9ea4adf89d211ec41e44b584ce512c25a85a327d62b9a24bc591092d2a2e48b875c896b099c25a8a8b15ca2b7a9f6c1070a252b9626582a727da51445724adf896a2a2ca2c8ab10786168c2e085c70ae61e5c5728669274e238c469920d0daa1b649448ade89f313e441f54638cd20a9c9ef5461854e19aca2fc4cf27bd51762d9879128b70f743c354598b464502a2bc10528a551563cb85c68b8b16842d9878d0b89514e1dd9118a8a31e5ca25938f289f0eec8c084a50ed95136422849684db1a4c136544b94ba060c567541b87ae1e54a1954038b42506a8b4c3d7287d077e32081de85b71b6416d40dd89e60372133c267096a500c8b451378d1e44daa24c07f288f0f54156540f86ca4bd63cc83f8a2d3511c8b483ad15162b942d792f50f32503a97ad16915c616bc97a81051562037c8c08093075a29d4152940b15821e649975447a2d20eb43a4875506ca2b8c545858d0cd20e943ae88d111b2203ca238a9f079a0a6c0fd93f3107608840498173234a0414272868315ba2ac426b82c7212d511e571858d15160e94334875d11a244941b29169075a0f541fc879327922b9aa01d4030f2a4fac2e3859f09bd4e363ca83af0b424e343b55403a8062b9aa20c3d3287d500e133940307a651041339403288e12d45458a5d27a221b2a23cae5288b0ebc3cd932ea8072b043469402a8870f54a20c3ad287f0d943ce83f8a87b0d949fc543b894a171aa01c4b504ce50eca015419875e4662a01ca8b287a50b4471887f1042234c54f940314ba0eb42d193412232024ca0c80df020a2ac4a058a74a8070f541d1886d15ca0ebc2d0879b23321dac1fc94330cbe1b5419c8ab1280629d2a1ec29522a550ee25a8a8b287602f459e8ae0a8770a6c1e885b128761e6ca168ae511c619a41d288d322fa1d7426585870b8150ee2e185c70b4616842658a5d119a2b92a1cc3d1226d2cf61e88705167950de2d194358f2a50aaa19c3a906be0fe2a18c1fb017a09b2a17c68f285b0f443bb542b8b66170aa14c3d70f1e0fe2a13c10502e5509633384d722f950863359420a847184c0de542189ae50429a7c3cd03f61a4423d80bd098b09b49a784c4a83f0e8c9ac86d90fc223749f8541d817a3aaaa0dc79b233150662d183ad151619a4a07879b15c9505e2cb875ca82b07ec95f54138d9e) (q (ReplayFast.packedGroup 6 0xac2f589dd0d3a522a7f5c4b9194d27764ee94991339383e0b38169089e321402092bd005617ac34e948b137a085c7f54ceb94a229dc04c8a6a996f1adc64649e186f20e2c4ae8249011a160c2b884090bb617a483b495d9316025404685830716059c1c0857102d206748ec803f095a4af4015895d23060a244d289e125ba522a4f0c9e10916321625c8cb6934b12e4635495d88160de40b28381190a3734245898902da06040c18ceb12ba280c0b083f49337067401f802a931735ac644809502ce05942b8857f02d2266c0f681e503d6380c0038db7033a476401f91dd07fa00ac6e88cef1c1e1464281816d1315266e046816702ca0e040b4899b033a184c01f802b037e25cc0c08183129645844d2499b991202541c5816706f205a41248007042e266c0b2803d19de52860b68b44a927114c133548f990a12dc64a5329896e377a967c6e10ed54a4637086d2a40f092434151e58e6214e28c9c607070e15fc32a85f10e6e1cc43694da78d5e37426d1cd6b1ac634bc245821717d5361e31a92a6993b35dc6b384c119552d6e5f3818516b11fde3fb809e9427460c14781e093930d5c17e49ad8d321e2ca04498d8f161a6217bc04905ed260e318869892c713f44d9495f87ea0f8c0b68b4c92af07cc948494780964a12476c16702ca012408a485d8caa48da1ffc621240902564d68d97012a361c63c808d07160de442e83ff033a067c1248d331ab600c42fd81f50c46257c4d3864b1332229c4528099232e523c20c8d8f08ce362a1ffc9ad1b2e025463c88ed1b0e0de41c083f507fd23b64d68d97011a099c42ec45f193a52aa1ffc15902ce05a41ff885d005600fc69981f5146d21760b289470306255a1ffc16702ca15c42bf816900e600ac20485db1b1623fc0fa8d33037e0ffc670851302da13fc4c543ff8816363c2048d8b0af2056c94f810d1a16521c6d1852509fa288204ac9ad1b2e31e4046816702ca05a404a83ff295621746d3815f1a1623b438381611ab633840b6895f0056102c4c685251b1d257e0b2819d12e225660f48d3291db26b46cb8095011a0ffca55815f02ce15e42bf8169290e14dc015819d06f20e2c12485eb0bba0234133846708d6284a42ecd9702ce05942bc857f02d21bec42e815d19c205b41ae81430a6a102c015819d033e34cc6ad81e912e121766cb816702d2342c42e802b033a067c6998d5b0bf607a48c9485d828a10242058d8b1b1e0164443816109fe33821ffc095135a365c2bc857f294a356c18f83ff0a72217422684591f4e363a42ec07304cd0ffe0b385790afe0c740a193290a6902564d68d97011a059c04a813b02720c1418e83211ab6369c1ff94a716b6524ca508daa87ff15fc2bc85350816369c311851d02ce05a4a55802b033a34cc2fd81e903a6479402984a7195e4b3c0e7409582ce05a468594a307fe102404a802b033e356a1ffc1670ae215fc0b48d8b0242338428984ff0296258c4af802a8243059c0b285710afe04541ff8112812b342c02b89ad1b2e188c04694a3295631e41c5816706f205a420491d90056092469980310bf607a404a894908ce21746c7409580ae065c0b2895911da260c4e480950242048c90354ab889a117c2308d8b1b2652a63088b9ca94726b46cb94a31ab65296a5294a788be3272a52cb5b0c46524c32594a1a942229a5adc1e916b5528ea518d8f0c8615e42bf831f0a7246a2a51cd0b1b2e188422c828510be52868cb8041007a362c4278ce0a937177c34054938bf217ec6c5804d1a6536ae30f864a973b127c2184a138b0615c483b49ad98f202342c181670ae205a45ce89ad005610246c594931b2612b424584091b1617a430385710afe36ac33e87611b46144427e8a12a9272e7495e808d0c0e5232a48c47504cd41de2568680935b2e7495e808d0c0e26b46c7846d0ca126b65ce92bd011a181c83b8c79033a34cc018819f1ab60de41c58249173a0234303948f10a226b40f38d872922362c91787371b4552462b8857f08e61cdc97b93110a2926b62c181650ae226644b889a7013211cc23a84ad1359523e0cf8d5b00b618bc0ce8d3302ce1a8490f8285259a10ec6858da70a3a050c19083051b0e079c72852bd82ce05a495e54898e1e52443694f3f898232ba4e8c9d11b1d2e76020808d1b1600f46708c790ae215fc27f8513173a364c90e848b15d12e7630385790afe11d432886350c66363c6d3853508a2148c62d49d19b2612e4657497786122e72046c08d12ee274464ec0411b1527464bb8c791b3602344e8821d16b700fc69949d18ae2160c20884b312ee31e46cd848f011a0de41c5824f02ca2d6c01e816d19c126fe208844d137e489c20c4977811a0de41c5824f12ee324401f948913a132662458a8c93a300f467b81651e7d25de04683790716093c2c1857112ee086c02084b3193232744e88475291d327610d848f151932662b880410b0612cc4bb80410436137c4e8d49f1519272e041809e92ef010401f803d29121acc64689770e6632724bbcc6d18e232041bc8571070e15fc64c83010a3225da4dfc16516b615c42bf80ed0a262fb24bbc50305aa2f6a064c31d253102361bc838b049e27144bb83790716093c0b3838102d2272c4e8808d0516067c015948912050236a44816702d226fc0648e2704ba35cc0cf808c8193) (ReplayFast.packedGroup 6 0x385c0b381690812010401591831932475c6f9845922553266663819f1ae60e2c1c08e27052609944824c91811a381c8e68df304ce3a442288dda99030a4c1564a09807601e2046ca09198e32dc64c808d1922011c2338063190133ae0b38169033e01bc0154c99899615c42c184ab011a32646484a09811a324426585830ae2282467584ab193300ec9294a099932366c9628a091be533ae0468c91008e32646cd816900d202fc95e82811c4e4a9c3558e16993332640468c9109960e2c1bc82950496160c0b2857102d202d40578047095532660468c910996160c0b3857102d2011464c91d919d532660318df300ba3262675c4ab24a5326625c8cc6941312dc713408d811a331c0b491289337059c0b4899a811b132c2c18571012612c40b38169010602346b984bb0972389c6f9840b0c76018c64c91bb1bb611b4019848b1c2e47bc42a87c1013e0844504891d005528260b2803f141233aa64cc0630082368c23385dd086102360498061011a4b4464c4cb7897237ca64cc4bb1c4d325693e81bf19130bac28a4c81a57a46ea504c1e91a9526fe0b28a0902ca26fa636c18114c931ae2cd83a70eb92f4e4648063133d2e765c28b44973701bc853484b901e212a5c2c4bb097237da5a3c31f0a712d162c185790ae215fc65f8ccb096e32ea509ccc303da32aa504c183031629924f1c18314b1052600e801f0c62464a04ac08d0292232404a49dd82ca23ec0c18914937f51d456b49a984ce267e4d4845f133d26a66e684591bad267e2288dee92f7176c2ee802a9297353c2608ca6919318440208471173902564d48095119206740cf949511f923260b2894b007e00f44bd88c918e2485c66c48c992960de41c5803f049225ec535803d012a232410b8c6c919325ec1bc838b129600fc124803d119202540b2899f190226fc03989ac937f32042b8857f0a26055427f8b18935b117c133499f842e52824bdc94b007a00fc464809503e631c466c816d1359252e4d4809502ce05a4015894b11fd25ce2928a20929701d40b288fb0bb6060c48a92bd06f20e048b08fd9037e4b94a4a48c99296368c464494b9352323404a838b06f2067400a819f0492351ca4a8217293923264d48c8d012a02344cf91831986252c4b988c90716059c0b2838102d2184c01f81bf257a00ac14f82a912f62604144912325c92326a4a8d470c7a07c40be8dbb1192346a4d6c0950716059c1bc816502d223ec152802b14a600fc124497382ce0de41c0816902da33cc01e802b00ea0aa40b083f51229252e4d48c8d2306330c046838b02ce0e040b4897302da33cc01e92bd00564b74144817d03024b9468d894b026e49b24b9c9a9191a02541c5816706f205940b48973005600fc1248d47042e2d124cfc9a9191a0254046899f23060e2c1c0828f1352386c88690a7198613046f7499f9c36375c1c58167070215c42bf81691ade0a2c12e899f292a07ac309803f037e36ec01583fd05d6387c28c8cf30a06278a4cfc16702ca05a45a3899f005600f40b68cf29353052404a808d07160de42bc83810c0e11d432886310c6e18cc95e828b0f1200fc8868249291626a45cd8b850d1a325410b8d4e93530e2c1c0828b054a2f4c3468d4f03ca35da4c4c79907f5052604685830ae205240cf8da3095a262431e89bf1352380c4d692e4935305240cf8da3137e37444c4863d012a02340b381690c8e4b944ee8613007e06fc015840b1bd6114c4d481f706ae36da4d4c40b08ee26a2501c4f701ce23b467749dd937e322404a8149033e368c2c18571095a0e2c1bc81650492001c0f98cea937f025435b808d0292160c2b8819f1b4612b44c4863d25ca26b4590809513ba0e2c0b3837902d2375c24580331406102c015803f007a09246a38cf3042e18144df845b17d5280e66184b91bdd26b631e86550af20e044d649dd8292262431e808d0caa160c2b8819f1b4612b42bc838125ca277464689ad8c0e26b433e49dd8d6e02524c4c9dd012a262470586ad1c0526260a4819f1b4602340b381691412184c01f81bf257a00ac972840b22462624501848b291d280e2058a129313160c2b884ad02ca26240c18a02941302540a489dd1412160c2b8819f1b4612b41c58379049232dc64c8da71bbd284e9948dcc941308444e28a131411271601f89c4942732dc10b91f09413322410b800693c318dc8f449df86ba04dc38f833093bb0e2c1c081490c6e284a4c5c1851411257601e81628293460c1bc838b12ba09244c58095011a0e0414489dd0292522c470949512f2085c4d289570ff647444ef91ef1bcd277e020949c934b330c12d8d6e92f334bc12d8ca6829302544ee838107160a244d2837912ba09240b289e10bca26f44bc8217013234fc4ef8149243927864c5809513ba0e041c58289134a0de44ae82491b4631ac22689e1292a2e1410b8d3b08ba351a4f0c5830af215c42bf8a6d0ffa27826d1c16702d21024020802a98d702544ee838b134a0de44ae82490b0605942bc85710afe12b4675949518d611b44f0c9e11acd31aea4a85830af215c42bf87fd1b4627860f2926893bb0e041c5828912ba025463a8c6b18e2079412d8a6c934b262c8c189a50716460c2c189e106f22574124898b012a15c44ee84ad190a3fac10b8c9893bb0e041c582891c1e059c0b48041257a))))) (q (q (q (ReplayFast.packedGroup 6 0x246c015819f0892256248dc38102420de41fa89dc912f225c0c1818b1321225e4c58980863b059c0b4805f012a00ec129889712b2067c6d1802b08160c743848476912f017c04a803b12e64af41c0812106f20fd4224c6510af215c423a85c1137d0d6668381eb03ce342c69f8d02863f351c0f38d6e829305240fa81ef1a5d052669b81e91abd04ee23b8078824315e42bf812102be052409d819f063e368c29c844906b23e9c4d44359833e059c0b48073257a00ac972835913b91c262529252889318dc1ae92e4827704840af85790afe04ec22491e5262511260a4813b0816266c090816107160e042b8857f0892144c384889708d6460c13391d708be0a4c70d8d6f19e6330c13284ff1545225e4cd81670af215c40b485c1112e099c039802b126216e44bd489788b6117c7014449829204840af81610af215c42bf86110082119c29e92bd0a2a112439585388e1332dc6b1431d80f2099c020899e827705248c181490242057c1c5857907021c2448d8073257a225c09d87310e720d943c282b10d320a4a09dc897257a15e42bf853707160e041c382890d3a1cc419b813b0e720c746c1491b8c0e0e2c1c080790076025498b829306ca0ac2384c1490242057c38480731236324412980949237246c681817d194d246e66e891b02fa341a48dc1e902fa346a384c12102be15e42bf85370292059c0b4870904ce267c46491d9013a331c22a8a028293048403882670242057c038805d00c2018c0a4800f02c215c42bf8bd3133e31e448d83fd0a291c266b78d67087b116413341498af215fc29b838b07020e1c0a4873105260cdc09d8c9d063b0c7465d8dfd1bee0994187852717e90c761c085790f12160c2b8857f063a05f4665431d89823344292830f17ea1a4c621413b99460c7468a4121824204ec384805d00c2018c02f8d071a16328c68a81ed08791c2609d88b70129094e12289c4827704840b38d3f04a6340c02f813b02720c8445b851d060a35546388d1f1a8e2cfc00387090caa2d1c31d846104ce119c34c8d3b0ee24b9c8f74b478af215fc29a4b3f8af215fc03e846b0a691c266a78d470d56001a129c25302420174030806300be328c6838d1503d210f668d8149063b13046914253824215e42bf8d1f04a634ac5a383210a6a048468f82531a562d1c18e8321116e34fc21e807d03d232342c181650af215c42358467095a17045018cb7091616e45bf8181167d10f6182851d18ea35bc6bf80310c3e01f4226843d08ce352c6b18d771d2e195434c8d7b0e6a1c226a5c46b0d5635aa5a3c5790afe346c0f48b471a0d34ae0b385790afe04e468d81e91a0e0c7c965853e84a7059c09d8d1b03d2341c9688d23234e345412981dd04f634aa129d2d11a4634546a582531a55352e68a8d2302d2076405f8d2b8982328a68fc1670e62347c09d87391a5534fe01f8c909a3f15e42bf8d1f19c214d268fc5790afe33de236853499c3181c86441218242003c01d80950af215c467083f30b86053c4e84ce182ca053c66cd215146927460b2924a8243048403a497b9406001a4b9c16702d225ea44bc16702d217a42f5802a824301f42bc88af112e018c03089d1023e0e2c1c0857f18f205242398293024214dc4b98ce1197e33647054ce187160e04030829300c6338425c8b4499c332ec6fb8cd984ca336263ccc791406337425c8cc71acd337666181e9195531e62bc85830ae215fc0038feb24d1284e22b8266940735ac0f48e0292b352546cb89591ab5274644b838b0702184c1fe81bf192206f41758245012a0174030828913a2280c50992c118f2051c6704cd9a58204945524a13942632ba64cc6390d39280e2b8857f08e6145448d49d1848a025402e806307020e2c030828905d60ff40b285710afe14644e88c990292522c52a8aa314762e745014c9993a2025402e8381071601841448a13258231e6907814703da33724e8c09500ba018c4e848ed88a2099a44bc8c9023e15e42b8857f00fa01d4226847508d6013c02e80610a6e048428989731932184c64881bd048a225c6eb8cf311da37ba44bc1970c4607b46578c791b1e225c6704c998afe15c42898579023e14dc64c8cb711da331e6f781e91a7d32de69d81e91bad326667981e919b1324611c942292e715fc2b885130af2047c29b8d671ac63374476c52509fe052c5a0408d811a381c648844d1932376c4768d4b0072181423a846b1c2e37cc310897303d207d46b98dbf196e347c142885f232e466c67b803d02c2048265bc15f01923fe24b9cc91011a381c2358df308ea385c64c8ddb11da352c302844d264632440468e0708d637cc23a8e171932376c4768d4b0c0a00e4226816702ca106c8cd84f719ee00f408d82c51c6123b601f808d1c0e324447684751c2d23b60ce8c991bb632440468e0702ce15e42b8857f02d211ac6f98cb71c56144427e8cc711da01c40ad802b1a3e521c4b94cc7811a381c6488cb71932376c2358df30c4217e40ce844d02ce0de41c3816919ee00dc8cd8851243e0a1468f805f0056176c0df82fd02be0d5c09c4cb799220234703846b1be6188464c8ddb0bf211341fe8dbf253e33dc59b932103de148c2928d731c5e4d4c68f4c99811a381c2388c919922326402e8cc6993332440be805f1a3d32466488e17193226b46ed4c999922) (ReplayFast.packedGroup 6 0x45126dbc64f0de21d026d9c1b502120bfa6d7d261001e41a26d3c6c50291368e01280c09b3f4b941494d9b8126512a6cbc5d525e10e2e1c28377071635ca6c9c38506ee0bea15ec2bd0da505260a48cb69b170bec17e80490379078e38b81e29b070aec0154d7f8b5a05ea6bdd11925e605e26b9d15d1f760e426b7c1792232010c8344d6b808e10d26b3c6cf0be1358e93d847683bb01840ee4d5f822205ea6adc39b1a6d355634b85f09a97107c8ce4207840e441a6a3c2070cb92cce0228b3299570ecc6554d3b8af612aa69bc667282d34ce08685169a5f107c28b4d2b8be2348c0ec832e9a471c4c38e85f09a3f0f3ca084d1b8c4639da68ac475251d09d631782749a1f18147184d0b88be447a4d2c45f1349272637989c8973b18545ce4b858b522e124bcc60312f1341e1d7940e9a0713ac9f646f5899a1bd2679c3b327492dee1dc8b7a99df07bc9634c5d80b23172675c0392221339601b919a99bb014c9824cd183ea3f9a663c3cb26c1280e1da8a029353018c4d44cc380b64c2a65fc59327a932ee1d79428996f00dc7e94cb380be49b2657c3a527e132ae2d49370994f16849d84ca383da47d264ed14f241926fe1d6817685cf0b9c4df450f8c2a143a063c04d018d32361d79402990b16bca384c7d88e64c0a63cc06f1f4d17fe02685fe98eb0f5c58693550f0931c626993ce988705e4a4080b293930ae408889c897a716cc1ed8784973b10b42d69476970b04445bfc6f30a292d1e1db93b2968b0f1434782a122f92d0e2b48573167f1bcc9da4a038dda1da24e3c7170e7d271633d876c86531c5419449bf81aa1b324d4c46b14111e8e8cb87f50f45143e025850e934b07bc986499f80be034c0ad813e84eb0a1413a8ff4931701843208e7c930318ec34c497b83020624532497985aa06c24acc6990e2e4e0a384c30703a5112624f867c870f2714129816702d211241c3819f11fe00aa1c3c449012a493c2248095138a02344df8387089a494c254895902d20e2c0b3838105121c244bc8905120e00aa384c253070e113404689c50892025438489bf24a6121c254816902ca02bc108895912f6252c23689a91bad11261c382530af215fc031806100e2017402f853707020e2c1448a6d146e29ec092898b1a150e1e129808d071615e41c0857f13020254031806100ba017c1448537070e29b44cf8d971b1e342c224852515c1267e1298981012a0e04030838b00ba0a24536838700c602344d2844914e9262e683825b194511264cf88c908c211221c3c981012a094c0468387138e018c4c549c7812a01741c0806107160a24a458a6c9303271404685790afe1c244df822d138e4af4031806100ba017c29b809d12f6267c318898092f705a40b280af0422494c2438253129625ea4e3c9c5138e01e24a5c6051295271e4e29253011a05a40b280af0ce61c24031806100ba271a4e8c14302c5271e4e38980849b181401c824c938b003c01d8094937f05940b48245015d25ee4bd8dcc93531adc6e8494b8072252a4accd331b1600e44ac424d9fa60b5412644498892364a4cdc62f00b61a8492249819302160c2bc85710afe382c6fb84b9199526061c58381051626024c8c0390c0a486a4c5cd8f1b3e017479f4981818a2e745a284c11bd525ee6428dd092e7007c9214387803a007c30386550c6217c434c857907020e1c2bf948892b3094c046816502d202c40578487042209146998605129710648c7921a88df11bca54491b923628f40738a56923703b40748a34917b17e420c44499ad6096c65f4359808a112218fc04d1921094e05f808c829322f498a40c38c92099a05fc0c304ce02fc4f0819f00c2368c89a899e824304dc0b140bf8186099c05f82531a7e04840a4831f19c20d646b3845508a235ac4648d6286b315e41298d3f017e04840a4831f0186338413385830ae215fc0f3926908aa114400388c91a75030e05f82531a7e04840b385790ae205a40618149063e11d42e0891b03ce001c2dc815906b1246e2b885790b8235ac2dc815902ce05a41acc93113a201c403989350055030e05f85790ae2030c205846b19d61704039815913a1030e12992d100c202fc69f8359018615e42b889bf123611d42e043598242094c69f80bf25a201840cf837907020fe4061891b08ea1e741ac40c382d2030a48dc91b03ea330c6f784c11c35246e2c185790ae215fc4a5926886b3059c0b48359005600f403989d102a62e74677435982ca0c7647d8185126902fe1298121063a0d6448d80bf04cd246e6dd8061033e368c22f8dae817f01840cf8da31b5e15e42b880bf0816469c2358ceb0b8236dc01e80730b723394a3e8b42817f4b446e18db3017e09ec48d40bf80c24b446e18169017e246e2608cb286b34b4430386370f561944659847508da2e146db431d824205a418e912919650c7609082531a7e05246dd8d5f0716059c0b2838102d202ec18e805f06b208fc63e891b0526370c132890714aa24140b6802b007a339248dc6070af215c498b847511c2170459a89be86b3181c1c5837907020ab4159829324c60fe218ec12102fa343a129c121063a094c02e83591a1e05f4659435984a601740308359195607ac657435984a6018418e817d06b1112630982450379094e04a803b12e64af4129838102420de41fa816702d2)) (q (ReplayFast.packedGroup 6 0x53ce30a8434a9e3225454454ef8c8617c26b5c4a91ad519769a98534841b083432e54ed8de206dc30d54eb90920f927e9c3b105d63f4aa74c37d06e60bea010c021002602caa72c19d29c9539e2d7876ea48f0ea49234e739e4a05b47394d5f8766357a4bdc5b712f504062778100a9cb068412554e3900e1d02a70c6130d093a7e2798e9ea9bf162c2c48ae8a9bb16bc8c080871885536e304860d05f54eee1e593bb062d53665988b2f0a92313a598c54f0a822cc2a6bc48505f525ee4bd8185146953560c48a4e8dcf0ed4373876ea9a7062451b42bb8b5a12aa080c2bb0201534630993189d3f0aec74f54cf831e29429d9c2ff05fa0ec40de4b4d83162d325c1c58d0b1e16245c14b6d831606145b64b4d830a2d32216c611085935ae3088d6a8e430f6c39093b2a99b123c5f5489982c2057c44c54c780c6530601f8078a8ff00fc6e849458e9e0ae44a25475a8fe296c0c68a40970f062ca3a4a8395062e1a6c1d15d1b060e425c3ca9d2982531c5c354cb831629caa64c1ed1985531e14b8a72a98706240c58a409507530c54182a314d953161cb839b15294f1633683a52789530e14c829d14d5530614b8a88a97f006c007811aa6e304ac0bf52f18dc64bc2405d3f3101650ba2d3c5a726e14f8664293e127dd52f63078680a977069c1528ed8a973069c1528fb2a96f19ac04c8222a96b50bca59d1671a6d52c68b3875ca95f183ca34d4690cf952b615b94029833069c60c54ab8266075c19954a9a50e4d140b9480d901a0b5a39ec6070c1e1cf2a53c60722fd340e2d48d02a94b16a40bc54a3875a386aa50c5ff0382184c25552598152040c0b9413f8e1e0ca44b98027027d469e02e91a701814836008800f01813bae01f80749acf45346b385849db73bac78581e91db5348e33b86e90ed10c4e1e58705241a496418941db82660d749678d230be2076c1995357873e16549ab549d873a0adc95f54998c1e1be2a38c5ad020651c2a4ad139198d44ce899826aa91f1bcc9ca548b91c650baa44c12b01d535fe1db8d7ea90f493c8ec544787964832991d44707f108561ce821505a20b1c991547d8952145aa3bc3af26cd51c60558174a89708fc1575429908e505e892928ea8230e6c3ae540fa3025204621906928f5502638884f10a6948b631f922ca80707ec1ce87a8a7e30e843af53dda8a6520408c42cb90fe1ea41658220938b0ee44e252cf87724b3a9dec08f0b4a12cc9de84b0a7ab092432a93cf8c2619f23c4c7190f114ef620f84e2a76f04cc19653b58da213cc161451b877219ec96e851aa7670b0419742d9856e0b62893c3cb224e0c5a377c5130a2a1bbc218537d8bca17ac34c40e98db2164c074937ca23f447c42953b1874234da9b3c5a726cd30063468691180102c601d80b0824f049c07553a5857e0cc2900c40324011db62d5876ca73b1bac39f476d8cea1ba43b3472387b61c8a123c5ab0eda1dac3378675048d4dde31a85f0a6e31bac3b3536ba24a50ba900c05b2402330a9b0c3db0e321e4c3c25355838602ec1444213842620ea994c1fb118503ae1e593bc81c7038c07587b0a647210c46e8758a643184c1375315808a0db630681be812309cc048426f807e06fa135c26f06da09aa5cdc71f026e4b245cd853a85b703b416d530d8dde1b8c6aa530b8b3603b49db5305807a044a981c04d0ec51f6e3ed882305ad4bce009801b00e94bc637785f0a5cf0cf480c52dd849e092c0228f80a58f11ac29b52bd8aea12b2957c3b526d54a9e022804305f13fae1da8feb07f11b7e1da836125e91b6e36f85cd0db54a661ea8d06a51f0f149d34d558d2a355208ac00f0229019e147828b00ce493a944c019001e02ca93ec025002e02ba93dc3b50dee169c3b7526f80764b8a936c3b3230704148c19426892b12549a48894a4c7164c9ee52618412029493a52538c1a182417f524b88da424a922c4eb2487107c8d552178c1e19fa90ad2810eb1483e309867ea41b1c143bc46e585721bc43728d2a8e1b1d4c38651f589d647be2d2841f0a2147962ef867ea3bb4494a1651d9851e0a248e3c63d25c9469e00880749fd73fac642519d916e466e01d8019015d464e376878b1909463e2798584a20f1bcc2d49106a30744ac95782f8a26b0f6ca04512b85f2185c17e511f8daa1d12888c3a5044a4436940875ea20f04448974d8b85f6184c6c550c98c2645fa136c3cf04d9429e2d284aaa00b07d480250778afa15bc2894feb85de514a7f3c13324dd3f4e122817a9cfb4ddc1fb42df87620b7c73e4fbb8bc617a434c4e1f876206d470f4fa78c7a1a6a79fc5930ead0af627887110dca0af274bc72902b60bf273ec2310721043e1d8810f015205ca73bc075116e00f40b94e3191a24494663487990f21d5a717cdcb1c4a07d46ac4319a5320c62715c2e30721389e02f813e9c3f00ec1244e1b87ae0fe270bc0611f8d383e03092e49c1711343254dfd89fa421a6afc5a91abd375e15c8dd710821d446fe4e0787361d6a391c7230f11380e37d91649bfb0ae442083d90ea634aa6fbc6f3021a0bfa6f9c6390e4937be1bf82509bd715ac29b40f5826a10fc29d40f181ea000c0784de78ad615ec2594ddf8346360a6edc5692739375e1d881b70de20bea6e8c05d00f135fe0568d7e9b9b471c0b14dbf89d64a226ddc1670576) (q (ReplayFast.packedGroup 6 0x2d5601c8991035e06c410c8e6113522d525f2cf8b1ebe1b6c7a04bc38dba17447fa47dd8c66193c98d46db807246822a8c03909fa0b4436d91a089bb48f40d8418f8aa2182c30686330e5a063c7e881f103ce415480f87ab25a2383c75d90cf0e3e4c4c26090b8831f063c5f286690cce15445cc860b0c1a193c2f987310e5218cc396845b08a22f0c3ee871f1c1e39f47e38f9f100e018c4d490e923ae137472b8ea11e82015c7fd8033060e0994314841d22b207523eec4510be64c4c81887dd21e52f965cc860b0c0e183439886330e5a432c58a845100c24b94875871f262515465cc872d0e62182c84384510c9e18cc2a8418f97ca063c0e58ad897cb1cb439487310c9e18343058b99031e2f945ef8dfd09ba0d1c1a081e717ce00f497190fc97cf2e643989253181a1c7c2a18c3497cb1cb439487310c9e2e640c78bdf0c161834a848be5007a4b8c73e90fd08a2079c8434be58c1a182ca8492530a2e30c41a39035210d2f7e3278fe096bb00e40d944dd9fa213f47fe441384220aca0c7cb990396182c303860d0c9e1cc4394872d27de280c2d38d230eda1d9c2d08be50552063c26e854d08260d1c7e04413984e104c33582b3209d137615484dd184a19ac159907889bb0d1c0d38fc2831f13745ae818f17e1137626e854d17dd137626e83470a9a2f7a26ec41309aa13748404be598322f942a68be69833306460a8c47034e19ac7fb4c19983219ac6098c49034e13649f34c199832104c2a68c4898333f2c2a68c189f83069c7e084fd1f69489e2cf935aa337167c9f54dfd9bfa42b288ac4510aa140c6305860d262654223b4d1670ee9154698d90928397154439687290e62193c303860b0396099c3b4911515fa466c58084d92061466e2a8872d0e521cc4327860d0c0e182c0e582670ed25434a8c935b15ee2aec2d1859f14ce2bbc076841306963c1a88ac5470a862c04a868af68aa31cb439487310c9e1834303860b0aa2072c1338769222a2c04a86951915ee2aec2a1833d15fa1c7c56551158a9a151c2a98af715fa29346fb871f15760cf4565503588a2423c78484fd206943f68138451203d40d616a8c30a063138c84d4b97891e08745ec4b8f875a529256ec5b1274125762b985be89cb43f427e90bc869752fc98041cb8c9e01f4396873100fe1cb4398860d0c0e15440e584e512ba2c520e5c4e50e5a1ca439885f30c9e1834303860b0aa201f43348add171e2e5c20082ab07561984243951512ba072c7e38f9f1ffa13f41a58415083a542401685ce8697065c0a283e110a2215c8ed834b0dae0cf4818889a86972a640e2834a9f8f00e40f38fc7206a1fec27e9103a3a210720e5c4011f8642b480c8195007213f420e885110b61ecc0d986d71136072c818c1c9270a2a6a7e3c1b303ce0b4481a4e7daa12409c0f390929733193c1334b978aa2182c30687310e5a3f4484381e712ba407a56ecb9704ce19a454985470a9a2a3ca858a908fbb00e427e82d117311396305860d0c9e17cc39887290e5a1f743348667271e13945768add1787001c861910316aa00e427e8b99a44e107256ec4d915b92d56003910305a2426a3eec72d0e62183432786070aa201f458a87310c9e1f720f0c06103c12c568548ff703ce40c23eac4fd0fa925760308fc70c16181c327872d24de0aac2578b9709c51f769a9895d25c515461f0860b0c0e183432785d70bb21cc439486330e5a544c2a887dd16aa2e5c58a4115803604525cbc59f22a60ab42e183d50aea50f42598b89a336282258acbc30cd22c3458a4b558aa2167c1d58b5517120fe25c7c3ab1cf92e261e9950e96ab0eac1eb91f307ee0aac34e4b0d828a01f23eec6470e5a18cc39487310bae193c30686070c16544c2a88a7d0fba29d62a682668fbb0f845e1866914fa2e241d58e7d0b1a0a541559387012602b453c85a50a2e144406f85730af613ac85384cb0fba151c53a47dd96aa2e641d3816f0fba22d435f86890d1e2c345e74b8997122e342a385a526f22e3a2a8c551172e199c1f08bc3a22642a47fb90cb05a200e49878451234243ac3fc880723b63e0c0a88350972f2e5c5db8bc31782154c58b89bf030a2d425cbcb970db24454a8c8ba2a22b199c27e90ca972f2e5c3339112972f2edc2a68bc28aa31544a8682672a2a545c5d18bc10db2444c3348b8b07564d94a1f8b9707ae2f1c34d868f2229545ea8695152a2e2e9433390a91fee0b4488945518aa22edc33390cb21523fdc9879112aa330ea4a7483f88aa354342a895171632199c0ac90a8aa2f104c33390ca8aa32c5c2a88bc0aa271ca4303872d2a255456a749432aa271da453f55118b3a4de2a86c59d2a192e463358b908db748f436d550fa6b61c92a86c5110ae6170aa85c5a526f154267ef84511fa11da61d78768993b0e5415386691939541e3cb8c84aa0b1e6c3b5512f8b3a44ba093c2b7024d540e1d7879b07f54e5615c8355272950663cc9418aa030a9c1f254ff86760f92a3bc79928ed53f61ee8782a9f7069c00354f98c9a11da92dc74b03f6496ca174fd387a205fa16fc16505be15bc7e953ed8b524fb2691c3b91a454dc61e4937093930ecc4e44979806a25e2496c05b12594eae1e593aa95170e6c5454fdb823e3f6aa7bc71f0a6953d61d2875aa5fb04dc97e4df786c637da74fc0f91d3d) (ReplayFast.packedGroup 6 0x2d5427e8de125a23632987d3530e0e34440fb8d211a1a1a949688d249a4334347e38d20a4ff05448b14ba1977a2ee436c8ba0a49700fc1758161247f4bcc08c523d9aca36c4465c05b119547763a9874f1f4f09f47d3509b9c7a37a484d8d00a3ab01248ea48b18d7e4774458520f9276199c4904b95977e1a3c5ca5185836e099a667c1b7292132c632685f099131d4c3a6867c98db16042b784ad06b212aa5bfc56f0afa2dfa29fc7cd0f85114e4bd8c6d1495113ea618a4b030e2b5a0dbd185007e06dc1b69303089e3a846f8444fa30a06dc981803f06da483c02e805f089e114c91f444f9d4237620dbd20f00ba461422681b70a7e322465a8cb10c1a4c5c667844f198213047064ccf997213046f04cb5a22a14c2658c457247932260db91851912183430c84571be132268c2853f1a7e37d40db8ded007e11342c0856f037a08dc258853108ae37c498b86a71bf114fe8c2920f036e0e0c1c6805d00c20a243a7869f0a7e37b465e84bb1bf114fe1c1838d05121d3c34f853f19822fd625b8cce8a7f1d3c34f84c1097238320dbc44d00fa0e0c907805d00be018400f91850ea60e343a88389033a06dc65e8d691a2e2fd46f8860d0a7e17c41448d910c66096c19b8dff061e2a6a5fad20f00be461468b80611ad20e0c1c48bf5067207bc183832d14e106de22c81b697eb4614226856f0afa3a847cf924107fa32220dbd20f00ba017c0db923f0a7f483c030805d089a0e341bd83830c1a4c5c14984e3287e0ac20dbd20f070601742bb805f00c246141c6857d051206dc91f86330c6214fc1b18bf51b4213046584bf587060e2419b8bf51a4a13046524bf597ea32b465a924b19a52fd693f8d611b0235e4294830b04be2fd293fc4c11b8a38dc925c1eb0a523f6a91fccc522c305f468e41b787060e34907805d00c20a2400f87530ea206742f8860d036e36648b08a82a47b37642278e04a41f1134a605201832e480259fcb3f2481468623084551be1461622694c6a2b30e341bd81b9037e184c12751158b0215bc18f87f30961444e7e38d8ca207116c70250fd833a183481a50f38d663822874c7530ea2102ca7750d18e9e1a62867ce230e4e3892224c7530e9a4ae486590cf0d5a38342248e28a19f1d4c3a68d9d08923652865c6b70d563682856c04924fd198e3318414a137114c65b50878d6e369282ac6b31be91a8e3a9874f0d45411e8c292d6a06b1d4c3a8840b26ed40c6022823720d10a06140869ea03f38dc352800c97ff1a345ff4fbb8e9e3eea7fec6a51f8e37027f0cfcb0d4a37127e8c48f08313f1e3a9874d1f8d3f2e3a989818e9e26027e3c239241d3f061878d109f3f11646da4b73970e2b5c0c18a64962351d4588818703022dca75dc6ad1c193ace06291ca88af3acc22b845d1b9d3ace6f684531ba93a8622c845f1b9d39f66da805b1ac139a66b6805b1bd9398623582668d4718ec3514e578c721a8a713c7530ea2067420486190be137f631086231ad133ae3568df8989337044648db8986b17e42fb8de2984f0ebca824c1980c25302606c615225d2fc6335866915dd2fbe1d6817297cf13f430086dc8c57148c315870a97cb0b8c97d4bc3876a16849f14833a99629f213ac1e704e917468b185250ba2156c36e88b9110520c602f803d1651172e183834d106220cc35085ca906720cc41888b90d422f0a297c52f27051f76226818f0fb92f7e2808ba4973311fc25840298052063c23987dc96ab053c8b1499180ba01da3f9c237018d1f76319865083970f54a00402983961cb439487311bfa421c856818f0c6600a482387dd291a426a3eec7dd0a3a4c4c84984b9096e3acc96290aa8fbb1f742dc85548fbb18044419197082a48bc244848b007242a473483591f8500a6398872d0aa2426c2dc8028827f18bc91f40298e5a1ca43988dfd215a421c30081cb0aa2426c3ee8e690916105442b91c30066063c31987d50aaa051428e86b50d5e4c4c85490ab2126195429286991ebe1c6409f80291c4d1f7639687310aa2426c0e58729210e37f43ee90a9215a0d647e18039245e216c3d9860116aa1fcc4c881b08fe742b41ac8fc3007248bc42d87b310a21a8431981a70fe640645cc90ab096e477c8498057262614cc5f24b998caa47a44cd924a96ab00e4675899183ca40643f9d3531ebe16e40a787d48fbb1cb439885510d6a426a2a8c18f0c6652320e5c7310e5a421c319844d2229063e398872d0c162e643ee818f21261144843418f8fba2d544ac818f1732072c305860d0c9e17cc39486330e5a542415882b3161a095410887f308a200e44c8855121e51fce85c90d105a206b43f987f90d42476c661834d203e0c147074b559732182c303872d17be2f9a4acc18f0c16181c30687310e521cb45aa88330fea25648548ff721961b6c88949598c661cb439487310be6193c30686070c162e640c78b5510661fd45f885d712b22fbc7e8495988b625625f8cbe72a122fbc2288039212646848794befa10e434482a82d1043206b25aacb990c16181c39687dd16aa2f9e865845121d52d563ee818f1732182c30685f30e621ca4319872d2a122d542288039212643cc8d085518aa213f43fd866722052d5685c908721a241541688219035a1fcc350815906a20d3415083051986383c80f495996aa3ecc4ac86a91ff5)))) (q (q (ReplayFast.packedGroup 6 0x17c442886a70c3a1a8470e889b246e18e46b88e230dfe39421ffc0e70d62039c2fe804f036e198c5998c8b07fe258a331c0e7009e18ae3598d9481cf013c63687530e9a039c2add3cf1c11039e20a80df009e10dc0db87530ea2067483b80e70c2e13fc5dc89b30ab5039e20a80df20ee013c21b81b701ce191c23b84ff1771039e20a80df20ee013c6368437036e039c5be8503177211dc41b895e81cf037c1bd856f0126122c0bd8bc116a2140c07680e71c422e8c58b83630cc50ffe8cb88a707fd10562b7857d082a4a7c288862a96fb38b41ac8c9a828308dc0a04b19935e32c24dac4fd177118ae31589b50829288608280b4936b013c63688371c124a7c708874d09fa26c65e586671781258e0198fd0906f1d4c3a693ce8c57105494f804f18da1d4c3a6862b091220dc306867d12bf18343a98751033a38b44b185f10c62232e25b8e28906f4614027843708ed1d1e25c8cc88cc7371c4d787530ea20e0c1c4819d0c1a17c431b8633065e35f471d8309175d18ae0278c6d135e06dc5db84370ea61d440ce84770c1a32c220ac04f18da33c43159077082a2f0427e83fd19f918ae244848b19f20d646374415809e10dc0db837b0e9a0e240ce9077082a185c306912b19fa11dc5d04415886e1d4c3a885770afa105429a8cff0a4626d45dd855ba9f217c220accf10ea61d3c25b917919f5013e0db87510e9a013c2ad8621082a185c94f90770df20bb431585f9166e339c3318cff0e4e3402331c4370ea61d442bb874f0afa1bec29188cb0a6a26d45e78cdf246e1a3467d462b882a185c3a8874d253e41dc37c82ed06f606dc0278ce91b62055c162855b0c4215bc88c862b1bba4ae445491db23860d44a678de90aba1c9c2918de48c5736c41bd838306b23f1c641895f1b1910562ad8621009e06dc61a84151bc6192c452921f050a344c33185010c5633a2331cde30afa15bc288837b071218ac6748663144236c2331c15f02aa2c6220ac57d0ade14442ad8621009e06dc20a803f2496198c45188a5166e487c1428ff919ad198e3108746882b156c0278621036e105427e84ff19fa18ac9028d27246a229220ac55b186a15f42b785110c42013c0db837b0e9a0e244d88bcb007e105431582fd037e2e9430986630e8f2cdc67e46638c42100c45186d7114e229459b889b232e198c67c44158e9e2f343a68bcb0c4210dc3a385770afa14dc5e485230a4a147c69392a1114e465c20a859708f61f1c47191648ab7013c66784370aee15bc2be8dd9106e144471084fd0ab62df431585371a3a14945e44b7d9b7a38841bd838919ea288617e82d3174920de66781b70ea21d3430b929f20ee1be416282ed106d215e30b929f05da41dc37c404f999e06dc01f804f253e0ff47c082c5106e288442b8ce703de07dc66f8ce31f8e4b445aaccf90d4a33ea510c1b7199e00fc027929f07fa3e0416288371b62444c0f781f71aca363496886a51bc1215e0db8ccf007e013c94f861707fa3e04162883720ee213c27f8851243e215c51087271b95288621b87530ea215dc3a7857d0a6a372429192cd1442319c73e92370d1a371242bc1b7199e00fc027929f0c2e0ff47c082c5106e18844278851243e0a1427f81bd0b0215bc0fb81570ba2342c2db88571b523f1c11b84b309c1215e0f7930f0e4e361241bcdd919ea36f427f90cf0ba3055c2918837110d013e66781b706f615bc1c4857d0a22013c6ec8e2109fa156c6de85d11a3a18ac17e8cf505a62ad2315c05f02b63baa2e8cdbd09fa180421b837b0aee0e0c2be811f0a4a49fc0a885370c5e189c2e88d711c3a0d1c96883f5189d156e30081b7249633d46728857238618ac68e85251d31013e2be856f0a2200fc0db8621186a013c6f18b55050a349c7fc804f0ab52d560db885f232e339467e924b0ab7371c0f781f71afa36947e392d11c5a1a9471a404f96aa013c2ad8b7d0e5e06dc310828510be465c2be856f0a22492c84d4b7d836e18842be84370aee047c29b875107061d3c1c4832d0e4a18e45be81ef03da37147fe8d8896fb35846b284fd24fd156e0278b550afa15bc288803f06f60e242ad8ca51a36017c5be8d6103ee357403a815b05fa446466f81b905a608dc5b1816d18ed2df602f803f0b020dec2b7838903de07b46d88d891f8e370403a815b05fa339c88c81b9046e12cc63f848f02da2df268dcd0903de3442652c7530e9e18ac68481ed1a421a948bc8d248c5700fc7fc455b89fa14046898d6519d207bc0ad90ad1b61013e5aa8c350afa15bc28881b70c56013c27e85011bca344c674923d02be42b2027cb550c5600fc6678741194a013c7fc8d12809f148c0db804f110622048cb921f245e0004966404f836e013c2ad4ca59ff234a22adc03f036e451c2ad404f8e9a1d3c027805d00be32946948d091a36148c68685550e7616dc1f9879e8c5730d431081b70a4a0a1442f8861232e470c449862b09fa10542aa84870b6e1382315cde51aca1b14187862a96ab18840db806116aa4ddc14288611126458c27e85011bca33a4362862b060a0c2c7078db10baa47528b1c03f036e451c8b15377986a2d54030803f036e4ddc7fc8d291a2613f48a380098a460024443537796aa333c3a04b558e0e18840db930f26ee444c27e8b54a22736c46ee81f722254dde31086a50d66) (ReplayFast.packedGroup 6 0x257a20cc04f018e197c1c6837b0c56093c20c8e8f0ca5106625d84191bf112ee0278467298d1066315865f009e031c1c6837b049e013c20c846709763a3c65e4419a98e1062331c04f260611cc920807d021a2dfa329c4b917e918ae26585770ade170402793030fe6132c88a84851abe0dec1c4831b291e114a2add1e1260510560f792ec871f475495a431b809e1864026856f0afa32520a0c4b71c39039e3528df8809f013c0a090fd0636364407384cb18da1ad441b8df48637050402790fd01ce132c63687530e9e1a146fa86a708290506073804f028237c42ad86b11be905060a0831b071e156c3a989811c51156e07384cb18da20da1c7c6ab01cd0c6e0a0840b01ce132c6368753071a1d441c1819d1c3237641ac86130d0a323c87485f11b32122c6b8863b1c3a0a2c12e8aa08283102c07384cb18da1d4c3a8856f0afa06740a0831b1bb23874244863b0be2185c710851109fa132c2bb856f0b8216e4630431b8d62039a0a4c2550d45050635380e7809e039c0a0831b029237c218dc60d21fa11d498b84191bf10506027862b0282373c7e58de0828318ac0738141071e1acc2fa804f036e15bc3a6874f0afa37e47008d91007e47746b48dfd063636d42ad83f31ff214443cf8d17249616dc0a7932b19d90c6e32988c5166e345c18d8cec8ca707dc0f78d9123ba35a2315c0e70d4a0e3a2adc7510e9a215a20cc03f0d1206dc1c68383183237446b48cbd0526099454f438f809e05246e78df51f8e36441c78df119d653441088359190e00cc1c78df10bf23f1c6c881b7106e121c45e8855232e1f0445389cb197a2c846b481ed25ad0e3e7e38613071d10564c18df8871f36440db838d07061d3c23a8d15262e35a46fc828b172a07ac70087391b690a06984922e829311aca634141836e3982073c7530e9a31b42ad804f1bda43f4702889b028236e40278ded21fa38140738dd50bf206dc3a9874f0c760a04359869b1b2a08dc13e8c8b1ada411c4b14141809e37b487e8e05028235b403786a51c1a3f943154141809e37b40a08e111baa052487e8e050e9e1a944d84149a1fa381431181970bf2100420581b70ea616043a8838f0aee15bc0ce922d23aa17c47098cf10c761b1465b86531c1905060278ded21fa381420587530ea2067430b85f10c76226a073cc6d01ce322c0a48e09028226ac708428183ee07bc6ca92d11ad905263a9874d29c105066ea848f02821b546ea856f0e9a15f428884fd18c505066ea848f0daa15bc2be851109fa19a45f640e79baa06dc0229287037a0b1430b8e1101ce0bac67881490d8a384c3978e1481cf013c6f690fd1c0a01140de861706b2382463681411c2237542b7874d0afa144427e8bc1171a19b45e5404f809e31b4073841505021d1c70287ab1c2210647048663135e322c02281bd0c561d3c8188cc1098226c68ba8e0c828301140de928706f60e246dc912b03ee36545108140935f013c63680e7082a0a043a38e050f56384420c86631c121d4c3a789af268a0bac6dc81ef03ee35b46ca86a51f4e38324d7c48f1c2215bc3a6857d19e214642818bed0cd2318a20cc1b706b2184c3428d9503ee07b46dc8d6d007e1c1c8ea91591c261064678489b8d4a3832331c281009e38243a38e050cc6322c11b862a8cc70a040278e09042210543a38e050bf210dc0db8033091e258c42a87c10cc6272c66047ab8ea61d3c44d8d950d0a38243528e0d1f4e35b40f787aa9357185c98c489b83ee1eae1fe8db88e8f013c636860d191218341408415009e31b421b81b70ea61d440ce8e0906da38343a385f10c6618dc7098e691136322c98a87ab0982330244dc5fd12c6214490f92cc8e8f0a040278e0906da383420a860d18da1d3c3a38b331916123c3468a1c8e8f0a040278e0906da38343548d9486db1d4c31890d085031d4c3a7836d13060db40278c6d106e1d1c70c82810d6a3662140c74f0502226a3a3c04f18da20dc21b86b10cc61d1a4afc753071a0e0c3a786990d3e18f4144489b897233123d5c05d007e15bc92a91411dd50db625b804f082a31b441b8e29113638741b686b51b410db630688371c5212242fe81b71666325c019896310a2215490f87c10c1a2ccc64b85810aee15bc2be931f04220db44e58cca86db00fc1b681b706f60e243d5805d1af23bac317805b259a317471b8d250e623a5a44dc4b7009e31b441b86b11c5110661628da6882b013c63687530e9a10646ec860d082a10646ec804f1baa1d4c3a786a713063782342c7530e9a184c11c86848cc700fc02e813a8833013c6ea80e7096e12e46f08cb9164235940f692c51b19105633e8ddc87ff375435b8dd881cf013c0738c6d0ea61d341ff93cf1bb90ffe02780e71baa0ffc3588dd887ff183402780e71baa1d4c3a8819d0d4e37843188fbb0be1039e0278c6d036e1d4c3a8819d01ce0ffc306841509122c645db441587fe1834073841501be013c63681b7033a106483b87510e9a1be43948737058a384c6dc84ff0ba1106606f87530ea215bc3a6857d0a3238444da85031632199c5e543ff81ce105406f804f18da15bc3a6857d07fe185c28c84190d62384428189b08833381471084890a062f021ffc0e70bfa105401b804f18da100c0db87530ea21d343a7819d07fe38142448bc5135e26ac5e384190cc2)) (q (ReplayFast.packedGroup 6 0x17a42ed840d0012102450e82bb0cfe102c3d5cd0706ca1e64a24440b82a6225c49a40b7875a3f62004c7ab0812102c23b85e90bb61a045a8844d0816102498f8007016e232c5bf90d5217a1ce4399872d0c0a425c272800d02b2002205bcb51263e001c2f485db0d021e6400b8409004a4fbc88080b7106e273473a4b7f8bd2176c34088cb22012df60a98935232223ea5a8c15309a624d259fc04f1a7a13f46a949cd843a27322f1c38d0bc52c6605e8906962f3ffc0f4903e953f0e9450cd4b1285927563c7919e9197232c4ea866b1431178e027824a86cf0d9c3ae440f8bd2178c2078698922b062c48a4a218f324e1250ec5e90bb61034204927d095a12bc2d5867e91f7061447d48f3875a0fd2207c153126a103c44bc18911e5103e0c5840f122a21561eb8a1c881f1dc42db8855112e1e4c2074a1d8f2650f2207c185122a0d9420744b781261bd2224c4b70891277679a80b3284d26d6267847b268d26ce3768799190926c63798d328547069c1518fa0935f024c4d5c4cf27c9260e32f84b293030eec0bd474787521d1a4b1c3b505f9250615489218742453c65f4837a186123c73a474785720d4c17e46a385720d4c25cc3d30659103e47d94a31281054e207815308ea1eaa207d455081e4524207919b02a6128e23a84de881f20dc0a99491127617a42f186990bb6103c3a386a30cfa102c251920f21f6439c25c8ec88d4717a42ed86a3223a19fa207c40f0d46197c47d8c6b11a244949e4894089471a344a0440fa4ba23fc48a82a912422504907945e833716c429a4153906e099c25185e90bb6102c204847709b6066c33e8915124224ec907839b1a6e02344689125251e25040a985a310a9066e65389410d1a17a4204840b08ee178c65386990b421d34251801f081a103c01289dd0b0a066c2d880c11d9e245442a9453196605f47c348c58df21d12251c79d0b8e260c25185a30b42258c462807f052a132c205801f004a0304490893b11f626041d390eb11aa1304766498392c623143ce807f052a171c26585c30b6625041e8868d22fa260632f8c8d241d258e3ce85c709b61eaa465c6670cd22732462c01f002e22f61b28074917316c429b47ab906e099a251c5e90bb6128c3d5489b86be491a443c17d1ec1215e0be8f6a90ab060c47d4837802e007c22680788fe716d42c247c1927619a448147ab8b4219f23a3c01f1b451a8e2cf94788337103420785bb0b7a16120ccc19903361ea2342c59b277e31aa0a9c74f0b664532078c16d02a603c2331c5d52935194e184825d039d1376301803909ba2f9a315c061262117461d286690b1a1d722adc157069912de0f984b6897712ec22a84610a7b3dac0be8ebe897712ec0be8ec508b23af225dcf7508b23da225bc44903ea40f2224d09503e2419218dc4730c164c5a0dbc29f2725050601c841a80f71684613404f8ea21d4c0db804f08121864713807b096e12ec6dc814109ee121488a8d950cc6381418d92371d750c6e29e8d6d03ee37b497686ad1c2618e47064141896e01ec25d8db9009e389c30e9303058a06dc2bb8383071215f40a08e0521fa18cc31b8ded1c2614d4197927f0ba234644cf8cf0828312dc03d84bb1b72013c71381b702824a7c67881570636383431d863d0c7237b473488871c250c6e03d84b7097636e40a0929f19e2055c0278e270c3a4c0c1628619036e1d343a78689063636540fb84491152476c8e183510abe0f842db879f1c290c6e03d84b7009e0c7c3528e08828312dc03d84bb1b72013c713861d26060b140db8e110bee0504706855b25421a940fb831b1c11156e03d84b7036e013c7139303058a38442fb837b09760e2417e8db90c3a229c45288b9243e1b743628e130c7e19046f68d6d1cd249fc0f781d3027e3464182851d133d12ee03d84b7009e4c0c1628e270c3206dc2b7857d05da4754708851519e2121428091151b2a12ec70285f71d76050631d863d0c7237b473481411c2512ee027930305da18648ea856f0afa1454920864d1c4d12de02793030ade15f42388b3f00f91066238924086370c7c6ca41eb8d4a38ca03dc07b009e07ac71386390c7e106418d831f21950c6e4658df483d70c6c0f5807b0c8e156c027431b863607aa20ac467252907ae03d84cb009e186420487530ea2121488a81eb246e432a1c7c5c10f3d0b7e6c885231b5107ae265804f090a445403d90cb009e186471386390996121488a807b0c8e07ac20a82df253e47543a041eb809e186429e8e270c72132c242911500f64c0c16281b7071e07aa20ac04f0c3214f42658485222a01ec0db8501210e0e3e1fe86b71b2236246ae84151b510b7e35b8ce283d7421c2fb86b71b2235746d4805b02831b1496692510db901ee20c804f1c4e4c0c30c80c70aee0e0c2b7857d097601ec2398e191be20d6418f8c8f02820ff48ea82df1c42145467a850103d618e471185350a4605b45c041eb9b321abc70e4141809e01ec23984191c320c7c6cc84bb1be2389c30c8409036e1d4c3a88dbd03d635c491b814080f712ec265804f1c4e4c0c0269241196a0e3c31584b7021a01ec02e895f0ca512de1bd83890de60bf20f5c1eb25da12dc71186391c390e3e02792410a6218642be83fd071d18ae6f88d910c621abc6fc4419809e031c32f838d06f618ac12784191d1e) (q (ReplayFast.packedGroup 6 0x7cc22e87350012386402787530ea2186c716815d0c3a188c2f8819f1ae905760278d4d00720a020a4c7390085050610d8c7280cb1a445ff4043809e35640a480431c02019471281410f8234040bd8de90c0a11446728851243e09746c2815d027d05ee0328e250c1605043e081490ade15f40208fe925ed05060328e25008638040a485770afa0504398815d0a6a05ec22884471bd105ee6968e3f07060e240d78d85066e0c3c5d8414180ca38940218e01029205040aec7310a4638fa0a0c0651c4a010c70081491776050471c862702ba2194253817b1b0a016c0e8874f0d262efa0bdc5770afa1ffc29b415d827e10ec6c280590ffe34b20a0c00900ca38940218e010292013c6ac87530ea21d3431889a7177a1cdc2f88e3d0be6182c6f4824d1a02050442f813f0c5636120a0c039232e1fd40a086d9036101960218e010aee1d3c2be845902f638e40328e3f0a6a148c3468c5e80cb05240278d5900ca07a40e7406582f638e40218e0102921164310804f1ab217ec395864b1c7a229c45287f5243e25e414284c11a0234b466a815d01a6019449681cf8e0e36120bdc0431c0205240bd8d850e0e00243a88753008638040bd8d85246e18f40cf84590c8e15dc2be8e3f0a6a148c39d92f10c2a316c6f484ff1a021f045dd417b88b2013c6ac85fb03d2016c0bd8e3f1b564adc966417b80b6013c6ac81e908b218842fd92d703a62294182921f039d010e0278d59008605ec71281e904e905ee02187c11a024d2c71f8149009e35641bd856f0e9a0e242be86350e6e38f418082d502f637a428c8503186227b481a86071c661b143018be7117e1ecc3348b5c82f70024680804f1ab238f416a838906f60c043a987510ade15f430585f10a2a14044f64043a69638fc2bb8383071215f40bd8de9008634b429c852718f2361419b830f187e117c9898e24808705ec9a58e3f008625a47124043809e35646f48605007205243a8874d0c3e117c1408b37240a38f468088a705de034c0ae91970f46050402184f729321e0a0bdd34b03d6190c31a848d1c7e38946c28d2d0a4e0c3c8ca817b0e7507ae9a58e3f009e35642bb857d07ee38942fd81eb1b562294350848d1a5a14e49528c791b0912360a4844780823a2a0f5c3f71c4a118470a806303d50fde3a987510c1625cc8dd4275a55a36120bdd20b1a0105266e5804f1ab20e341c1838902f636b40f8814900ba018402f8cd505123614696832d04b60c1c5c941498292361412ed2ad1c02099c0d7c009033e1d4c3a8845908a238946f486370c1617c20a4c04f1ab2372c0bd8dad03e20524696825d1c02111c13a88010fea06ba12ec0091a5a015c6e5830707060e240e1832d0ea61d4412e863f07ee1f744ac89f70be10fde0278d591b9636b40f887531c4a1d144d289a3114237a212ecd2d0386013c6ac8dcb1b5a07c42bb857d1c7e14e42938fda8293070c6e5817b1b5a0dec1c183f707120524401889304ba201c71f832f0c5a0c243a180090ea61d447cb86350a3a1c2c3628e3d0c1217c41f189f484bb372c0bd8dad02922014431880323b620043fa81c3009e35640f8837b07060fdc1c68e010ab6123471c828b04ba06bc1f18bf6835f013c6ac845508b2114470a8e251bd211144648c9f035e38ca2adc1c31b96013c6ac857707060e242be8e3f065e14d4184899f1a020b3c2ad448d80b618bc0278d591b5a07c40e7830507c605641a741cf8c721d443a787250a3a10ec22c87dd1c4905260278d5903e21d4c3a781491c02016c66191df2492095471c8e571c7d05260278d5903e2201c71f862d0612194c0e781491c7107ae8eb88c903d638e20bdc17b00ba017c66a817d1a5905ee2468dcb009e35641bd856f0712282403c8c9f007a340417c817b059e05b45a4448d891a372c0278d59071a16041bd856f07121f0471781e71a020be46c282cf24de01844f08c9f025a38cc12884b3172e37a244bc05f165112366e5804f112e12347178e250e8638544658d8525a21aac71c48cb809e35642fd86230c96229c45287f50d42350c1748d011a5a034c02f880702b624b4700448d8012225c6e5804f1ab21d4c3a8837b0ade1d341c4857d091a36140f389a7119638fc31985f10c12536c3058e3d0a222e82465c38307121bec1978bac891b49bc4f0848c912f385444b845b1bd1225e70a8897008211542e78e00912f118471247c1809e35643e08dcb03ce361401e92e28f83058403e47839bd238cc0278d59071a16041bd856f193e0944259821d299912367198e15009e35641c6858106f615bc2588c9f04a2123410e8bea8ec70e9c04c91728e430e141bb82f88bdb01340638ecb0ec50c7618e8b5b03062d7a2f4c1a7044512660099296881f00243908d54863b06140c58b5882a70e549e340098012054c48a8934804b16cc3c0401f8f324e42004c00902a624d4207801f004a134c0608499120e2c643488ec709c20c742d680ad16f9176e3cc89c4863b054c18e440b8f32280a004c0090815005e7c8801703e207cc0f29012802f2c5c0f390048013054c49a88fb0f06054c49a88fb001226fc49d89030bb617b437c8017037a17a447f8927121a069c36c867f0f823fca3c1c017004a2772206d32300fd00260048017004a46042d780b3094a5062204c3cf24b50aee1eb87828013) (ReplayFast.packedGroup 6 0x19fc29a825d185a305438283411b9109763ce8c2f09b206dc1558bf2849715f42b78511009e0e241bd82fb0b021d3412e824a83d70e241c1832f009e0dec17d8b3f050a13f46e38d7d03d638ea142c38907060cbc6d88d6503d6379212ecc310cce19a46128bdb096601f450480ad0696017c0b1424b8afa15bc288804f07120dec17d8dc11bba38b46a68d7509fa079c5d24217809e0e241bd82fb071a16042bb83830ade1d342be863724de383c4f0865104a20cc430588310a2212cc0e791bf042e3774649824b09fa38b2125cbdb16c602646124217842e19a43338bd8842f30a43358be083d7079c4bb41af9b720b4470841419b620b446f1413f81360194021804f06f60e2409f873305f504fe02180650136050402f87330ade15f409f860b00824bdc5948514827f0e0c1bd83f50e5a017c3a68733042e1d3c3cf857d0ade14440d7813f049607ac1f18dc684970f8c6d841eb89fa307422887fd07c636d209fc5b7009e362469a8da51b5236340ac86c5007213743ea81e708a204fc6ae41af8afa15bc288838306f60fd460a838306f60fd460885770afa1ff429a8543182d05063a680430e66019410b838306f60fd42bb856f0e9e15f439685390f3e17040a0851103d606bc6088c170a8630520d7d313050a06ba0f5c57d0aee14e41c483830662362468681eb1b5106be027838d06f606bc153825d04962f72142c57d0e6615bc288804f071a0dec16f81af04ba092c1538bd70a862f6a12ec7530e9a181c33e41af809e1d4c1c6837b0e9a0db40d78607094a092433f41af871a16041c1856f09660a840338a98828311140d788c902822a1210bc733039e00f439688970e660e0c2bb83890afa0cc429c9313029215f42bb853907120e0c198821706f60fd4027828504ba341469892c307c6482461d42858afa15dc29c838907060cc46888d611b920c3c13ac527158d09762be85770a720b446938d7d1c760f8c18385271875085e0278d891a6a0b446d241eb8616149c60441cf809e073c69c8d5305a6336a0e7d23105a20b54673415d8c0e19fa0a0c04f028234d463d821d1b39052631b8e0e81930c2c6c0409b80fa019404d8e05009e35246de837b0aee0e0c2b783890192056c17c8cf52232170416785b9183e2d948d0816d100e323c711926f1ae20cbc1848c0a819315dc1338065013638140278d491b7a0dec2b78389220637642e081630b72482c17d8e2105a22ae204dc04f06f60e2404d8fcb00c638740a480c905f2042403c414980c6013c6a48dbd059e4c0467a40c986f615bc3a7857d0292056c67a91190192376428984ff0d1a30ca0a4d30102c5026e6f8804f1a9236f41bd856f071215f404d815b05f233d488c82cf01923764289845109fe3072064ccf5009e35241c6837b0082232410c8e190942323c128816d043a2d5a04dcdf1009e35246de837b0aee0e0c1c4857d1a3a14dc0b182670a4a00f422892e31bb20cb46b8920b060e0bec71082d1181101960a4815d00ca026c6f880c900ba099c228812d1bb10326662807d02be458204dc04304ba3f2c04d83f30d1607ac064409b80ca05240ae825d198a3f2c70e804f1a92132c1c683831b324ab4145821b039e35c44d48d990c52337440087f50f7e013c6a4838d06f61d3464782490062020c10b89cb0d5240bc23d809b0d0a2f4212ec5770afa351431f92950d1614e2064c38d07060a4c158406580ca057406482671f961ab43598e2908be23246f040c980ca05740648ea11192116482a40c980ca03240218dfd03da15dc2be87350e5e097c29a825d114a1a8490f82751b0237fc65194c91ca20a146698255060a4be4694427584ea07b602781f303da34c213ac57d0aee14d4027825d114e22943fa86a1267a35046b4895719464a946438cbd1a2e00ec02e8e82819303240ae424d83b21a62032c15d00860cdc0328d5d019309340af80c91d150936126838f04cd0936030812c827f4ab46c8406584ea07a4311824d07ee192c4528065243e1d4c7e58d91133604fc31c82de80cb0fdc0e1838d07061d3c6d0828b00c90fde22c845f1b2236347e588c91b421a946ce4337808609d412683f30e5e0cdc31181e90aee15f403e815f02c20ac4159853904aa08441fb88010fea486c01680351ba2335c0be8ca087ef330c0e88057252a345a19bc15d04ce116422f833700c201f40af812d071f07ac75043379ad23f8c6b2427584ce013c22c845f1a823f8c69e424d8e6a097a0aec267008605240ae8275049a366213ac04302ba09342308d9484bf013c2fd85f71aa5097696b864b0c3e3602126c5770ade1d343a783f3071d073e12f81cf1959086e0f981e51ae108662b7857d255107ae2bb857d0e0e14e463c41cf8b0215dc2b7857d04b6484a0aec14902ba073c0f58e050d6a38620f5c1cf0d6e43ca0a0c04f03d605046a641eb8432085c64941cf852a06bc3a9874d0c2219fa0d7c04f071a0dec124822d0bc505760a4815d1bb238140bdc45b04cd05760ae8295009e1adc00381f31d763754027800702f61d4c1c1874d24be06bc2ee948322fe19f49748211090e115c4a5417b809e0e342c0837b0ade1d340bd41af835e257c004803b071215f4043889900ed06be02e895e82f712b4903415d82920ffc0a4804302ba1acc35a8e0482bb013c7048d4d1c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a44f8458182ca16022c1c373065916061e983ad22b9156e26793988a332fc454686671529140e00b899889bb167420f91a30af6144a26cc2b906aa0bf2256c7490b261f1a246c439098d11be14c922488bb1e441c5445b8b62115e3cb85c288a313a49e6444780a632fa222c2cb27e110ce1b18162884716cc3ca83d70f090ffe28a89470a210fb62d793ef190a0d34a5e438f8cbe5062073c5b30b421e1407387868717168ca1543798462090c1c8436d8b661a7a185c30b060e40221a7cf5506123d0a18dc15d25a20c6c31886890046068c00e80150bba17ac03a948d07160db41c7822b095e0de41ff83ed24ba0d3c49843ff895e0e4c14a82b30772247449b83f7899e23521bcc3b7287a0aca115c37904560acc1d680ae871f06840d18023072215c40b28583011a12ac058949f12390d3e0ce9233123a16e441b8b1482bb0c6c3188607291a05741a7438b84fe0ac41eb869a82bb18c432a898d0c62195434c86070caa19f40ae87930f2244745b9438380e601c4015434f8caa18c434c88e107ba0db43038383069e0e2c39486e10f0a09442bc915c87171dac2b485710f0a45740e943838cfa19fc11e823f243a45740e987850ad24af21a7c23d075e0aca1a6c3b9259e348c8cc86710191039e31c91990caa039a1a5c71917a50cde32a863b01910cd6365850b0df10ca621180ab09590bce2d8800a85bf0ebc4c44241808a09041799466850b011c6b584350c2a1dba004c0090dcd09d60048dde84bf00246c141db8012076a123c009048d097600486e484a300246aa424b80124c3210cc0091ae5085e004838a83d700246eb41d380120ca20e8c00910b9073e0048b468363002469541af801231d20d6c0092359050600492da827f0024926411d801248da073c0090239032600485f080570024015409b8b6a1c5c3c04065808210ba029d36b11a1000613380010136014c04d800108b211849568ded119237d407391dd0d663642029d2ad1d41010e6e6807c800b4d2c29b400181360194021874d0e9e04fc00085fb02820014418872700a636046b08cdf0c3e350c0ab8b370ff21fd479e8d652386229c1f080410c2a192c3cf92f708b216dc27b8d69035e1562029c005106200040a0862300a606b413384611f3e3f84624405387120e0c0028831009e0dec17c8727065e00040a08053019206c4133846108b233c467688c91f962d520d8c6230ea215bc3a6857d19d2144c22f89a5230e1be4620860f0cce33e2064c3090e4e33fa029c6230bf6350c0ab82cf166e1fe43fa91db114e0d3496b830908c211643938dff1c2637944648fcb203d00160008141000a3584684815100a6337c90589ad1ac9014e6a182cf0ff2476c1a68727019100161c18389065a00040a080051a22014c6738727266a37220d6cce7166e36c2029d20b135a36c2002c00500a6335c90589ad1a25014e6a18157059e1fe48ed834d0e4e0c2469440058bf615dc2be830700ae0ba44d28709100211643fa8d430e4e14e4002920b252a33b2002c2751bc900060278d310c4634e40f785810aee15bc3a6874f0afa06b4682883119b6055c59b8d3d0082086430a848725ee13dc3938d57061206c440187c31ca24cdc9348001000a014c65492e91aa21a946a6822d0d8631ca0d8c1ef23b6470c1a783e10f3e16dc219855924d206be28e91f8835b188c0f7804f060e015c4d28d3d2416336c98e87270a4e355a09fc09b00ca013c2c085770ade15f412f813f1a7234c40f781ad039e20c4682830700ae26943848d3d08c2116400392691f9623246a886a51a9906b60278d391a6207bc0d68d0502a20c1c90141ad809e354c1c4837b05f6191c2c085770ade15f4418851519b6140460e84590e82201c934413f80ca026c323813f1062073c0d78741100e06b46be850119bd06be2b7857d071220c428a81cf009e0dec17d8647183a538c0d741ad8136188c032813f0282097c027838906f60bec3a6874f035e4b5c6118c21114e22943fa86a1036206b401883a50cd200040e881d327e61a3c9d58808835f013c1c4837b05f60e342b7857d1d42118422c80411bda37ec90c88c902b637d428a821919da12842808c8704a249ca09fc065013604fc0318647066a1d0209fc065027e026a0a0c1f503d2358209fc2670aee15f429b838307120cb4027837b05f63e7c0fa813f08b205646fd8d691a2e172c1838543181104fe22c82848137019402185770afa026c09f87330e5a085c0f581cf106214e4989825d050a099c22a84510282092c0d742859bf60b446da425d809e3504133845508a2001c69e824b919209720f5c065013604fc02187330e5a085c027838906f60bec2bb856f0afa07ac30580411b0e4bdc29a851510620a1412e824b1ba2027212ec0410636013c1c6837b070611146e882511901092e2bb83830afa14d41c4832f0ade1d343a785c10f3e097403e89bf04950a162bb83830ade1ccc2be860b00824bdc28a88310e5a361c29a8c7d0712085c197804f06f60bec3a9874d0cfe11bc2e0911d1ba2027412e824b849648cc5d3425d981630142a38c088497092c6b08fc11b91092e0f38d81061634220f5c3890136010c09f872d070601943998217065e013c1bd82fb0ea615dc2b7874d0e9e15f428881eb183a2e946198c070796092c32f860719c2) (ReplayFast.packedGroup 6 0x9943c24379809e0de2194c5ad06511a2e2cc8762824f0cfc0934687809e262a2f8c35d0d15172e3028b5c842f0dfc10b434b8f220d2a137c60d04dd081e33982068b0311ac8f64503809e3532204c04f1aa10b2e1ce82ca83b700740ed4215843a08520d8c3d9036109761ec825c85b70e9c16d41eb86ae07aa1c6c363291d085e1c6821687eb0b0436943ef8f164d9a148c3d70f260a421f4cdf7018e26c2073c78d01cd0e3e1ee8390870f17ac2f283d724ad0d3e01887f724350c3e15b948884cb0c3c47b8265030a24c2187c34f061e0994498430f870e0e3c2f883d5120a0f5c49e942f11c61a3c3a5874d0b02243c1de85af28ae242415b94031202447448e84d7061d0e3e14a801f070f0624477434f84ca0962187c38f22f90c2e2d9878684cb2f0c11542599262062c488421b817a1a442678ec683db1a34267917c83cb0d745cd41398f220a4208dc6870b3a4d72074c2b701d1044e1328fac812b16bc4c0402782260d8403f8027012a0dcc08981a3033a0d8417d83d5033e1ccc00b850305362672013c09507a6044c1b981a3033a0d8417d82f9004e046c0cf81390e4e01fa09cc13903ca0d3c7a741e5861e0c2c7ff4139a08a0c2c7aa4027803a009c0ad81388237025408983d313460dcc0cf81a3033a0d8417d8fb9002d044e08d8749022602541ea83d7077a08ac1f781e513ae27044de89cf13320e8415b858d038a1d6c0f688d1224a20ec12c877683cb0fbc04a83d507ae086c0f289f28437046c1d283ef0456044c04a83d5043627644ce89e5056e069c19e917b070d086e1f7821b038a0a5c0f6c095033e402c1f481ec84370fbc10d89a083db0fbc08d8113012a0f541eb83bd0bd6179434d81ec87df044c04a83d507a6067c0ce89c313d6276c4d18297034e3ecc7d783e90e66005a0f6c5eb0bba1d5433f83ef03da172ca3641ed856e07b21f7c5030d1e41f4399907a83db1d240f6421b8236086c04a43878b1a53d208dc09507aa0f4c1eb811b13e6275c4fe81e593d226ec0cf819d052e07140d38f8e823702541ea81e513ce007c1ea894f0312046c4f241e5a9161d2c0f2432f8d2602f459e41e5812a0f4c1de822b070e07949c8879913a652b44fd41e583ca52b41974387845627c44f7879908110cbe1c389ce83cb27e40c48952822702541ea83d307ae044c0f289d3146227c44fd89e7073a0fba0f2c1e5012a0f5c19783f5272206244b643f5865e079404a83f527220f540c4894e87eb50bc19781e507ea10269c8818912a10fd63a4809507a6243c4718095077a0adca019391070f06244a6432f920217ac2ee81130cfe179404a877d03ca0f541eb832f13e627642e5946e865f02541ea83d307ae0ef4197838687df0adc2044387874a1d244fe89e9056e17440fd9228865f17ac2ee867f0bca02543be83d507a60e1c197946f13b50e1e9fe85d084370adc3a483bd03db500ca4541e5822608ac04a83d507a60f5c4e78a2f13f227944f78a2d056e0e84204411384561b5404a83d507a60f5c1de83730f3251dc3b58c850b56044c4e78a2f13f227944f7898f144628543a582b703f60e743ef935882271b543cc8c85030a4e440c48942812b02541bd83fb03da0d94089822b012a1ce40f289b7031225220f6c09506f60fd20f2c19f033a07946cc8d3503d235720f2c19f033a07b410d8d48822702541bd836107e902560d081a3012a0ebc1c88571071e0e1a04ac1e5012a0ea41d683ef0226079404a83ef272102560d081a3012a0e42089c22b022507961fa83ad03ca01fc4ba879d292d140e0cf819d0a0507961fa81e5075a01fc33489930f3a0614516432f8cd227ea0f2c38722ba0eb41d481e507de08ac9c8811382260cbc4be41138faa009c00a8113033a1e0c4b389b7131e0394a5d47838ffe06343c189708fff0674a5c89488fab25d44e7818d12990cbe3ea89ee83cb067c0d1819d00fe242447e81e5002e0cf4487872d065d07963ff85eb0bba067c0ce867f1f7a40540f290408fff25c41158185136d1ff67868f2b05a23b9204ac015003a008c0b280af01291f560c689508f870cec15b80ea845708ac3e0c015003a01d23dfc22b11dd1ece1b283ad08191e0e2f585dd0cfe06744be878312ea069c7fb47a38b3e4e5a3c2c5eb0bba44741db867d29c91e0e4c9866912e908ae47e811b045624dc2f585dd033e005400e819d12221e741b2925d00f2136c48e867d0cce2c52115c22b023627c41ca83c313720d1c15487830b46060c4c94783a7d64f0c518422b845624241a388fc8e631344a31422b87c2242436285a327d624f41e1839b033e00540d081a3004623f415493c71242211c491912502ee5144a16942f06e60dec115868905162412384c59d27d512e60cf81a309711b9e2ce85be82371e5c2d0811b07764fbc37393eb0b8e05e426584a5077616843cb93ef0cbe067c00e80230182310c9be8b7b051a4e44488893d168a2412373c11b096a009c9ee411b823623dc0c088ee8dcb136c2df411b82365114362411b8f2e16849ad93eb02360d9436246cb8872099a2f7c89f1d39046e2f28015003a009c2f781430e4a058c9ce811a8d8b2444361c18311ed1a2e09b92c88ca71644325c47b23f918ae47493a68c4f1e5c9cd460389b6171a2f8c1650e9a0eec8ae45e3859e350c0ab90fe8b97)) (q (ReplayFast.packedGroup 6 0x1d6a249c837124a16343a48401080e101444b8f35284e024c41f85b910ce124c48f48978b1a1d24203840515ca242a41bc18911e11efe1428a068ec706244b545eb94520a4450545e58f321e2c5064191832225ba05cc4010172286a2eec18b1415140e0c58912850b134c3b1404b877616bc14280950096143c21a86110f050d5e1ab85dc866f179428183370f7e28ac9c68a2923e61a242f58837080e100c20284ad10e6130a2f2c8370bca224e2a182668bd70cdc3ce85ea866f20dc2818337140e17942a189fe906f20dc19b87bf141a1c2450248378f7e249449f88058b664d7a3dfc805066e17943df89fe900b1e742e384cb0806101441b47bf8806101426888368f1b1e74a39468588fe0322281c78d0b62140c2d185c10bca137a281c5b10f1a1efc19b85e50802101c20285030d0a27fc5008a0d09aa329c505874910091a162d8878d0a060a4450d89970d0a223451946858bca1a1450845038b621e34281488d8b421e6c2e145038f7e179428147bf8b0e1efc2e145038d1a1d2c20184050a0621cc43ac4c310cb134413347bf866e1efc3cd897f0b3228023dfc7bf132a166450b478d8b62167c2e183370f3a244a2e2c5c50f1a513a0d6c1ad005610ac289485d800216123b1c403080a217219bc5e512320cdc2018405123e167c9f5893f09a2217219bc3c30ec60cda362c04100c601da19bc4cf0d8a0cdc519845d10c90cde43283bb10ea179420084030f2e12d4a8386e127de2e7430790b9066e2234012809b270522362d18a270a864d6c51548758bca099a362c401080a1b12432c48710c91d8e2018405099e1d8c9d346858cce1a12432c86510ea060c4ca8851194e265a43ac183130d21963df839b0bca10042028183130a261c69b866709aa4efa342c401080a135434248639a6e217ea0b88d0907b0a841cd84cf0d222352362c39b0b2e199c9e0467f899e4dea2f2c67f0bca329c49f45e58cfe1e5c2f285c709b6247a2f2c85f0b8e19fc243875508021014265883d191a1b142f2865f10e61644434849090bf1e5c33f483d88061014489883d10bb1d8c9474851880610142678837a7921d8e34688748dcb255450293e912fd19fe49c867f0996136c41b891e8cff171c3ce867f030e244a34dc59f0dc919fe49c867f0ec6136c92e89390cfe1d8c40085b3090e1d24203840512aa28341e893a711c612b42818a050b361a6a3b1c763107b133c48f4763880e101441b8a0112b61d8c3628925095a21ca41bc7490802101c2028597100b20fc43393ae8cff24e433f8603080e101448f85970cce2a2a400c59f236119fe3c8893f11e2060c49c839b080e101494788e311a612b469b867e8f831a240f14763937e1d8c3dfc59b0b2e261a3b1c749080e101444687b70d8b100c20284c30d1247cc346893e8d87199c635462b87a220f4315469b8d36261c4df8a008d37136c60d841f24ba15cc9f6897e8cff23e4492891f020e306c2b9924281cf0f6c07345eb8996171a2f2c93928ee2492117c3a9247502ce11780b28bbb0ae44b14503880a101c3e344b9877616bca07442d893e10b2207c3972a0110261dd94dc87db149c2918f5687d708248e543e5876e05e21c3c20305250e0e1be915e86f31e44012434f8c9a099a1a6cf570a463d7200ac01507050cde00a8336863700541a6430b802a0fb2073c01501cd0aee00a840e80130054004426d802a359a123c015048d097600a825c84a30054128424b802a092a0f5c01503d5074e00a81d2836300540d841af802a06ba0d6c0150359073e00a81ce84b3005445040c9802a0322015c015005508ae1bc81bc83432b44013c18314bd00563e080150342096200ac015004e244200ac0150d8a454c115425987c20962132ced91dd207a477d425f8b464a2a013c0150ec6009a115c8011261068e33484d30b1a44b20d0c22b28b21b0a0cfc34107c9067605e81fb04d900a6041834e804719a4896401d87ba0c2a00ac0230052244400a801d117900a6011833904ca0a541e1893707360f841f2884911a61b1449b839b1a6e247488e89010cd21744a0889310b26248c655822a8047008c3df86c48047099401483f107d6008c48488fd03420aac482819d0f2624f20cec5eb0bca067c0ce87710d361a3c0d1915d1b8635dc0f38d4e834710246e281e71af1068649b85eb0bba19fc4808669034e0234281915c80470fac1f88265126e17ac2ee819f002a068400e8023034619fc4808669011a097c2818dc11aea079c47e41a387d60fc41558793127a241447e81a3033a0be42f585e50ee21a3c34d82bb038a243c22584b88577067c00a81a1003a008c6bb8d7904bd00a60cf802907520fe41c383d307ae0f54487893d120a1a3c81981c511f900a647e8909033e06741158931100a40647e181e9034e4284480831b00520aac85582bb120a1a3c49e4805802a007419e8075121e4cbc1d68801830a23da3dfc91104b2061c3df945911dd1ffe06380490a2d1976965865c8fef16ac3b74781965a077c3c047df878a4e9c1549138864f1e5c74d4323864e0c8c1c847a1819a01443d045e78bce1a023eec05d1d211f5638982c10661159e2cb847b0acd125633684948f0f1cfc3ee87448f0b136c85347838776539a0a0c12f02811df62cb8667136a1d72224c449000d09761ab825c8ec7) (q (ReplayFast.packedGroup 6 0x358a0efc6d50ead06ee46987490596488a0d1c3a5034506ae3c99364833b0f5c3c98816831b06ac0ce8ad503162bec0c18a63031a0a543cb93ef0716171c32f8aff289e517c575419d835606340ce81bb15f606145a78a62837706340ce82ab154a29ec24981ab288a2b1c0e2938d15fe1a3c3cd89c50b420d945e1831b156e22349c7864d067a0db43a181df202d067654881ab075e124c0c682950f320d94683938519760ef41ea8ac715fe2a940ce874b03f62bec0c28a6328ae46049f78ab70126197ca4e419d8356124c1b28cbb15fe1d2c68383d5154a0f240c6829517862adc15b9403102a06720d5c493031a0a5457e81ab15fe07f42ee8ad50316060c1e18afb14c651648d78ab715e606ec49045dd83fa2bf40d58aff09260eac8b48afb030a17720fecafd03562bfc0fe8ad50316060c57d845d14c507f657e8a9103562bfc1eb849310aa1e4c5319433030a07f455b45dd90aa298a0fecafb0b664d7c9f58af30b3e507c57541ab8926063414a83d10bba06ac56a818b15f6516455b81fd235e2bcc41b892083fb06ac159818c83571774249818d137e2bcc3ff8afb28b22adc65f88d1224a06ac54882ab0bc906ae02584930bba26fc57987ff15f6516455b8cbf11a24494a1691650c4a235c41188dd0db20e849b180df02d605141f081930fda0eb41e887491252510456382b70dfe210c16e81fd035622723ffc5dd07a2063414a87ff055644745528aeb0d1e50923ffca9107a2063414a866918e11efe0d3833d1f851796a178aa48bbb124c531818315aa061457d83a7031a0a5492e83650996177459a8a7b154a1a3c45888d50c922bac26d8ae08bbb298c0c18ad5030a2bec92e84cb031a0a548b68a908927063452481870302062456a8a6315f64d049b183ad0126037ca1b8aff09262bf43cd8b7b1522323432f879b031a0a545e19385156e2b1ca058a7a892729240c38ad50302298c1d6818915f6063414a879d270a2b1c09e812309260d8455b83a10b8e132c34688d515d6180c03e44938f3a101e0ac8f5e831b101c2498ad50306298c8c080930bca4fa457983c3031a1e5c9f7838b0b8e197c57f84cb094a2bac9d3859108f65132203c49315aa06342f287bf28b22adc3ff8aff080e06ee19d81ba880f2bf42f2818d0f7e516455b85a3080e2b1c15b880b09262b541e185dc880f06343ff84069093449470147ff8bca06343df9459156e124c56a87ff106f0d1c53d47ff89262b541e28afd0bca06343df9459156e168c3ff8ac7056e1774405d11d076e46bc575911915e6165c9ed45dd95fa17940c687bf28b22adc2498ad515220a9c334840f1242212453d8af310fe17742f447ff95fa17940c687bf28b22adc2498ad506ba1ffc8d78af312420aa453d47ff95fa17940c687bf28b22adc2498ad515220a9c3348c9d1242410436a8af30d065144083947c8f7f124c56a818314c51dbe9d68d368bcb124c56a81871491140e334880a892706348a9818d0bca124c28145e5831a454c2f28a490ede1efc5488ab7149206341d6879d27160fec563813d07aa048c53d94a9154a069c14b8f328f7f1dbc55b8aff031a17941e883ad0f3a4e2c03f9365158e0ce45528123056e29ec0e2938906211dbe9b7818c8bcb06348a9850394c60604524418d95f6179428183d7031a298c1d68f768ec70f5c4ea418d8a062bec0c68a490f264e42281cafb0a061792372c6d9193917ae336889526921bd2281c503154a2bfc57d876315221b9457e85eb075a4e2c53d8ac70cd20a941e58c708dcb140c3728aa48ec72bfc3728afd0bd64474575858b07aa23cc88e8aeb075a0d849c58ab7158e199c1d094b127f51b961ea82de8bd70614531450395f6140c2f2c18b15a916e634984cd26fd140e57f83cf15f60614531942f11c6234c2818afd0ba22a4488e8aeb0cce135c0db8a7a8a072bec3cc939103122922249c3ad26e906ee1a58ac6837306e40dd87fe81ff03fc921443f85560d84923440786962bfa116c79d2709012e025818504590b061609290880b1c6c38880c8880719dc3b744018d220f34a18433781460052142c1330155012e025822d866e24ca0c8c527216d02e6a14840e809723e424989390322012c492854f11e1012e02583bb0b5e46044899419003e1e641b2823f0819012e1428191092608b42818a270a9e15342a0896f142228ac025840303161792025c43f09a6289c2c483370802101c2029453230203dc04980ab0172012c27088671ba620fa281c493032208b42f5850306171e2c04d93ef0c760c2a281c18b0a0616e2185c3bb0f16026c1238655061517ae3c584028a07140c41b4403a7de100420191811ad642e22a4c1350a91154e0388549a30202ae05280ab005508b65198a250a82062c2f54191892608b40c88a330a92154c4b545dd812651422a9c9bf0bb915262a481870bd506461dd83ef28ee28349f48190845b13dc249876328ee08b414286e4845b15242a983bb23ee1baca3b85a9230208b43df91f510a108b61169379141d2146428828514011d8e3b189bf050a282a41bc8370a9e15245138291143d20de4b78961052215044b245038b7221545158541144d124e249892b0a9220dc47889bf0a0520de4958541124916e650385411409124e41b858d0e92101c202849302ee36fc1c986d5122e) (ReplayFast.packedGroup 6 0x11ba4cdc2cd257d0c361868fd293330a7c0768efe932f02f49bd4965899e25924cac59d0a29264e3f58566931f0ddc1048d7a899b1e5c266498d854e28e24c5ca3b054229024c4ca35013228e24c3c60d060126163c8946493031c5c1bc420d841a4f224bfc09312fb19a42e892810bd125e61d4938492bf0adc1e344f992be102a1e3c3c709f125ae104896a86af1bb41ab44f9868a13e24bbc3af144117a615285e892eb25c447749738f324aba4b8d4c3052225c40c4810f147225eca6a91810cd6024c37a49718312043c51c94d5281a29324b7c2a5034e3eaa266c3bb0b5e4604a40945326ce13324b6d4f115b125ae1ec923a89071a44241496983f61a3c14d8967817a50e2422c66b0deb4f2442286f492cb0a6c9a74963874e52d242dc62510b52586333866b1645257e1be8d8a924729a404c8a9691f704fc49145678e92159a115c6130455231635a88c485e30bc447d475786be1d5a2a4c1310a9108be1e9822e8f0b107c3c242c18e260b020cec3a903391b1623386c492b7017445b43358c2a0cd20edcd2303b508563a48214836f0f3c0db45e383ea178a140c45f050125660fa8f3c92af043c54649558f16026a4a9c09915111b0e58486c3164d11be1cb846e899b4abc010811889070a6c0d1420d874e52ca0e0c4cd15a1025615e86f101910126241820c808b0704024804501291fce397853a8afb15f43f94951817a2aaa390c03f007a1c8470f494fa85e2b324a6c0410869252e0e28ea48fe71d3c3f949498ad24aea4a3c56b0ad214da4a1c1ef20051c8e2da8722927f08148e5493d808200f4289493b80be018c9d04939926611da49bc71b031e194249ac4ff210524ce02094f29263001c49881f503ce40a2498d09503d24042496c5690aea12ca3f7c5d50fdd15fe2bf857c9257379c29a4929a4d64c5a493d067118a43dc35690fa918b1aa435990f88d931b2446249258ad6240c5b58534849f093c30982488afb15f49da8390924700ac05491ca917b081445e491f874e235248ec04108ed246e2b58d3a923313ac29a806d255500262d580088b1f163c2c48b6e922b14e429a813523ad244e02091e687330e6c1cc8a66922307a459b490f82ce463a201c3b90dd2100a369c6d3014e00aa072c91b14c2291c0728ab4871f1d3c101838e9177243c45d8a6e921f0d1c1a08aac921b1be43a0490b826a04c4054918091ef16bc38d88f70635242616185e125c9241e97e92ad0be124165698ad9197e2aba33cc6791a05240e2b58f2c8cf34e8c6df46738cf219cc06446d38da600aa480c58d0b122bda47fc7270e5e0bf247ec73b05de1d0a47dc04f1c5523e6326864f019123de3888727112d13c627885388f074c0c7c085108da704fc93a46778f0619dc33884050da6032244bc8970f051b4e27886d29187028c438c13510e102a605180a8917f04d403185368edf312c6238cbf1825043e2db810f16e60a442db810f16e6114c3d6876e913f0d7c36f86ed0816007c11c94e88edf043c0c28a550b6e114c0f280bd113d13e60e28310866f0714973410fa23a043c477833729860aac1ea8291087e0b7ca6a88c303120f4452683a10edd043e19b87ad076e05dc88e94df021e062c5698ad1155e13e456c9453230203dc051801514e913e626b87490cce32fc46888d910d6124623d84f909212276031853a90e304c4015433790e20cdc478889d223a23bc14889b329aa0f3c0c48a4d09ae199c0db94d2913b0cdc47888c3223a23bc43883b70522535444e8189117e2932478c189147523be0c48a449187062451e433790e21bfc47783368b73133457843e5879a02f42dc433790e226fc88e829111420cdc57c8aa311862bda19bc87106ca232c438854d04ce0cdc1f248cb826203dc0b143e597de0f9407b856d002a0814759410f821e23ba450c79927a521c6a6187b111de530c45088cb031621c2465c7b1119521c688e83b7298605dc54e869110e122860c594c3076e05dc54e8ad3155e2b6c450942f159e238c4698cbf15b2514c8c080f7066d21c654e8ad115b22b4c5578cbf017a133423d887091df041474f9427014600ac09a84329197514c8c080f7014600ac09a830b8e2e0c2c29d48c395d22ad445fc3a1296922f605191cb0ada0f92074c33f01d122ee19d8a7091431534569489f94aa294452c8a69038a0a7ca17868f2265179e6bd80890722176617392fb0f0617642f3489da8a651dc73b801b001e046244dc03d247d091e2d78246913300549c7476da89e171a38ac1d329f902a6054802a848f22641ee83bb02ca1d348c9878b048e32149f786e10dd2198c12882190f9e0b9c16180210129091e1dd878b190a1db412386e10e2922663c58d2306364b3c38ac2510e2a53f2387c70f04a103fe27780fe8d9f1b3c06c84f4912f19dc33880c891231a442ad488f8c821c9242ec3a9287d21462ec8ee09087167c2dd84db10b920de02f814290171cfc2a887448fff0adc98547ed8d1a068a3d8c3b724b11eb61b28b348f434a0446145e5a2ce32fa249c2ab113508d624985e4845308a411a83908eaf04140b146ff820602a45f746dd8b26504231fc68928b9177636e88bb0bb9012e02587a081c7012c071462580961ec22f2c04b1121174e02585d28bbb012c447449380961eb2165c5930db24fc20fec4770c7e)))) (q (q (ReplayFast.packedGroup 6 0x2dc218ec3d719761e3c1af8feb12f500260c5818909f2002444f9457195625d45988b2e8013062c0c284f90b6e2c441f48b6f063a2ddc2a0818b030a2dbc2db8b1106c62dc434b854d00111a5e1e88b6d0cd62d341528c708cab04141d9816505720f6412e84d8869f0d8c0828bef1e6a4a24010865502861d5a004c2bd0dda0ed400487f70cde0324202834e812b0d8c15e871703c61a5c34a8251012a494c3a04993857a1c5c0f18db704a1262615c8fe7021225ae0b4896a92e74b941464971a84e3cd4010928902851c0615991d885eb0bd438045d7a596383c320853a801317542eb80088d33445c34c496985520a9454449678cce26aa386d1b7264d0976386825c8c77143431d828c92c7135c52247a194e2331c540463b851245dc8ba863b042d1cfe0db818912f632ac2a08a46892f264c38a41b7831a1cfc40e8497030a0f344b8810f05221e84a2b94270126043c243851909ae258c14d8a97036e29aa4b1ca951a3e2c123d0ca53284229a224bc73f103a1e840c2829112c6297ca2b849692c73cd40c2810f14d225a4529449795de297c4ab8497053523c63348a188f431cfc40e810f0522062451c8969149d0a6e0fd829b0f421742138d42f11c6239c47488190fd209c239fc18d03161cfc40e489fa9863cd45c3473f821e530c5c38a8328ae1cfa43bc669074a267240eca99103723c440d80b3137e2a8c40e8873821e21a62a0818c903b206c059810517de024c79a8aa1033a2aac40e85190de9207640d889f09f1206e0c58a9c869f0d3c3a040b7a28215bc082816506be0ea41e982b9016e08a47e640b3830a2952044d2a7011202ca40accc715351d9e3db87668da31b4416148059fde005a3f5cb0709062c4a3edcb7509062d623c4ca670346294a39fcad90e7e2a223bcca670ba2294a3b3c51f09851d961cd88d4840b081493a473f8d22068a39ecefd059e0b4c7d5946720e90b1e1ce83cd058d1c66095870527751c561e691b2835b16940d646dfa21a0882222c6910cd207ec93b844510290f6e1ed871906ba1b1e09793a4888b0e843a488d308890b262c98a42858f07ec334874905920b1c10a86c685931d2459c82c9242a0882342c4af23c610a434246cd8026003c0a145ab8b561a4e34981f503ce40aa349cfed03de3e6a2d5d09d1f7a07a480a430da562365c37c42e78b565062138c3d10e9607ec34980bd0f520c34138420f85ce083a2c1c3750b050afe15f80fb275113e61b083af0dbe1bb427c4371817a0dc2363c29b2829131615284c48ceb16ac4b9420b841645e2246c4d10919177e05e869126e2206c93b446f8bbe1a5c38a40098cea00221cbc39708dd01161dd85af27ea0112361d35901da1f6a264c47b0e96166427487c711c621cc3bc852309911aee1aa865483770e6c19d81bb29d5156e3338a42898b069c7d6436b8e9613a49b49446846b0f14a4a4201856e0ceca44417f8d1e0a8483e40cf817a0a7c34884cf08f6199c2cb8749079a156c262887310ee0dac0ff820110d2234c3e387eb103a26ac9dc93cb02fe09ac01986010d8e033c0e381c904690b063c582c08d030f6c3c4419f8552067a32bc4cf2771195615c926c892f024ca1343e7817a2242084c0f9021200aa181c7cf0e320d74125873e858344d438c87cf06ba15cc2b486970d2a0b0406486e90e7a1d9a0d7ca4b092e291418181af07ce266452686670b2e28d41d38a4287cf06bc1488a4e860706bc124c5b10f1906be52281af04920c0c32a8a4d0cce1e741f393650d85195612481af060632ac52685970cce28f41d08a428607201452741af849206bc3ce8303149a199c1f39365146a258c51d4303849206340d7874b2682024c52685970cce133c4b08a46835f09243ce8457149e291c52685b308464d848fd819d0cce0c0c08b921101ca19540d78ed08cab045c9088a3d01ca3b4436c860f1da9115ea1b8a4e87cf1a0c05a89891cf109265229477191a197c3cd807b271a0ebc4d38a4f0dda045c32a9365148e115c267869f0d1a0f9ca81837f12ce2694049932104910f9e2bc85a10f360c6c6468671075e288403d86ed271a293c3a68295047228dc1f38c8d0cbe1e6c1d7938f0cae171a1f3c3e70eca4bcc36646578c9a0fe43a183bd0df619043bc88e708e222d435d865703de07d47ce46579db613fc8424655875e288409e89a700f61bb408b86e1271a293c646860f0cc61a0405a89890e4a195c32a84570af226a4156868d1c9239ec293896693530f5438686cd00361e9c6cf49a780f64d8ca4086ed247d269627485910e96192a4d1c3a7143126861d383a5160d26662d8888c92cf2c3c5928b2b163626645a046c38d1a0f44a1688e311a6259c36149978b2e290a4b0c4e90c95212e2cb89b4836b06d4015477d83f60a6489b467f83f60a6442544cd9c62225224bca4b092e133222bc5a108ad18fe23d868d0cfd125e5208a4519b221640498497149a0e6c3be449799b221640498ca7149e133c23d928f11c621a43cb84b527de291c32f849688df11bc9f944cd949613345228a410eaa1a0c4c6839b1472258451d84cf28c6235431f8a4e92c31d544b08255132e0abc527879120f126763478a18932f165c3aa89610d1e265c54f8b1c932f0e6ca5a44cd949629342668cd892cf11ec267899690971a4c4b3446f9096) (ReplayFast.packedGroup 6 0xf3e0d583e514d1096e02286c704b6068c88e91af021e063426b83ce84b7068c88e91af021e063412d83cf8a822ba212dc1a3235e0114004810f031a06ac2a7881d0e7a2be455a8667296a1a3c1e780b727260da4562871904b62cf239ec8730345153e0d1810f031a06ac1d0854115f2134ea5a8aa2808b1cfc52d40098012299c004804509a628d4a3b854f14c1134e0d1810f031a1504a3b8a60808b296c004c009008a134c0c48a4c89a7068c4df810f10d22bda022cad900131d5c39e8763031a043c004804504ae062451e8799289e134ca6947638e7a1504a3b854c8eaf530c39fc1a3235e043c4348ad28e7b22840d146c78f5a068a25bc1890356293a1aac3b70152456a0dac3b106aa25ac25b82b91f9a3f9c0da41ab8d8e06ac5c346f5840a021c9de46c7831606ac363810f0346530a363c1ab031a530c0d191af0a822b4a241c2a7151d095e4ba810f034506ae12b81ab090606242e8c1a3001228f2241c25709061e3c9b281a3048e25ea269c46f09a653ea241c189058a095c2db879326ca068c4bd8a4d09a60eb4a6994a908de25f40d38093000e4694270446f834628e212bc2570ec61d541eb86c708dd095e0c486f51476174439e810f031a1bd418e83ab149a447424188ef0cce1d2451e83a12762234446c8793116a4e1412b8a3e8e7b25ec37ad39f0ba10e161eb879324410a6e0d18a4d14720a6c04991a5171e0e142a645d18f260f5c2e883ad055a0fea2e8c1a3030a1742376c0bd14a91ba648483908da302f455446c796f20ab2237c97b1a0e11ba361ca8f034e29e20e9c7430e8a185c0e94697817a2a722f5d287268a05d22c5c39d034e162a107c3df041d176646882ca8ba31fac584458b856e0cf43614589825e4b621c6c5650985025e46987d9074e31ac0b7865f0126025a14ec3b10719026e38b89150135098e1ca829d27b1095e3f183cd056e4dc441d825704c61af22a9c6670676450a189c2b70625120624081ac896f0d544c444958b262d821f7c39507dd08a602782288907258c0d7431d858a1cfa06dc0db0da108160538204858300f408c41c18ad224920d1c31d034607044df82c0863b06140d1831d0f264e4414a81a3063a1e4c0e089bf0012295c1b294770f121a243e78a5914a206e43df431d8382068ca3b89bf063907060e08a8f0906070424a81a310aa12dc54b84911529120e2418494896f0024542449583820b02248d3d1197d0b060c28a528383070416081a30922002455a8af71202215457c839d280d1246160818514c10b061608a75096e068c1b285530a82063446584950cd232fc46c886b11a244943a488550b12162c26b84908b174f245784553874a068c42a85890012501c55e44b7858229d40e081a310aa0d9458283d10a82063446584950a322bbca108aa907aa23cc14a8c70892b469405280148583068c160829110d10b0600481c105820e742c4846f030a19a45218a688907068c3cc87b288df061453342c385860862160c18514ad07063d581a383162a2416084b70316068c5c38ad908de120c56981071a063a54208809303821252241c1a3031612dc1608ad90cda225446c886b11a21d242c581c1092111be25b818b05822b6444a88d910d619b45c3886908de2b4a160cb872302024c25b818b0582068c33584830dea2b6a160cb872302024c0d193e9001212dc0c588450aa60b042e8896517f517464b2854117f1154e629854118a912de0c581a315a10b661ce81a705b1120e4aa878b27c111be08384b71d290b062d7878b07761dac37486e10e9e059416083dd08de08642ec945287df0efca7f41a383460fba16cc33d05b1084e25085128347062c0048aaf170e16dc2a98ad90ba219a446c880f0346024c2f488328347120c54e85d111a244949e48adb07ba235c4118749073a16b4a2892d502f22b4c06f83750db215040c681e313be1a2455f81a307920adc10982dc8aa7062c2698009155e2e1c2db804528a603dc41981a7000e154c27142bf825e0afa240c16909010a8e1a382a28b730d74a5583d90d8e00aa2d2c73d2081163e6f391aa890316942c284810359161e4918af087d33de429290da876b042c215851686270cf41894235872a0cec11a4009801216241da83e9195615360c48a4687d325ec1dac18b07d200242c39141170613e42c741b79e6a509c9448021020a0d8c32a809513a1008e1d28022801306140c4818b076a0024585889f195616e2004c009036e0ed40c5854d284e024c44f85eb15a115361da83ef83162a22004c3b50012062c56c41b7831606141da83e916de0d8c0db854d04ce0fbc4c9869687df062c0c283b500121f6c40d43b5833a06de0c581b7076a227c65583ef0b7325d4a6c43ef876a06dc00494270126227c0c58ad915a217ac54441b7801206241628361036e1cfc9238a4d29aa28e414a87ec870b25d443441b7876a0b141c281b7069f14741a74385876a04145f78f35001214640498683228215a42b5836107520f549238655069e460c206829508660e1494e865d05261a241f783d1285a238c43f88d30b72088c0d282ff0daa1ccca7a85ab14fd16e654a942512ad0fbe5828a970b722bc41d288d4876b00240c2831d94d24f443bc40098012464c004831d076a062c0c285b716221bb41f7878b06c62dbc4e386978a82)) (q (ReplayFast.packedGroup 6 0x1a0c28e81650a320d5c1e2877711c6234c16a810302e210d419283230bde1b0c65f84e5099e2bba16ac7fd013a0b5416790a486af0acc539896f15110d1e0e788590146006c00a431da8e201e20ebc3d903ae4bbc7f34311900200542b980f70b11043e059810f0b460d7422e85eb0566064e56d8a9705462a02087c35d0112117428e81cf10b244743d880a3003604cca5580151ba21cb49c184df09762b9a059c0091572022405983d5137e064c1b2943d021e23ca0ddc6692815064e04487ad0165043e14a8009075a2bd453e8a93034e0e743cc8b010db2164c65f86690dbe235c46c836f1046203c16e8b3b044502ce08781890166002456483bf06760adc1d0808906262bb42d6819302562c0c1ee911d15260a9c3348c9d081e24840dd86d5108e2bd40fc87e3104e041c9b883110a2e145405d81c3085213b41288292862700241df80890b2e199c6ad914311a20a5415387e3224a209c5498cc704062c0c1ee812b058f4dc49aa8310821f0624059810f00120d740448755223a2a4c16386d50db22bd40838d2f0a2e4ad457184290ae613b43c3879f04a21a02163c00907863274150c34714f9043e0c480b300122bb46ad83c3021e237214dcdd11d25064e0048201159102ce059818900120f1494788eb021f21340a98a7c8167002458080890012091c581408981660224a2c8a9901125164059829b075a50fc1e9810f01120a6c8a98295075a50fc1e99341012626fc0c9845d28b202cc6198c0f12a213a40959371092e1f94615887f223a4ca45f1429b8536064c044945901662abc1cd80bd0efa2a140c9808928b202cc88e94b515650a6e044845d0166516455e420f8f2e0c6a0c9c08908ba51640598abb157a4fa43cb91810e962ad49f7876d0b8e024c274865f041e2aca087c32f155902260048aa701660224087885507c205ac0a2828513663cd40ed800915922c0c576812b0e0a52d43478369224e064ca4481c50fe2209214cce310eb5043e00480b301120a14087851d15ae2b24095829b15260a640048a930eaa0abc3348f3512e21a0c7a9429b801204ac1d9911d15da05dc57a84e9092d043ea2b81da811302cc0448285016f02dc35d408981660a141d98105139213641ab86d503b602240048ad716062bd41cd810e81130ecc082835d05723f340b28945284e3cd4044428580122ae212dc3731add06ae65f8af4831700241e083a115da2b2415085970aa5039e8c083bb0b5e05942f340b381660f8412d81ab235e0abc5418107223611740c580e70eaa147455582351536098c14d41ab80122a9c0c5c25b01ce02cc14291af07c20abc5418107223611741e187550a3a0a6c13181ab0cfe062a131c10704c6446a14dc2c50d0614640108daf25123aa40be8f5302860d7401d85a484c70d74131428580120a848d794511526024c1638669072d096e073828504b62aac2488aa284b70a6c14280b301ce0e841898af904b6447433f8a8e8627039c65f88d1224a02cc1e183e106262a0c490942f058e2a5a189c1cf0032006c2a1801504cd0a6e004828501ce2bd4553844716050a1600480b301ce117457a8aa70012117465f831311b9098e15f828502c502ce13180e701662a741d689bf286e2a8c5558cbf0f3a23449979125102902ce13180e707420f3405983ad268250dc04991530f3a0a54997829b0356140c0c5429ba6c603dc9a0911d0146226212dcaf9296a2ba2059c26301ce0e8405994b504b62b42131c00901ce0e8456b8aa7137e215457a8b030db2043e2c9936d285d039e0738aa9021e039c0ed845d160a1a3ca1688eb109a098c53f41db80122c02073c0e703b5083e265865283b705fc22e8aab0e960eec998809327d22a8c27487970eda171c9f78aa10996197c329417f80122a9a073c10f05360eec99883e101ce1e5c9f7944b28e60db40bf40e7a8a60eec998874d07c205940738797190a4fbc22e820e81cf0eec9988093072a039c150879727de197c0ed8a9727e62024409840083b74fbc2d781cf0ce2076a14dc10f05360024a1788eb062721341318a7c8537043c00482a116060f848c0878b27de512c06280bd1d59062e1978a86821f043c0c5829b04ae0eb4554868f0f3a4cbc565831314fd0a6e004818b021e2c041d68009154e1e64997832f1591062e087818b04b7447454182af018a1dc434f8a9d0d1a50720c5c10f03122b648c093e90f2e4fbc32f80930e962b4c56884e90b22171c265864a821f062c0878855008a06143cd944f24b906ae54b8aab0bbe2b32087c009021e062c56d85c50311062e0d5818b0356095e45087aa831726fc0628855180631940c58c688357002408793e9018a06246538bfd18a631340c5c9510d3e1a44274859108f6224466692e08313002456b418580122c0a087cc5708ba3162059c45d15b501160048b05286e2c02004c18b030a01144bd80450012043c059818929a6095c0d5911d234a25fc23742578ba210fc51e41ab91de199c12b818d0b1a4ec42a088d90a9a21ac4d78b8e821f0114004810f0165068e19e830e821f062418e875514760a6c88e88ef096e52d41d08a3c8167530c022c009008a096c0d187ad016606ac53483cf14be068c087818d0b1a16dca1788e311a615042a38a6114ba107c4d88a5707421d6c3ae86d50cbe34bc37a80fb0029) (q (ReplayFast.packedGroup 6 0x80c3d883b7048e16d41ee81e30afe245429c80f510e2040c45e40eb8f620edc38f81370b72240c05181788113011c0c680890e3e23dc88e80eb0037168c94581cf0032006c00a84de81130314023818d0f620edc45e88710a76089c481911900c60222087c00915722c04564849515e9040e10183b7008e06340b283dd03c61e9c92791c10d2a4b141438355049e17c433e85ad0af903fe09a80690a7503ae0048ab9154e2b5c0c58b008167002455c81ab1601019e34f84e100cd022608180f711f501262d7840300361104037831b01120e0c0248676811316bc10184030e9a0edc0b291772372225c161827f25b9019e0048aa704362bb2024c6e10ec2351c06440478112011c0248493069d012600480670092011c044865528b22a4c56480b31606133479a8aec8167011c04481b700cf002402381051afe022402483630caa516456b8aed15920e6c2cb812b00ce2c0c14c86d519e629f415a834101d5019e004804728b2022456b8655159201240828d7f15da0e6c1d98165071e0ad453e834106250126024804728b2076a024d457008f02240599443008e02cc024911d00ce2f5422e8aaf15762af4542808b0cd213449e4868d1562238c50c88d30b26488c55a86d51a95019e3cb876c8093019c0878047009202cc22e8abd1566518454240498166011c42c809315762acc333804880cf02cc3cb80ff00ce050a07fc79701fd043e0238aae81172aec55e94631509012655d8ab31096356a023c0b30112510c059845d0092011ca3985c70ae6043c88e944f023a022c0c9825a823b168c083821328a1043e05985a300920224087898f034602cc0248047021e050c08e845d0362096a08ec0b30b460124044810f131e04740d1c17728a20dcc94482b3290d04760598049008e043c0a1845d0239050e044918127de4f8420492890cc60acc4b9410f808e02cc07fc347271d011e02480b308ba168c3cb8047223a043c083945103ae1b5439a8163023e017c05580ff0402068c0dc87c30285068e059845d00921e5c023911d021e05dc1c994510b46041c0eb86d50e6a058c02f80ab09de144c1008241249e1474250809d01fe047c399872703462afc15b8705198e0a6407588e50ac20b3c13387b50a561164794420195b60f0c5828acd0676327454b41d7a56a145c2b984a10b81043e0598047223a1e5c024845d04b6043c0c9c0b303720f1422e819282872a1c3988ac0821f02cc22e80490f2e011c88e808b84b62afc7188904808f012405985a30112050c39a808b131e0acc087810702ee514428b83732512011c83491d8821f02cc2d1808b0bd61e5c024845d021e075c1e281930371075e059845d00921e5c08e410f85660a8c3418c59021e2ed20c9c171198e1e84154819283630f0c346824c828702cc3cb80490a3a022c0eb82d5051606c40dc814301be08020a1c14322350806100833b046a12542414201958a150c56041b1836208044689125198e30dc2a18c3885ab041ca288143a512050a145c0b301161e5c024845d04b70a8c56d4143a236058c010814283af02cc2d180890116263c3cb804908ba075c08e82b305aa0f14038824d0d120c44146825b05150c4697281490bc21754320890c85ab02cc22e80490f2e022c04485a3131e075c08e82a3960a098e5668af9152e0cec1df86e4823b2b6c56c811d22ce08020ebc17728a201cc1b9928920d21c0208eccc7157d022e0598797009211742d18089076e073c8d7911901be018402e808b078604741268689051a0a540eb424d8eee05c40dc408b8166012422e808b15b508069d8876e83af08d40c941a3987a068c5d941b984022b2a0d8cc450a8631420c9cacb158a22ec490411d959a22ec582849515f1022e55f81a314e5012605985a3009251cc2e385730116041c13191af28a2144c944812c811702cc024808901164474a38860303ad022e059804906ba11742d1938f068e019c2f5808b056606c40c9410f97d23134333896e80cf02241ec93e1056612e2024c08901661e5c087804928a20d74083803b02ee0e4c13185a3235e263c1ec81b90566019c344808b078a1ddc475884d078a0acc3418519023a169450c83e30b2e103c546408b8d0614641ab40498112012488e94710116075e1598dd106ba075c18e408b81660124a38911d021e1e5c1ae85a31002136c1888575294202948d18ddb24ca0acc04581b1878a0474947817191c623ac469884d197e054c53c411d952a0a8c53f408b85662a24539868d09890126059879708ba168c04480490116263c159915106ba0f640eb8289051e45dc8ba91b50df21d041958163020601e2045c04909be02cc1ae80890a3a073c09994ab0e5a4e0c02e84bb04cd012608780b301120f6422e85a30a3a05941a3898f0116446c99880f706ea0e4c1bd80150bd60acc08e870d06ba3f9c8e080bb002a1e5c34183d90a320d5c1e281710b8215cc12682d5064a012432787410df61dd447188d3197e1d742cb8ae880930d741ec81b100920a1c0ad832c864b1c4c1fa42d58e6624e2126c63f15dd05c62dd8585282632cc198411d87b2472c144828f0cb20932045c0b30b4602241ae8347131e1e5c08783d908ba14740b280212512493c2f582b300ce0a2431d868922ee022c8ba811d09ea1be43a985850b7602241ec82b30512) (ReplayFast.packedGroup 6 0xc4641a85c284c713fc131430b9cb605b477b4303a4ce0c0c85186b1213d0c0e93383030d564272181c6a724cd0b9e32c84b085bf427c0f4901685b704d498b414f847a0e42080c159029e3d6a06ac50f01aa0404a6b42d58ad61eba163c3ed21210b0e29185251ef90aee1b98dee84bb13541334257830e06ba117c59b143108b62b692d2844b240c945406b864601aa110c5a3008e0b0a0e5c3ad0459046627584f3023106ee379912e834f1e744bc41a5a4ba1e7440540918e5a33da046c17f034a02340eb822504a602440d39299039e06ec1a2822f048d069e0bf808d044a02440ed82ab04020e940e5825703ae094c0d28295045e1e4c14281bb030a069c0e7825d11a22364892880f27ee088212ec1db016621b44df81e284af075c123833d068a0a140e7819d1bee061410783cb24c5072e0eb82250556069404683d5039650040c28201050a069c7fb868d043e46e47fd422f87aa0ea415c825d05f5072e04881d7044a069404683d5055608040ed81cb045e5004142422f834e0d2419e81cf048e0c0c3e7820f04fa1b6434982bb0c123fca0e5c1cb050a0aac19e824704ae1f3a048c2ab0402075c0d2808d01220a140d3822f07e23f0a12bc85104a2529c798422f844a069404682ab0402075c0488285034e3ef4117821f04ae1e4c0c291b90d1a3efa117c1a507aa4bd2048c2ab011a069411283a901220e243a687531b82485c17d40918752075c1128253034a023416387990f26061416a8247057208bc17d872701210b5615581db04020b549ff81e285ab0aac10081db074a32ac164c2c9041d0b1e1d48257834a4cfa112c2ab0402197c074866905ce076a0d2c3610349085e1d18811044906961ad8365015a114a046c08d05563fba046c1a505560f5414a821704ae08040ed8669074a023416381e31956083c2c9875d11b2203c1118221012607e41788bee858f095c0ed82ab0402085c063804f034a0a54334808d074a31ac46888d9224a203c1118221296e024c0fc8241045e12bc49682470996233434493fb030a1e4ca2d42578816085e15584f90556184c32f90c92846003c02781d704a648341ea8851043e085c149822f25c9028e0518871086501ee03d8bc30dd6095c9ee42c3a6b606320abce4302ae399a14bc7850aea306a10fc5d523c906ee142834903ad05de8138f4d0a5240da07fd1b90d3103a628c8c8d048219ac10040ad81d2076c1428247015a05fc1ea91810126514c06f85af28321e6416f865f26ca075c14a940b040102b60eb80e903b64604049945301be091c14282b7067a03fc1008067015a073c120812312be20b43db83e681ff0e740fd8297034e203410f40e9848e0a141d680e9039e019c0bb8201041e1b6407f8669059503fe46b882305b2075a074c247050a03a410785a9079203fc0c293a711c621fc46993b12322090404980ad0402075c33485e881ff1e4c14283d7048e03a410785a9067e0e8415b8291031a03fc40f88d12762075c12092b301be0b5c0d3911d040103fe074820f0b520cfc09183a10e920adc1e487e310761c540fc817f01fe4d948c892b3052a08040eb809301be06ea153c1db0cce0902151d11d16210a8688e84528533231449386af0d6e4412145c47300824bda143c157049d098e22f918d109d096e2d985c90b8100260048c00835f00240d7424f8012342a126c009125d091e0048ac88483002457642358012155a119c0090ab1089e004855c843700242aa42138012157a107c00915e908060048a9283c7002453241d7801229f20e7c009149506e60048ae2836f1e5c9a841ad8b624d7a0d5c1ab035a07a47ac8525211506c61d383a114ad06b680785251e8906ae1198fb683472e7c5d48ba317561da46ad4193801206040d7418b84064f548ad41798b6220020b9c217051d050e3a88753019104d623a914882071e44081810e823b1684107410f87ba4baa081c70f28b903fe09587e3104e0b1a07ac4e905b61eec2b340dd80d24cea045c0dd008e063401185b10b464a2c265845d0152019c04580f5014a200448380fe81eb008c2d18047031a4a2c265845d00ce02a404580dd0b62137c07a80eb01ff518c13140eb88d64bf206ec047031a008c2d1928b09961174054806715762c1415383c50b624f7c05c8519067620044838aca804700240548b01008e06340118aed014a2bd42c9806715262ae415386692822234446e9125109a4a3c1f78b03159217c41ed89070e460054590926103c9008e00480a91602019c5498047031a00242cb82a728c220f4267802316061f0455340a98012011c0c680670b5e03ac22d8b0315722a4c00483c5008e06342d7845b054202e2052c1071b7e13ac0bb9451248a0dd405280a902be03740d6872b113903d60338047031a05946df817728a2340c213837b093a0cd2075c95506161e2c2a493e0815316a408384eb28a224f433c88cb02c604d4055408989424a6a033c047031a006c124801b0f5a011c0c68291223a012606280668037011c0c6911d0036011c0c683b702ee012437d871711ee002455c8b0116062bd42f291648093011c0c6808901d60edc0bb80f5009202a407bc7b1076e44640b988c3120502a606f800915722b5c564833b021d0126075890b28a6460429d822701ee02a407f804881eb011c0c6808901d6))))) (q (q (q (ReplayFast.packedGroup 6 0x167c28e804703be099c400819f0c0615cc2ba879703d6078c14b841f248647fc28880fb02161ccc7478d6300e21b4c10f41eb8012011c2cf93eb03b6077c1338603279223943da88e30f2e1a3427481eb03f21c1459e812b0a5612fc1b584ad0b2a299a0f5c0470012077c13386030f2e167c9f581db2792238c46984f703ca20042bc868d03fe296c56c886d151207ac1b680c5153a0ac4539829f283907fe004819f0306299c1cd859314321d6c32f86690daa1e8c52980a70762005407c84d883cb078c482818314ce32fc52b41e394c2060c56941df8012011c2688439089a167c9f581db0d1a0f449e488e511ce23ac3da87b7116a213424684c302fa02f423c85650a8614ac37d870503c648ac32481e51b9a077c35c41f993c62afa0f2c0bb0c9222c415482a515a62afc54e8a89021608142dc41e386ba0d8c5568abf02a629c20efc03b0082260a0edca6903062b6a0ebc71109e1073e29285231ea9071e8788f710a76149c0c6419f89b600220c4cf510a4e41820c2cf6b0a4e438a0bfca77150229aca308a7282cb164c43c8504824716c418841058d1a2a02073c0e7065e0632073c18d0e0a1e740a28305027a048ca1b810502ca0f549b280e7024e2a1455d86691f1a071c7c140e78f3a4d049b1874d191a50ec0734165820a06340938a98820b1e740a28305027a048c1b084068173115c3469341035e49742528c8d099602e41e5911d075a28e452683a50cd209c48be8a3b052a0f549c040f78cd2293205cc3ad0f3a4e1451f40b38532249c059831c816f172494540b3924e1aac358907280df190c03785b1235102560c3818114b5023634686911555014e16f8fbe8093427c84a86af207d008e02480232079012635b86ad2131008e3559042803f15ec279893f00550026024844f003e008c004833103c50126011801f057200241d9816507a60d4c6559123011a083c0298185136602dc0ed8593285e21dc471820111a60a8411482a703be0bea00fc023003e01240ce8188809301240f18187039d0126011801f0092076c00482910e2e062405981cf020a02540bf80b904820a9c6ad88d9101e03dca138d9b040102e601180b3039e3cd400440b3803e0a440c3818880a70674011401f830a01240ed82470046002402983611956083c2c9808d10ee50bc10088e5003e447441581cf0482048ca5a8369078e075a046c33f0045014e0c2804903b606241cd8053011a0a8c4318240811b01240ed839b048e0f2c0118009020a35fc1208d3711ba21340cf81d680a70624123804903b6080402981cf0012008c0f182010cd20e6c88382c88093008c00485af00924504227405383120d0c1e580b8809300244d98023809206240048023089d01260048049075a0a149c5938512ee02343c981db030a0e84029942f296a2e3c4718241012621fc88e82010cd24fca029c00900920eb49c58977011a014c05941e380120726023818c836b36ec0da41c7843e214439241c58f2e4e3a0e1c56b12b906e62ba85c28037516400d41a98306299a094c431181a10ba071cabf15a62b6452d87ff155d02b603a807d00c611da051d13b0c2a0964285847f0861025e3a4847b122e32ba024c0ad0011007e00486ff00ce011c082942701460632004c1e308a6002400f8b73012e02d404b80490482080404c866b04aa02341a286831cbe0a940eb409786ca2cd4024401f803e0f340f18009048216642298b73033a0e141b28793050a0e4c1d783ab00fe076c10082950e92026433681fb042e266c888401f88a62dcc1b28793011a01fa004c009003e1e4c5b9401f96e6002422981e306ca0f5c9c883f9286632ec14a808d07560a140ed83cd017a08042cd84448013061422981e316e60d9400481db0b360e9c00f8b35280e080200fc18502fe007c12381d7285e239c40c868f053e071405e826a803f078c229818507a22dcc004817f03b6007ca1788e311ce206404b81f911a6214c36a868f074e166c50c865f07560d941e98fd903ca0634071820f016613a415c8747095a0bec07c82f108f208dc0b485710962005427140e383c6114c0c28b730012076c00f81e5031a0eac7ec829503ae0f4c0bf83d1285e238c4738819012e07fc1b788d310a61b5447487e9116a20843ec868f074e166c50c86610cca197c1b2824d272a0ed415f82850dae06e41358fd3038607240e3811f02520ccc2e987d50c4a1c7407181a902de0b5c04981ef0d0a132c35f41b983ae05fc0c2868f017605f413082050da6005409981b90c9201847a489291e95025e0ed88d310a61b5434783a70b360d943a587a9056a0bf414280b3056e0b341da8247012e0f4c15f8295287209a405d81c3276e1b4a17ec68f075636cc17e81d701f20a7ca1c82690176070c0e286d3048e04cc351401f82fe166c43b8200801306141e8874b0cea007c68389770bb60d14142829507aa091c1008009073e0adc0fd8370868b023400f433f82fe023492343358dd20a4a18ac70507960c54414882f10561f1c43e88e50a5612f4a234331820a04dc219432d8b3a1e949a843259fae3ea2105c28904160a3210cc14304310c8e3968016863b41b4353906e86372c7c9e4431386262e445e243138cd2199c5c541f383e60c4c7d581f71fd90c4e0fa81f120d907ce820909d03e63ef20a3c1471e21) (ReplayFast.packedGroup 6 0x7547d0411380b2147404e800701ba044c06acfa508da0352089c5251e66148c7d8833900b2147404e80dd08964d4c76c8113027a011c00485c7055e392c0b6832314a10abe04387a70029044e2928f3308963b6428e80dd02263ea42398fa3055e0ad6979913c855f13fc02c851d013a001c06e8047025e0054043808f1c9605b4245800914c20abc52f41138a4a3ccc2918fb126a6334415a86a1114a0b0a02cc0dd08ea11ac2388fa91f4a3e8c0898fa1050e3b6402c852508963cca114c159035d016606e84751f52044c7d084711f4611ac7d28621045233bc7c782871db200f49a6844b028a3ccc1138059057d08a606e81131f4222a48e18159044d044e1148ed901ba11ac7d282b9058e03742358fa503ca08a40898ed8858f147429282c6845303740f2800909b608a215cc0dd03ca002426d81af0572055476c42b981ba11ac7d282b903ca044e23a8fa90c4211c47d1803d269a3e3c02d825910c2470c10d84f709fa044a163c99f1e6507560f2851d0a4a075415cc5230a4a0ae47d841d5827a3cca089cfaf05de226a06ec0dd1f4a10f47d48fb302261ce47d0411381ba3e9421e8fa911da3e8c3058fb30e5a3ec41238007008234547c7862f00b60c2416381d51ba24c5c0898e8c858f03747d2843d1f5223b47d18fb30e5a3ec4291820109ee200c8e181590465037698d80dd000e16047d686351f5226b47d188c90d4a3eaa06ec17b030a3e8c6c38fa881ab037406a42b5860a0cac15a42c391464cb47d742bf9dce096215cc3211e650ad67288f8e84470e7472f82231cf205bc1f982cf1ccd0a8e0f3902c84e30d3429282c6838f09c40e3429987520d7c20641b587b206d2145d0d511da42f20efc2b515b20a6455783a100120a2c56982a30b6206342d98adb0ad215cc34693c911c6239c46987b703be296c88e8a890cd21d743ac85630daa144420f86cb10e9077e00482a30b6206340c081df14810ad6004828b15a60a8c2b485730dd61e5c2d38511093e171a157c4db23fd0a661458ad30ae62e1414c8a5a85472b441458ad30546002423d85b315b61d2c2d8818d054f1a3426793c911c6239c3b387c6854700242cb859915b212d452d429985162b4c5a1818114810a2e00485b1031a13dc1458a41008e296c2ca84e90b662b6c3a581df15a211ec315428b801216c40c6854515a509a61d5932e83ff14ec235822483cb0d94071416782d2059c00a4129808204a20d1c5b10b8e170c2358dea81c709a40718a510346079403681da83cb296c19c87df072a0d8c52b41a3831a09a40718a5103ca002419c81a114b60d741b181f914ae04ac1ca82a90fce1f7c52a81db28ba329c34483f714cd03d62d8812d08ce07fa071c269034601c4004816101ea04b42e382d503060ce41ae83630e6a1e5c4ca80e281eb09a4004816101ea078c2ce829881eb09a40f281a100120a2c07a835d03f103d60c18ca715b20ce41b1806d155e063415b80f485170d8c13481db030613dc0f281a10b32002419c8aaf06ba07e415b828b031a189c071428b8e9613a4095831483ff0b5429b41a384d2002419c81ff0346078c449818d0c4e060c1ae836301c5068e0d1806300f2010400481610b3a0a2c49e41ff8346018c03c800903fe167449e84eb252907fe13480090672078c4498363031a189c5288a5b14ae299c1e18940834709a4004815f034607fa150cf1702da39b20ffc1ff031a0a7e44981e283ff16c40ff41a3801205842ce81a30533144c145c5170ae61cd42e141a3801216740f2826902be058419c8041025231f4145818d0ae6170c1ae836327d61cbc3cb804903f2076c382830f0186068a14bc041051610ba148c291048e23b485f4291a16a05ec86c428b8b3a1bba142cfd511da3f220ffc5370ad61fcc9ad40058b620b540028224837315b40dc41e58012167c13482850b624d6c0bc81ff06724fac1ae83630f2e076c0f2885f01c50a160ef818c84e314942918f8884db4134476905884d710f482442698012057c0b0911b0076011c1348221031a05e445687f284d300240b0911b0076006c0af8047251208840c680790fe611ac12f426794e60a7c54e4235889a08d2113c44d044d0996226841a84c3113420b421b889a086a109c44d04250966226843a849b152c133424788aa099a0c2c46104cd012616181848047008c02440d5a3e20c92069c0d301a903a632f80e88483080c4c742178b2e259a107c52d0d9d0806305828a83832f0c0044143828609b20ddc5a3223600f4467413985aa490a04dc499250901b6004898513021e4404d8717280a4d6c8a48123120601b48e6873b0c4e0c3204dc09b001104d688e82ae813716d438b8791069604e447e8135037616fc0e1809b038106ee38b8791027223f409a922709bd04e63c892270e2e0a443c8898502720df41b982b106fe26045e181bb041e1cec3a186f10402231c8908a82841f04d431886510de2261a0ddc1bb02720dfc1b9837d130a26045e1834b0f2216d438b820f06020be4378873706c6231c3c091211266085c1898265045305540d742179dfa0034803906d1f56413c3168910841f04e41b9837d13021e4438b820122560b6c3a142018f220bb439d813523d507fe004859f0b8600040f584eb0e4e4ad407d893b090107ae2758919255604c424041df8012)) (q (ReplayFast.packedGroup 6 0x9c0228053155a2b14004801b22a60d9403d8acb271a189c6838acd031a0ef41ea80bd011a132203dc0090cce507c1658a8711a20eac155912501ce253c54d4053808a00243ce807b288a00c4134946b01d2014c0b580b502da39e2029c07b07a60024a1f837513be06343ce826901d20114a22803128d61b548a9829524ba132c1ad834b0036166402980a905ee1d2c03f868b0d823fdc85481f514d501fe0b5801b0b322bdc0d6896080f701140b5811701ca014e004879d270a25dc1d580e90d063cba022c07b03820024013879d00362b2c1d381930012506ca198acd07aa52d454d4027830206bc1b280090f3a4e3c2e3847100121e74029859d271e4d7c00d802728ee50140c68099030206bc03f816b008a0ab403985730f061a0c07480b50372171c182832d2a1a037c36a86e301f6128c00a80a90e860fac44780bb0b56041459e409980124d7c2b9859d06c2034c720405380a6009c57c80090f3a006c04c83a906c207041fc8af707aa0e9c269409980a6002400d8099075e189c0c68181025606bca1f83d50fce2a8a04cc053156a0e7c0138af900121e7400d859902d62bdca5a866703022a8c69b81af26ca236446d915300622a3c05a946b101e1ee414a80990445014e029819281532a5c3458b0480a7014c1b08009075250fc1ea9153052a497426580d30382009c182801b0d3e023406280a91d723ac427f8e8108963a1c0ee83071d4902a648f86d080a7009c18280090036064c8a9836501521684a0c8d07133207141ea818d0d3e02340ee82ad023a08e432680ed00a60cf40688a9881db29b4068c12b0fcd02a60c983650012497427b8027060a1e740b5801b008a03a43418fef012e29fc535941f14dd025e25180858d9216ac2ea8e0e808b00248a9829524ba132c182879d26ca077434f808d008a06c446a4045818a2aa453f86d1129500c61b281a50011009e0c9819d02d6009c1eb8009271a16cc00d8365287e4d7c1d58ab5151e03a434180b50132399c19e8a78804f01b40c6819d00120f5c9c68305003613a40138181035e50fc1d580e90d060f5c004943f07560d948a991f3084618e43ce85991fde383c1568103031e1d142d586d5012e29aa013c19d07ae00249c6801b157606040d7943f07562a542c58a7e8037006c559802715a200c40ce8af08063006c559802715a2011452f83a900120d840e0879d15de4dbc1fc829507aa497455084cb285e1a3c47188b111a6191c88f402787c2006c55980090342061ca2c81ae8037002400d8aef004e4e34a3b83af15e22ba40188ac30c4e06342a281af287e0f541978aa08063006c5778977004f2b4412b8ad100362bbc16280a90341006e09381af00622b44004801b151a022c013401b8012006c0d0403180622bc4004879d06ca02149b28269154229dc0ee833715850216004822107a21d541628a8d016a03a43418e79215208547f78ff680630e843a480090b660d2c036845d1586063452f82b7079204ac2cd818315a20f5c211943f26be1bec1d58ae9151a03a436c84e901da1d7c46888d711b6209c43d80d1107620fc41187b9062e14ac04281fb05ba0b649ab80312401049e0938af103020cc2093c127030e2b42093c009024e0634124818114bd049e004812703022b0c0e58a5e8663297c195c45d0011022ea2c808a85c73dcc29390f4853b1a3487740bd817a2a6a0d6caef14ce026454a41a7817a29540c18a9c82230f8c84940fda8b2019a073c7951c35034e0738045075203f4088850f29d2034c91c885d0011044649982fe81fb039c00480fd0a1e1e74a8c40fd81ce1bcc17f40e78012121429880e705c60b944ca847105a9039e2428009035a031c59a8009090a1674a1a807b0d3e0234073829d0279039e0809131035d01ee0d38008808b0024a2c81af286e039c578800926c60444a1b8af901fa0ea4124879d00f60d840c6804507f213a409283d5092e2aaa073c00928b206bc07381cb00124d8c0888ac504920c9e2a2818c81cf0024a2c81af0492039a0e7d28f0d1a45ba0c4c1cf03110c96154826682a3391c0a88e6685170a2c0bd8247216500963188651236a474c0c7802486034a5498d85d5016d08be1178301087a42ca191c1a10cce299c0c18ad88053087401443218072107218ec8ed21d90096012810f1b2d0c567b785231f090c4e43293de862316c4965865d11710c3e3968534861b43dc21e90d4860308bc86242fb8e3e240a16fd1671c0d08be4d688ed21b902e616f82fb001202e4178866904222684346822f14690b7e16f8a4c85fb1b2c43290d685f7002451c879d05df0bbc527826d26ca1a7c96080c50d1a3b3a178ca4f05df00248cd81ae84db06bc88e8cd884d709b44d6826a85db0dcc3e942df80121e5c2e381af09b601f216dc66f064d00ce2fc803304c90b5e4c68a40859b16c4a7b42c987d2149c2918f6885870b0c163c5270a463a12161cec30a4a3a2215fc2030a3619ec76542b985723b141238ebe8573061421e8ebc855f0abc75a89ad1d7d0abe476843d1d6d0986365818c8413079401d8dcc83ab05e473788ed1cd905e621e89ad1cd502be1048203015d0376253888a81ab1f5c113405981aa016400380dd001206340bc928b0b46133c004925d0341044e109918b04c1035602c851d013a001c06e80d50226) (q (ReplayFast.packedGroup 6 0x220c001919704c9037631181ef02d502de03c81a308d614ec23a81e50a3a051405b80eb21163dac06e807b204103760f38057060e03747fa81cd0c5209543bd90de81d7068c235853b005207940a2807b01d641fc807803903d2188c1408727211d03ae2fd853b0a3a07d4393816b044e188c441901b204a1fd436d40b788d611d40f2851d028a3f547db8f3704623e5403dc0eb0bad00c619b8333069e13ac49d893d07de01ec03c4029866e00a41a7893b025900a602080290c32106405b4029844a0104014803100220a6c43892a28063089410080291faa11c400a913f000d00a6112841103ca00a401880fb08e2005484486b1211903ee11281e5008200446e888711d5e05f47ab402984020894020802901f600446e888710a7903ee0148201066e08940f2807108e20eac07a82d51266056c09b865d05fe438478d8247204100a61008337044a01040f2851d028a17ec0fa80291b9a04840b18471044e0b54444865d115603ec174402983ea17ec112804102b60fc416a8471119204b404489071ba20194030848705f200a41838a7080533964751802920450be67b68e8500523912174d0211dde3e546a191cf044d091e16781e717bd05ae0b5822684630ba406ec0dd044d0896020806308ce01e20c2c72d0a75006600c81850449006600c824702f642c200cc23121750046008801900f10a4614888ed135a3c6a148cf17087a3c4a122cad915b6296c55f93ff1511090e21e907e846323b48694225887a26b485741d789fe078a0b4c4890035058610a816922a9011627583ee802b0dec00a821505aa01140b0815b05f6075c1128311011e24c2112c25f06f6088c10a83af00362a0453f820d14a1075e1bd801502b60bec19b81d717ca15bc11182150d0608c42b8824307220ef430988c70fde383c69f83af068a097c1ef828d0176006c31f81da81cf250c832404585ce0054396815b0449005612282e7008a1c9c30780e703ca0dec10a82230cbe0d141d786830fde231c12f833707620be41be82d50a6a058c098811f02420dec10a801b263600540ed81f9079204ec0f680bb034e0a54a3d424583ca058c08f837b042a088c116825f007e21c41a283af0d06091449f80bb02770c6c0ed404581ce07940b1837b042a0d3c022833705aa22fc17382ff052200fc3a0853302750a4619b829081cf0cdc17382d501ce0a4639680ef0a69039e1a7837b04460854a57834503ca058c022825f01ce078c3a088070522140427e8f131e2a284c78b40e783ca058c1bd8215069e011411184770a661d04073946883f7100412381fa88034204476908887f30fe4123817b20910fe682b88ed2095014e0f881f70509002602980088117022c0044025804a0022180c30100110fde3e8800881fb03f40044311862200220d1c1a3001104a6094800881eb03d40044221844200221facadd001107fe0ff800887e322e400442db85b6002214bc29700110fbe9998008859b0b3400443eda86a0022037c06f001104e609c80088493092400441bb83760022002c00500110fa68c4800887cf4c9400443e5932a00220dcc1b900110f6e34d80088247048c00441c38386002212fc25f00110cb6196800887af4d0c0044225844a00221e9c6e700110f3e38480088397072c00443cd9332002205bc0b700110b5616a800884b7096c004422d845a00221e5c6270011040e0818008836f06dc004410f821e00221e3d45d00110f064218008877f1e3400443bba8e600221bcc37900110ede4468008875f452400443ab9002002200ec01d00110ea63d180088237046c00443a389ba00221a5c34b00110e7e211800887170e2c00442f385e600221b6c36d00110e763018008872f54440044395a6c600221c9d50d00110e26a2c8008870b5114004437fa87e00221bdd28b00110dd625a800886e74cc40044371a68200221b7d35b00110daea02800886d34d44004435fa71e00221aecca700110d5e8a9800886ab446c0044353a3a600221a7d28d00110d3660d8008869317240044347a50600221a2d25d00110d0e9c68008867f47cc004433da346002219bc5b100110cce2ce8008866316cc004432f8f36002218bc79700110bde3c8800885cf171c00442dd8b86002216cc5c100110ade2df800884bb16f400442578b760022111c5a1001108562cf800883f705ec83f41d182fa3d620e2c0090c7a167c0e882e7019106c634682f0835b16544d141a58012167c31888e1222e1a7207fc0090b3e18c407f41a18f3a00220cdc19b0011064e9f5800882d7471470541579b6a148c6e44151804e2942093c4fd03c504766f885231c4504162f781f5245503ee3118e0a81db3c0c2918ef681cf181c307874081a7018c99d40d180921adc16440bd830e29ca05ac25d003502a60d581f503ce3d2204cc18703bd023e267801a810f1b2c82c407fa642005a03dc15b258d014e047808723450116308894c8063422c100907e804f006c2cc8009004e0114a3b870900622b2c56683a70ab500c600480450f3a171c265870928ee05ac00d835b26864e1414a8393075603a403d9271152e161c029847b035e4f1436a803080f70114a3b80e902d600243ce85c7099650140c687090036166458281ad07a21d2c23d868d0c96148428f937280a702d4341858702ae112c0a840458326) (ReplayFast.packedGroup 6 0x33a058c63300fa00a40e4863103ca01741bc863722a202c4067c68d03b502c60359365011901ae156840d07aa455a02ec31d2199015e432863321b623b486082011d220bcc0c6805f059100a60018437066e08541d5801109d624f41fa82f30002035200fc337076e0eac00d83bf004e054447a8a67019e2952008c01f0342007c02e8907000610dc1e5801107e214ec3f984e70e5a058c06f806b01fa00a405b8057151223b405840b7816e23b4841406b8022000c21b801f0fe6017429d83f1000a01b41e5872d0df6137c26581e303b61a348b288e7116a01ac32f843d0d7101ae8b288e309ce132c21b8de71d1e0abc25f806b095a2b62035c437045e01ac1f186b303a101ae21e917080230f2c02e8003086e01ac0088015045a0a2c1f3832280230cdc035801f00da076c346886503c6057c1e5805d000610dc26f811100221cb4495865f01f604b4189401180d6078c0af815b00ba000c00880ea825b1a3407d83e3251e02dc46f40fb95b206b452d401180ba01ac19b81e309be04440af815b000610dca04806d079600044838011052a03ec096892b0e8252643908dcc825b000c21b833728121c6c06a867322d5004600f833709be044412e886502be04c402f8003086e50241e5826b002244a401582af007e1304159812d0e361c9c339861b096611fc202412d80da0cdc49587410cbe1b5435e88b311a63cfc56c8313160904460ad820881f70f8c12240eb816e24d478540b7886e524c121406b8262017c0ad825f06aa02ac26f401f803e0b9a02ec1e5016e019410a833706f6126c000890f008244ec97b820100d603540b1801100560174030806d22ea03aca5f80fd05662014539808b14d503ae920838929d2364c14982b1002e48aa058c0b10051035619b88710a5a0582035c04100d502de0328215066e068416e40b181162b4c56c86d90cd20592035c20122761d02019c0332115015e07e808b06762a1a014c38901fa2a140458aae803f0dbc003c21509bd000e01480570006001c00f89ad066e0b64111822d002a0f9c12f851d028a01ac1a2809102b60c8c1318f2681230cdc16c834505ce088c116801507ce097c01881ff0e4e0c8c27281e280d708b400a83e7011d007e02b800300520cdc16c8223045a00541f3825f068a0c8c04790bc800f015c0018029000e007c00a90c5066e0b64111822d07ce097c1a28322803f03bc19b805700060b9c16a830e800f0cdc02b800300520b9c16a800701220cdc16c8223045a00541f3825f068a006c267832321ed001e02b8003045a00a400a83e705aa097c01881e5028a241c008807926020c44058803f003e03bc05a8007212a40a47928e7301f5007e17382d5066e147429a81fb0e5a007a02bc029066e017c02e806300e20fc42b582dd00ae061442b82ae80af191c15789ad110d00ce4d6907e800700a401881e50a3a05140018073007600fc01e890702c6015c05b806b0066098c7da40b79e123c1c07789ad1e1500ce1aa851d00d6191c01992cb04c6398c806816d03d22942035c06b0a6624dc845406b80d641fc077908280d70d5403580ef024613fc0d081e280d70d54075405783ca000c01e816300760d540398907007e00a4018814500ae4b2c29980ef00d602dc07580d481f7079c27f8b5281d713fc0f180dd83421d0a06ac355016e03541aa90c7054240741848a5881ab07d44ac818314a102de05b81f5135a3c64776830914e102de7948ef1061201ee0f38a7080d70d5405b806b1dba26b4771406b80f605b403540b79ca626b4726407b9f26093c7cc406b80f63f240358fce80f726b427f8ff106122da2035c1ef06122d2a02bc1e5007a00ec1aa8073120e00fc014803100ae0524035807b1dbe393c7ca84ff02da2da418489371fb901ee0f28029006201cc01d803f007a241c02b814900d601ec77781e702923bbc53c84fd1e4229c418487291e4501ee0f28029006201cc01d803f007a241c02b814900d60d5427f855103c60684091406b86aa3c4c7358fc5203605b416781e714b22d2418482ff0e5242da02bc03d00760d54039803f005214740a2801f02f20a444d6816d1f8a07d4528401fa1620a1478d8e6f059e13fc07887cb110608ca001c02903ca14740a2807908d611d4001815b0066007c8588f1b09fe00dc11a8883232e1f2c132860501aa17f47ea8f8121ba0b141ac80f11cdd007e0a2851d03ca00a40ad803310e204dc098833700f2059c03d8f13044e220c3fa8d431f8a007c0f781f72036412432e8e0f03ba09ec2bd85d516660faa00fc51d044e22044608dcf066e02dc29a90b70c3e05ac2e685f300ae17d43859319037e42cc184813f07620b941ac822b203601ac141801e816f089c445883926a6406c311816b0be6015c2fa81bf21660b143938c9106a20444831407b828a14740f2802902b600cc09b80790bf2098c1138889115633bc7778e0f238e187478f816b0d4a07dc0fa8f1d1dee324476f4033a0fe422c1318f08800700a403c847508d6079428e814502c602dc94f80d500f6000c83f908b1eae423c27e82331106465c0198e6502fa493c757407b80f601e206ac0572162180487040578bf217dc85a40038a3a000c81090251e8e406c27e82271106465c0198e5902fa493c751400381ba42c47b590e100ae0c1c27e822701aa)))) (q (q (ReplayFast.packedGroup 6 0x38c04a81450122002c0718095014e11dc0a280b7209a00dc27f811304261224245888320da39748cb835904ca181402c40b7886e000c14381ef0a1a4002053d04b20ca40f41438ef8812b056c0024091a07240fc1278ef280ff07ac085833701a900c61cc87de800f04ac55f4005800a01cc003800b006211d423985cf0e661cb403b811b03fe063404a8127038d00c600382f7062e00140f2816300e2002c0a2807f0df61c9c01880290756067c0e4857323de06140ed81e30ee6238c46981df03520f140b8839b0b261d7432f86690752060c52b8a53014e0422018c00705ee002c018922b01fa05fa018c07f000e0bdc18b80310c82383c38f80908063001c17b8317016e00c4048c00b0392076c00d8145011e06140758ad9041a296a018c07f0df6001c17b800500e203d40018031011e10dc04883f104ba139c07c838901fa17aa07cc00b0036076c0f1874b08f645942c89368816f001c17b831703ca002c00b8295056603f400d81db06460f440f6407f800a001c18b81ff03ca058c0058741253e06340e4807f016e11ac286808f126248aa05bc46708d608b40e481e500e2002c10a83ab067a12ac037922b2352087c11f801680ff09c40828048800b001421b80032529001600284df00520724005818d000e132c17b81e500fe191c399872d038e09c40ed8085016e028414f40b784de2abc16885ee810b0f8c0e7407f800a137c01481c90016063403f8191009101fe003800509be00a426586fb05ee0724005818d028a06140ed86cb22ca239447387b50f6e130c263856502fa14aa002c007028a001439680650031001600281a30319001e0058221000e0b9c265807f033e11d40f2922b016e0cc400e835d06d21a240758ad90442002c915801b0cce007434a874502060d2c0e993d70de20212075c01b05521d940d440b78442002c03f82e70996067c915801b03b602dca3082a9078a4f7c947865f064623ac5018223109a46640a983b9150902de173807f033e002c11081db0036077c52d82dd041a088c56c407f80fe0b9c2a880eb252a002c0c682210d9648ac06190e480ff03ac94a818d0d960b8a003c00b044248ac0868215044615b415880e301d606341738163007a04b4003807108d611d406280fb016e385c03f8683002e03e4084813f06b2472a096c00b01c6058c173810d0666088c2b8856f01d606342c080fb0aa21a7c6cb8c990efe196c3a282f50d9104360c9800b05620884075814505ba0db49158185021a0aa483e410d8016077a07dc00b056209c40c483e304cd03ae001836f086e251a04bc0d7106d007e10a82d880170d5c00581c903ca06841a2801f067e0e7c1a183ed033a0f3c9688551042a1d14364816b004e52bc30b85ab14a1007e0d0800b031a0d5c0e4801f070a341c1ea808d021a009c4e282ac803f0d140d08357001607240f2801f011a0f54155837f28660ddc04b839d004e1a34534401f868a06841ab800b0392079400f83d505560dfca198377012e03ac1ce812c81d7007c1ea837f06ee0684a19835705560d142658295001607240f28097073a05ac1e8917c812f06e426f8b8901d6202c8a8821509660b7442894990c1e15cc49e917f25c60a4a00fc1a106ae007c13482ac803f007c34f81a1001606340e48a69004e0e740628951252a03ea00fc00b0d3e06840c681c9021a009c1ce929502ed002e1e68029000610dc0f2800b03420d1412492fd003e1a0c14c8fef02a2146404b401f8022079459a801e80230044005c003086e0cdc19984eb06d6002c1fa815b24f108be231819a83d70cdc022842b01a904365348a590dda2cf2050c0a106662d0c4d8847105b1035606a81ea814326c40868363039900be017816d01e214fc0504139833e04e2115cb0d0756067c0c3834503bd086e88e805c841708b41f341fb92a6296a0fbc21b231609920eec61506923e0418f8b33096222120e8cf6b135a3d820e6c0411b9906c64a482d8820f006421b800280f7132c173407784be0722032c04105ce0b540d0831700ee06bc032829712264bfc05a810700f60c8c186407785ce0b54020821506f60c040c6807707ee080439983e51062068e43282c880ef0b9c0d0821506f60634020830100ee0724365886521a60646061922a80ef06344c880770572017c365886502fa3da20c2c0cf039206c20bcca690e0a29620bbc6cb053905ae013801b0cce299a0b2c0270dd9057e0d0839c826f0acc1c382b082630604534405180a2033442d841c825b009c534411187b2082a07dc6cb1d8102de07d80b7221e1ab483c40fba21202de05b86a50d6641f205bd10b0d5241c2058c499243100ce05b8032812b025429185251ec902560c88f6080f70d3c94a405d812a336202bc6310c660de402e84cb00ae191c15980fd052a01ae06788b103b5017602b86310c660de431982d5033606340e48631019e0bf202bc34506ca0684405863302460e7c02b86370c624544035936504d2063403d8163253e017203dc05f0d9a01e202ec2c704e217bc4a8870500f605da02bc05700ba01f405881a101d502c603e805d00ae02c4075c04103ca3734905880a816301f415982b10406017431880570c6e095c39c800118fa126c02082010fba373414983810a11017602b84df0c6601f4318805d06f200a40e480b10342) (q (ReplayFast.packedGroup 6 0x67c03b8009002218640269303018e107c1d88025040a012402d804b03ca0254038816704ea4ecc009800f0d0e18e447f828d03ba15d41ed400f818e4c0c1d88013071e013c8a2800b00a617b415f800f0cbe0aa45698adb14b62b6434681ac80a709fc8e486448093002430c8b33042a008c0cf800b0092003a025c4730045012615481df05b100b63268672804b0854011819f0012013c3d3841f001600a40388e8f225213d48e084b102c20c7c00782a903bd008e004803f03ca02546e6401380160ac4192800e8013004c0148095031a072401280610c6e3a4400492e323d200ec2c7800b053d00260098025029201847488637012a002c0cf80730012008c15986730da6246c2c44023802600940a480611d220024039819f0c6e07841ec8095001e008c1018673040a1b4c147891b02810096009800b005a003c1928023040600940cf816708e6002414682ed051203fc1be838e801300248944025804a4544146402d80260044016819f0092015c8f44049833e45440cf802500160acc04a813704120aea016c145016e002c159820b047e00ae11683e88047002c4b440138026002c008803b0052079404a81c9000a017c104819f08ee059c1d584210952096c2bb8e8f013a008c00782b1056608ec36980d7015e0e448e4827f126216ac06786b105460c0a011c29508921ad40f94017835600b40154013802200a40f280950392004c0cf8477123a0e8c0118016805b07d40f780e11f29005e00580170566067c21083ab0752096c0ed81e30cbe19ec0ef81a9251e459c36e402b805602a40f38525204100ae7ea85251e75008e0098011033e11dc21081e5038a00ac0078449004607c48f8402b802600440cf84770842059c038891d001600a40c681e505620acc139827904f61b4c02d809d0c8200b40fa827102ae00aa016c029031a012408e802b81ae053c1d44013802202540f280290016121c061805500c201e4009802d00820754019801905220a1402984cb059e065401582b105663f9413d8211040e0abc041809f0f7a1f1402587fb0366172c2f98f630192076441b4055802202540f281cd006601540fa81ef1f2a524c7c94055850a079c81088ed20390046112801100aa067c116833c80ab0044077805500c601ac159819f086e119c01d80ad03ca000c286801680d7057c00840638022089403186350ce601aa031c22500aa00440cf843700c622dc0f280030a1a005c11f89490755016e10a80c90ce62e6202ac01100b60152035c19f0415016610a805880b7067c10a863508ca1834064805988fe445c1ac83e880ab0154008819f086e018c233803f1dd6000c28680d3235217540de805b00b20c9414680090181016e11c8237068d015600580631dd5004694a801100f9011e59983a8805f08541bd401582320fc2007c02b09960054023802f001e01cc08391bd04d5011e020802f8056132c03b81e5002a02540058dcd005e0164915402f808e079404a8dcd000a0054233930300aa107c02d801726a600ba02dc00b0056132c03b922a80ab023c01540478056132c0f280951b9a01dc005922b0056132c00a805908ce0284173800503ca02540179353002e031c24283b100521c9c47f84d9012d00be01584cb00ee002c0f182e705aa079400a80950336063407683af0e820c5c28084fb03b624e41d581df03520b7c947402b812a00bc00a806b000a00ac0f280a708d601cc0388145010e011c0c6812100aa413477d84ff046a020444140558016063419b81450c42089c440806d243e096402d805501460a1c8008ea70cba2c84927856b01224142051c33700163ba473f865d1642493c2b58eff012305d40674087a0b23bdc1439048808f0254017801500d600ac0398145008e413477d84ff0102220c1094081806e465c3e582650be618142fe8fa920da06fc1ac82c501e23972023c523008e00bc0358005001602048299353200207bc915408180d6148c04a8005005605141438f0326a63ba467788a92386084c27e8f010e4e3c12035c1e5002a02540178145012100be015847108ce415c0f2903d002a0014017806b031900be16a81e5207a01dc00a809500160484188802e80d701dc005852320d64d4c017c0e7245500ae00a806b0052063405a9295010e0054014929504d6126c25088c9008207240c6821503ca0254449843d1b2240ec77b8d8f20b6396c002805f0616418c12b83c101b200ac040802f0146141c79c40a383ca00543a0402f841e10a4050802f0c724172017cd8f1b22085424380a320be0b4c0a1802f05b619a45b340b583ca005404a814500ca029a035c1e5002a025403584df20ca029c21e80410862415c2ea844280d7005404a8003025210dc1354015812a00540c6802918fa011403584a3001601dc82581d71df101ae014808e802b005403580d5016901ae02380e30402191c00583cf00d5038e00a8893008e025400581e3065a1ccc28b40158a3a4c4c23a801520ae148c173872d20d50056239801508ea02540478077001608b41d5813907ce0cc48a581e3019e13fc82840d58996051405bc47300c902d626580b507f200a49894015812a3bd4265817b08da025400a80b7031900562658029002a05a477e40b787ee03b202cc00b08ee038c21b8095000601647798efb03de143477440598016) (ReplayFast.packedGroup 6 0x158c21e84c2802f0c4c178401584960f1a009c333290900461e883c315b5003e0fd801a800700340d0800306b6002c00883db035e003c09e8012801f003400581a10776000c1b08015022e00441ed801700320edc9b28683001d0066006800b03420eec0018361002a039200bc00d0342000c00883db07760594062800300160d6c18c800d00060044036869f001606841dd8361002a045c1ed81af011a3a1c0a58e80802b0034001801103420f4c00a92ab07ea1cac2318396802b003427581a107a60ccc001836100220eec005844b07fe0114395822e800700340d083690005003e28c8f2e800700340d083bb0016003c001800b06320052007c115260d000e005807d0006068438f80dd001e070c07782cc801f0684001871f01ba11a40914003801e008c0d080030319005601181a10049003e00582b4801b003c1a281a1001a002c19885790aee15a400a8017011a00641ea936506e20eb49fc88170022067c6b7802104824a2419a401780560cdc0078023002a0494005813d068a00342b48573020200441b0801708e2055418a8ed30e56144444d4015801e0d140d0800d066e008c005835b039625e400c81010136056400a80e51e1d00361b68337001e002c0d0800d270a0d6c1eb827d056a160a006c00f0342008c015800d073a0932006c33706623954007836d03424d9401691750056009c07492df02f20032016c00f06da0f5419891770af215dc1ca83ad0342072c40b83fb25f609da015c3370319005e19b846b2529003e0078017066e072419881a7005604ea00bc337001e0724198801703b500ae08f8004802f0cdc00781c903be4a3c475884d11c6234c0c183d10af215dc915815314ae070400b803114a60d0442081f8802f02840e081e3035219a436e4015866e15cc1f784710161004e0c681250029003e04c8337031a0cc40d78a4f001e0e7417386cb0022219400b801303be424c3238084802f004419b852f25261d0a007c257035e0cdc0c6857500ba09b40158033006a1cbc396800f065207f4063934d002e00b2007c065001d00d6019802b04da0b5c19b818d05660622019c337056900ae01a802b00ba095c18b81af0aea1e9c03480ab23fe00ca01ac337252900ae136806f005600d4159828c806b0cdc06940338662293c19b818504da28e452094c5148e29342c988f080570cc452781af018a1a7c34692c1131600ac755402f8a22145c27780952609000e0928002805b02f451b402b826a0172004c00924550096001814d028d008e00580b88007000c7bf802301de3dca011c07b1ef600540cf802300520982011c07b1ef6009400a400380f63dec00a819f135a10f47b38f73082a000c362401580f63dec0158f7f005a11c42358f671ee617e431080231e8200e400a8f8b09fa0a040fb81f503d2148c7af8f4d0e0e3e3200ac07b1ef600b42388f6700463d0401c802b1efe11ac7b985f9002a3b5c27f82871ebe07dc291872b1f1900560118f41005a01ec7bd846b1ee611c47b3802b1efe00f404a81af269a3d340f480390c4217e49028d0f114e0b148cb8015064e0992011c02f1f160ff47af8023045100be01181af005e055476b402f8056008c36a92f3005e0b041758744805f01ec7bd802d08e21b541c9402380f63dec01684711ece00ac7bf8145012a008a016c07b09be3dea015c07b09463dea011c24f1dad0066344805d067e0064346813080331a345274013831a003c00c8419011210b4126818d05de004a00cc18d001e0d7c24f84a1049a0bbc02e818d001e32ac2ff80138d9643ac3658fdf1ce2087451c400f8026003c58682910032003c0f2803307c6002c0e4800500be296c0b68a0903a9006605c826d05ad003e0088033001e004e04a807c8023079403e400f803209ac00780110522063444986cb2162004c142860500461fec8e887c90641008e16784130b95004e8588037183234fc01f902121ba0acca3f8079032e17f411b82af00be075404181d1091e0142008c339161a0a444d6843d002600447e24013887a06344498d43059e00d42f187f9060a1f3407980cb019a20dc0e84011807e010a007c00b00f900260048023001e004400992f300fa009423b841f042a0b641b6802b223a06ec156802e8057063401580b900b900ae2a2818114c1004e0048013004a00ac0078009002600940d28023002208544ad82d905ce0cc439692f3031a44f416192c1011a1ce40804023866e0024011400f8012009410a837b0012469c004800f00fa0094023801300760104257802d0565010610a9339036100ee00480130082003c03e802505560f54116833d07ce00ec8ce8607017e05749a683ad27f20e0c10c832f043d011e008800f00820024979913d004a01f423b891d269a10840c680171a7e011a020c009001e009402082b30012003c012821b00830fcc173402f895202ca007c04900820044004800f004a01f49a68075115e1084146805f04a200bc0c6804d00960622026c28d031a0344025c1111be501260088009001e009423b800900f9003e0128013001d00960cf807c802711cc03e400f8026003c012828d029218dc1ec8172804b256c1f4857500470eac03e4013842a181c4a484af12b622dc030828d0c9e0d4c15b400f84a203fa004c0110012008c0cf800f08ee016447c400f8046))) (q (ReplayFast.packedGroup 5 0x1c3a5847b054d0026006800880170f2c56c4007800a000c56d82f706ba0e2c001800500162a74036818d0696000400d80070fcd002e00680010036000c0028ad90cce296c005806d031a0bdc00e8103001e024c008818b07622abc0098ad306660f4c00a84df084a00ba009c7490b3211442ec401185ee043c081818f000600140058203003a0f7456c83a70002006c33387490b3201b40c6834b0e9e29cc129801127ae08f43a2839100262b4c228886711a2195c27e93ca80271844009851705c2036a008c2f7021e040c0c78003000a002c036818d00220f3c56940118002006c33387490b32000c002845110ce234432b82cb082253b4557400f80da063400180050002006c23d808f074e199c3a48599135647f443784e709d21f84569816f002a037c1f2400b85ee000c1c5800100360014544866b14b6003c2cc89ab10d60d7446c896c800b0034002800984460c5c16e40058002061c0d7801b000a0e24033808b06561464a628a95132e2a5a002c0010036060c53387491ab6165c46d800500da06341e78adf14c10016000801b0306299c6ad88d1224a4a3c53440018032005c00583e100ba0034004834d002e0084004800b07c2004400f928f11d6213447387b711ca1ed447188d30d1a1d2c27b800110ca06a4002839b023e01fc0c686cb0046130c38186fd0ac611f43ae8e07033219942ee81532455007e00681b6802f0024115800b003e0f840128016803f02940e44017801a002c1f082d714720eac00b837501ed0026005801f004208ac0048029148e28f494788e311a60f2c65f8a4c804b03f413640098456008400f8025223a002c1f082bd00110096006800b042a0b6426580251472060c1c48a52804b0094045946303822932012d463038206a2010c00b07c2009454b81db0016022c010402580160f8488e81da803f00341d5801e8043061c527401f8016060c0c6822b003e07244498a60803f224c523400b801a085416e800d0006007c0c6831707560004005824d1481002e0058003004a2b6c3468ad9003e07240028a5b023e04cc09793c90b360e9c18d88e3143202ec34b88d30cd2214c54486d5036a1b4c1da8904803f0854010800b000600940088adb003e1a34265890707962b6402e911d151219a48be82a514e5007e006801e804b0d2c005c003001500860cf837a8017002c56d8019842a064a005c00d0ee2006488e802100160eac55f80cf285a239447387b50f6e001408f8029031a1c14011c8650d960e342954021a23a000c02e4019801a085400183ab05b20b7454484cb062e4f243468ad911c6239c1d2866911a61edc45a86b90eba) (q (ReplayFast.packedGroup 2 0x199c2cb83a11431003600280070002006c0068ad30b22003c56c8667041a296c1d983730126085c433886b224a23641b393a6801f00241e5818c801b00340028009031a001c000801b09d632ac1a78a5b09be16641068ad924f61bdc32f83970822118c32b85351092219a004c001003600140048ad90b2e) (ReplayFast.packedGroup 0 0xc0028009031a002c002800d155e001c34680010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36093 : (runProg 6 (evenMask 217) (s36093,get4 s36093 0) p36093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7568,(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),Z4519,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3725,Z7689,Z194⟩,⟨Z1184,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z6062,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z7049,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z495,(R (R Z3990 u8 8) u72 72),(R Z7811 u64 64),Z495⟩,⟨Z1358,(R (R Z4896 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u44 Z2152 44),(R Z6232 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3015,Z7235,Z3015,Z3015⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4148,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1491 93),Z5172,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7390,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z7599,(R u65 Z28 65)⟩,⟨Z1117,Z4652,Z1117,Z1117⟩,⟨Z1750,Z5615,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z6664,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z272,Z3773,(R Z7722 u64 64),Z272⟩,⟨(R u56 Z1210 56),(R (R Z4817 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1963,Z6104,Z1963,Z1963⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7094 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4016 u8 8) u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1396,Z4960,Z1396,Z1396⟩,⟨(R u44 Z2192 44),Z6276,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3038,Z7262,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4262 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5342 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6480,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z7501,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,Z7638,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1138,(R (R Z4740 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1811,Z5670,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6887,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3850,Z7746,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),Z6140,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7141,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4048 u8 8) u72 72),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1418,Z5036,Z1418,Z1418⟩,⟨(R u44 Z2243 44),Z6368,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7319 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z934,Z4318,Z934,Z934⟩,⟨(R u29 Z1555 29),(R Z5383 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6516,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3375,Z7519,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,Z7658,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R (R Z4761 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u44 Z1835 44),Z5797,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2736 56),(R Z6981 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z460,Z3881,Z7784,Z460⟩,⟨Z1336,(R (R Z4862 u8 8) u72 72),Z1336,Z1336⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6186,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2973 124),Z7207,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u68 Z605 68),Z4095,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u124 Z1452 124),Z5117,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2298 45),Z6408,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,Z7353,Z3195,Z3195⟩⟩,⟨⟨(R Z985 u84 84),Z4388,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6556,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z7540,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,Z7576,(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),Z4536,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5592,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6612,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3730,Z7697,(R u65 Z226 65)⟩,⟨Z1195,(R (R Z4802 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1936,Z6070,Z1936,Z1936⟩,⟨Z2787,Z7066,Z2787,Z2787⟩⟩,⟨⟨Z499,(R (R Z3998 u8 8) u72 72),(R Z7836 u64 64),Z499⟩,⟨Z1369,Z4907,Z1369,Z1369⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z7239,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4156,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1495 93),(R Z5317 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6452,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7395,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7606,(R u65 Z32 65)⟩,⟨Z1122,Z4687,Z1122,Z1122⟩,⟨Z1755,Z5623,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z3797,(R Z7726 u64 64),Z290⟩,⟨(R u56 Z1219 56),(R (R Z4824 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1969,Z6116,Z1969,Z1969⟩,⟨(R u56 Z2844 56),Z7113,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4025 u8 8) u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,Z4981,Z1404,Z1404⟩,⟨Z2209,Z6288,Z2209,Z2209⟩,⟨(R u124 Z3080 124),Z7281,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z897,(R Z4276 u84 84),Z897,Z897⟩,⟨(R u93 Z1527 93),(R Z5350 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6488,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3323,Z7506,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7643,(R u65 Z69 65)⟩,⟨Z1142,(R (R Z4745 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1815,Z5720,Z1815,Z1815⟩,⟨(R u56 Z2647 56),Z6928,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3857,Z7761,(R (R Z352 u79 79) u103 103)⟩,⟨Z1311,(R (R Z4844 u8 8) u72 72),Z1311,Z1311⟩,⟨(R (R u39 Z2003 39) u47 47),Z6152,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2921 113),Z7163,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,(R Z4058 u84 84),Z568,Z568⟩,⟨Z1427,(R Z5075 u84 84),Z1427,Z1427⟩,⟨(R u44 Z2249 44),Z6380,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7326,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z943,Z4330,Z943,Z943⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5397 u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6528,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3412,Z7525,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7663,(R u65 Z127 65)⟩,⟨Z1170,(R (R Z4767 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1850,Z5852,Z1850,Z1850⟩,⟨(R u56 Z2749 56),(R Z6991 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z475,Z3885,Z7789,Z475⟩,⟨Z1345,(R (R Z4869 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z6196,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z7215,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4103,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z5131,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,Z7362,Z3206,Z3206⟩⟩,⟨⟨Z993,Z4418,Z993,Z993⟩,⟨Z1639,Z5463,Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z7580,(R u65 Z20 65)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6620,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3738,Z7703,Z244⟩,⟨Z1199,(R (R Z4807 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1945,Z6082,Z1945,Z1945⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7085,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z504,(R (R Z4006 u8 8) u72 72),Z7846,Z504⟩,⟨Z1381,Z4916,Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z6252,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7247 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4172,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1499 93),(R Z5325 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6460,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),Z7490,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R Z7626 u64 64),(R u1 Z41 1)⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨Z1761,Z5636,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z6684,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3826,Z7735,(R Z295 u72 72)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4828 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1974,Z6124,Z1974,Z1974⟩,⟨(R u56 Z2852 56),Z7124,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z542,(R (R Z4030 u8 8) u72 72),Z542,Z542⟩,⟨Z1409,Z5006,Z1409,Z1409⟩,⟨Z2233,Z6352,Z2233,Z2233⟩,⟨(R u124 Z3087 124),Z7307,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z907,(R Z4285 u84 84),Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5357 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,Z7510,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z7648,(R u1 Z99 1)⟩,⟨Z1146,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1146,Z1146⟩,⟨(R u44 Z1820 44),Z5736,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6951,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z429 u13 13),Z3873,(R Z7767 u64 64),(R Z429 u13 13)⟩,⟨Z1322,(R (R Z4850 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6162,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2939 113),Z7183,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 Z575 44),Z4070,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1439 u60 60),(R Z5079 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u44 Z2257 44),Z6388,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7334,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z959,Z4352,Z959,Z959⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5429,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2496 49),Z6538,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3420,(R Z7530 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3680,(R Z7677 u64 64),(R u68 Z176 68)⟩,⟨Z1174,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1174,Z1174⟩,⟨(R u68 Z1857 68),Z6046,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2769,(R Z7008 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z482,(R (R Z3975 u8 8) u72 72),Z7794,Z482⟩,⟨Z1350,(R (R Z4875 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z6204,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z7221,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z714,(R Z4126 u84 84),Z714,Z714⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5142,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2317 109),Z6428,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7367,Z3211,Z3211⟩⟩,⟨⟨Z1000,Z4462,Z1000,Z1000⟩,⟨Z1647,Z5489,Z1647,Z1647⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3473,Z7555,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7587 u64 64),(R u65 Z24 65)⟩,⟨Z1108,Z4616,Z1108,Z1108⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3763,Z7708,Z267⟩,⟨Z1203,(R (R Z4813 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1950,Z6090,Z1950,Z1950⟩,⟨(R (R Z2834 u103 103) u120 120),Z7090,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z509,(R (R Z4011 u8 8) u72 72),Z509,Z509⟩,⟨Z1389,(R Z4945 u84 84),Z1389,Z1389⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨(R u124 Z3032 124),Z7255,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4254 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5334 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6472,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3303 124),Z7495,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3587,Z7633,(R u1 Z45 1)⟩,⟨Z1134,(R (R Z4736 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u39 Z1770 39),Z5656,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2612 113),(R Z6700 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3843,(R Z7740 u64 64),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),Z6132,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7133,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4043 u8 8) u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1413,Z5016,Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z6360,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3096 124),Z7312,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4306 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1535 93),(R Z5375 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6504,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3337,Z7514,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7654,(R u1 Z103 1)⟩,⟨Z1152,(R (R Z4756 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u44 Z1826 44),Z5752,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2719 113),Z6962,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,Z7773,(R u65 Z447 65)⟩,⟨Z1329,(R (R Z4857 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u56 Z2047 56),Z6178,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z7203,Z2965,Z2965⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4082,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1445,Z5091,Z1445,Z1445⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6400 u64 64),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3180 u64 64),Z7347,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z980,Z4370,Z980,Z980⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7535,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3710,(R Z7681 u64 64),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1179,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1179,Z1179⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨Z2779,(R Z7030 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z488,(R (R Z3979 u8 8) u72 72),Z7804,Z488⟩,⟨Z1354,(R (R Z4888 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u44 Z2138 44),Z6216,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2997,Z7230,Z2997,Z2997⟩⟩,⟨⟨(R Z721 u80 80),Z4134,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5148,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6436,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3237 u47 47),Z7375,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1042,Z4494,Z1042,Z1042⟩,⟨(R Z1655 u80 80),Z5535,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,Z7562,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7570,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z4520,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5586,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6606,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3726,Z7691,(R u1 Z195 1)⟩,⟨Z1191,(R (R Z4799 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u109 Z1917 109),Z6064,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u120 120),Z7054,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z496,(R (R Z3992 u8 8) u72 72),(R Z7816 u64 64),Z496⟩,⟨Z1359,(R (R Z4897 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨Z3016,Z7236,Z3016,Z3016⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4150,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1492 93),Z5176,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R Z6446 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R Z7391 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z7600,(R u65 Z29 65)⟩,⟨Z1118,Z4654,Z1118,Z1118⟩,⟨Z1751,Z5616,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z6668,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3774,Z7723,Z281⟩,⟨Z1212,(R (R Z4819 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1964,Z6106,Z1964,Z1964⟩,⟨(R Z2839 u103 103),Z7098,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4022 u8 8) u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,Z4964,Z1400,Z1400⟩,⟨(R u44 Z2197 44),Z6278,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,Z7263,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4266 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5343 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6482,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,Z7502,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7639,(R u65 Z66 65)⟩,⟨Z1139,(R (R Z4741 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1812 u103 103),Z5697,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6912,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,(R Z7747 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R Z4840 u8 8) u72 72),Z1304,Z1304⟩,⟨(R (R u39 Z1998 39) u47 47),Z6146,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2893,Z7143,Z2893,Z2893⟩⟩,⟨⟨(R Z564 u79 79),Z4050,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1419,Z5037,Z1419,Z1419⟩,⟨(R u44 Z2244 44),Z6370,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7320,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z936,Z4322,Z936,Z936⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5385 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6518,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3376,(R Z7521 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,(R Z7659 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R (R Z4762 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1845,Z5800,Z1845,Z1845⟩,⟨Z2742,Z6982,Z2742,Z2742⟩⟩,⟨⟨Z465,Z3882,Z7785,Z465⟩,⟨Z1341,(R (R Z4863 u8 8) u72 72),Z1341,Z1341⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6188,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),Z7209,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4096,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5120,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2299 45),Z6410,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3201,Z7356,Z3201,Z3201⟩⟩,⟨⟨(R Z986 u84 84),Z4396,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1623 16),Z5442,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7541,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R Z7577 u64 64),(R u1 Z12 1)⟩,⟨(R u93 Z1083 93),Z4547,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6614,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3732,Z7699,(R u65 Z227 65)⟩,⟨Z1196,(R (R Z4803 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1937,Z6072,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7082,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z500,(R (R Z3999 u8 8) u72 72),(R Z7839 u64 64),Z500⟩,⟨Z1370,Z4910,Z1370,Z1370⟩,⟨Z2179,Z6246,Z2179,Z2179⟩,⟨(R Z3023 u60 60),Z7242,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4164,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1496 93),(R Z5318 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6454,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3291 124),(R Z7396 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7618,(R u65 Z34 65)⟩,⟨Z1124,Z4691,Z1124,Z1124⟩,⟨Z1756,Z5624,Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z6678,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z3799,(R Z7729 u64 64),Z291⟩,⟨Z1229,(R (R Z4825 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1971,Z6118,Z1971,Z1971⟩,⟨(R u56 Z2846 56),Z7114,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4027 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1406,Z4985,Z1406,Z1406⟩,⟨(R Z2215 u47 47),(R Z6290 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3082 124),Z7284,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z901,(R Z4277 u84 84),Z901,Z901⟩,⟨(R u93 Z1528 93),(R Z5351 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z6490 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,Z7507,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,Z7644,(R u65 Z70 65)⟩,⟨Z1143,(R (R Z4746 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1817 u103 103),Z5723,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2652 u60 60),Z6947,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z406,Z3861,(R Z7762 u64 64),Z406⟩,⟨Z1316,(R (R Z4847 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7165,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4060 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1436 u60 60),(R Z5076 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u44 Z2251 44),Z6382,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7328,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z945,Z4334,Z945,Z945⟩,⟨(R u29 Z1566 29),(R Z5401 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z6532 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,Z7526,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7665,(R u65 Z128 65)⟩,⟨Z1171,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1171,Z1171⟩,⟨(R u68 Z1851 68),Z6030,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2750 56),Z6992,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z476,Z3886,(R Z7790 u64 64),Z476⟩,⟨Z1347,(R (R Z4870 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z6198,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),Z7216,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,Z7364,Z3207,Z3207⟩⟩,⟨⟨Z994,Z4422,Z994,Z994⟩,⟨Z1641,Z5464,Z1641,Z1641⟩,⟨(R u113 Z2517 113),Z6570,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R Z7545 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7582,(R u65 Z21 65)⟩,⟨Z1096,Z4596,Z1096,Z1096⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6624,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3739,(R Z7704 u64 64),Z247⟩,⟨Z1200,(R (R Z4808 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1946,Z6084,Z1946,Z1946⟩,⟨(R u39 Z2807 39),Z7086,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z506,(R (R Z4007 u8 8) u72 72),(R Z7847 u64 64),Z506⟩,⟨Z1382,Z4919,Z1382,Z1382⟩,⟨(R Z2184 u108 108),Z6256,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3029 124),Z7248,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4182,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1500,(R Z5328 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6462,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3297 124),Z7491,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R Z7629 u64 64),(R u1 Z42 1)⟩,⟨Z1131,Z4731,Z1131,Z1131⟩,⟨Z1762,Z5637,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3827,Z7736,(R Z296 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4829 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u56 Z2853 56),(R Z7127 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z546,(R (R Z4031 u8 8) u72 72),Z546,Z546⟩,⟨Z1410,Z5007,Z1410,Z1410⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨(R u124 Z3089 124),Z7308,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z908,(R Z4288 u84 84),Z908,Z908⟩,⟨(R u93 Z1532 93),(R Z5371 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6498,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R Z7511 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7650,(R u1 Z100 1)⟩,⟨Z1147,(R (R Z4753 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1821,Z5737,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7770,(R u65 Z434 65)⟩,⟨Z1323,(R (R Z4852 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6164,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2942,Z7184,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z577 16),Z4074,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,(R Z5081 u84 84),Z1440,Z1440⟩,⟨(R u44 Z2260 44),Z6392,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7338,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z960,Z4362,Z960,Z960⟩,⟨(R u93 Z1580 93),Z5430,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6539,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,Z7531,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3682,Z7678,(R u68 Z182 68)⟩,⟨Z1175,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1175,Z1175⟩,⟨(R u68 Z1860 68),Z6048,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2770,Z7010,Z2770,Z2770⟩⟩,⟨⟨Z483,(R (R Z3976 u8 8) u72 72),(R Z7795 u64 64),Z483⟩,⟨Z1351,(R (R Z4883 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z6210,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),Z7227,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4128 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6430,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7369 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z1002,Z4466,Z1002,Z1002⟩,⟨Z1650,Z5514,Z1650,Z1650⟩,⟨Z2522,Z6582,Z2522,Z2522⟩,⟨Z3488,Z7558,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7588,(R u65 Z25 65)⟩,⟨Z1111,Z4619,Z1111,Z1111⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨Z2574,Z6658,Z2574,Z2574⟩⟩,⟨⟨(R Z268 u8 8),Z3765,(R Z7711 u64 64),(R Z268 u8 8)⟩,⟨(R u56 Z1205 56),(R (R Z4814 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1951,Z6092,Z1951,Z1951⟩,⟨(R Z2835 u120 120),Z7091,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z510,(R (R Z4012 u8 8) u72 72),Z510,Z510⟩,⟨Z1392,(R Z4946 u84 84),Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z6270,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3033 124),Z7259,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4256 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5339 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6474,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3306,Z7496,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z7634,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R Z4737 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1789,Z5657,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3847,Z7742,Z300⟩,⟨(R u93 Z1286 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z6134,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2863 56),(R Z7136 u64 64),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4044 u8 8) u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1414,Z5019,Z1414,Z1414⟩,⟨(R Z2239 u108 108),Z6362,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7314,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4310 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1536 93),(R Z5376 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2469,Z6510,Z2469,Z2469⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7655,(R u1 Z104 1)⟩,⟨Z1154,(R (R Z4757 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u44 Z1829 44),Z5768,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2720 113),Z6973,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,Z7774,(R u65 Z452 65)⟩,⟨Z1330,(R (R Z4858 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2067,Z6180,Z2067,Z2067⟩,⟨(R Z2969 u60 60),Z7204,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u68 Z593 68),Z4087,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u124 Z1446 124),Z5093,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6402,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3181 u64 64),Z7349,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z982,Z4374,Z982,Z982⟩,⟨(R u93 Z1592 93),Z5436,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6550,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3716,Z7682,(R (R u68 Z191 68) u84 84)⟩,⟨Z1180,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1180,Z1180⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6056,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2780,Z7032,Z2780,Z2780⟩⟩,⟨⟨Z489,(R (R Z3980 u8 8) u72 72),Z7808,Z489⟩,⟨Z1355,(R (R Z4889 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u44 Z2149 44),Z6220,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2999,Z7232,Z2999,Z2999⟩⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,⟨(R u93 Z1488 93),Z5155,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6438,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,(R Z7376 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u29 Z1044 29),Z4506,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1656 u80 80),Z5536,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z6592,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7563 u64 64),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7572,(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5588,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6608,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3727,Z7693,(R u1 Z213 1)⟩,⟨Z1192,(R (R Z4800 u8 8) u72 72),Z1192,Z1192⟩,⟨(R Z1920 u103 103),Z6066,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7059,Z2785,Z2785⟩⟩,⟨⟨Z497,(R (R Z3994 u8 8) u72 72),Z7833,Z497⟩,⟨Z1360,(R (R Z4903 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2161,Z6240,Z2161,Z2161⟩,⟨Z3018,(R Z7237 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4151,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1493 93),(R Z5313 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R Z6448 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7393,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,Z7602,(R u65 Z30 65)⟩,⟨Z1119,Z4667,Z1119,Z1119⟩,⟨Z1752,Z5618,Z1752,Z1752⟩,⟨(R u49 Z2586 49),(R Z6672 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z3793,Z7724,Z282⟩,⟨(R u56 Z1214 56),(R (R Z4820 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1966,Z6108,Z1966,Z1966⟩,⟨(R u56 Z2841 56),Z7103,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4023 u8 8) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,Z4973,Z1401,Z1401⟩,⟨(R u44 Z2198 44),Z6280,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,Z7266,Z3051,Z3051⟩⟩,⟨⟨Z883,(R Z4272 u84 84),Z883,Z883⟩,⟨(R u29 Z1509 29),(R Z5345 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6484,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,Z7503,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7641,(R u65 Z67 65)⟩,⟨Z1140,(R (R Z4742 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1813 u103 103),Z5715,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z6923,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3855,Z7754,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1307,(R (R Z4842 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R u39 Z2001 39) u47 47),Z6148,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7146,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,⟨Z1421,(R Z5073 u84 84),Z1421,Z1421⟩,⟨(R u44 Z2246 44),Z6372,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7321,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z941,Z4326,Z941,Z941⟩,⟨(R u29 Z1557 29),(R Z5388 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2485 u80 80),Z6520,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3378,Z7522,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z7661,(R u65 Z125 65)⟩,⟨Z1167,(R (R Z4763 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1847,Z5816,Z1847,Z1847⟩,⟨(R u56 Z2745 56),Z6983,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z471,Z3883,(R Z7786 u64 64),Z471⟩,⟨Z1342,(R (R Z4866 u8 8) u72 72),Z1342,Z1342⟩,⟨(R (R Z2082 u72 72) u120 120),Z6190,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2976 124),Z7210,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4099,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1458 124),Z5122,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2306 45),Z6412,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3202,Z7360,Z3202,Z3202⟩⟩,⟨⟨Z990,Z4402,Z990,Z990⟩,⟨(R Z1628 u64 64),Z5457,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7542,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7578,(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),Z4551,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6616,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7700,(R u65 Z232 65)⟩,⟨Z1197,(R (R Z4804 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1940,Z6078,Z1940,Z1940⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7083,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z501,(R (R Z4000 u8 8) u72 72),Z7844,Z501⟩,⟨Z1374,Z4911,Z1374,Z1374⟩,⟨Z2180,Z6248,Z2180,Z2180⟩,⟨(R Z3024 u60 60),Z7243,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),Z4168,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1497 93),(R Z5320 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6456,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3293,(R Z7397 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z35,Z3577,Z7619,Z35⟩,⟨Z1125,Z4702,Z1125,Z1125⟩,⟨Z1759,Z5632,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3800,(R Z7731 u64 64),Z293⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4826 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1972,Z6120,Z1972,Z1972⟩,⟨(R u56 Z2847 56),(R Z7117 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z536,(R (R Z4028 u8 8) u72 72),Z536,Z536⟩,⟨Z1407,Z5002,Z1407,Z1407⟩,⟨Z2231,(R Z6292 u64 64),Z2231,Z2231⟩,⟨(R u124 Z3083 124),Z7285,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z905,(R Z4278 u84 84),Z905,Z905⟩,⟨(R u93 Z1529 93),(R Z5353 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R Z6492 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,Z7508,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,Z7646,(R u65 Z71 65)⟩,⟨Z1144,(R (R Z4749 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R u124 Z2662 124),Z6949,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7764,(R u1 Z408 1)⟩,⟨Z1317,(R (R Z4848 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u39 Z2032 39),Z6155,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2928 113),(R Z7166 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4062,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1437 u60 60),(R Z5077 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u44 Z2253 44),Z6384,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7331 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z957,Z4336,Z957,Z957⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5402 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2492 49),Z6534,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,Z7527,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z7673,(R u65 Z129 65)⟩,⟨Z1172,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1172,Z1172⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2754,Z6995,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3935,Z7792,Z478⟩,⟨Z1348,(R (R Z4871 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),Z7217,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4118,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1474 29),Z5139,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z7365,Z3208,Z3208⟩⟩,⟨⟨Z996,Z4442,Z996,Z996⟩,⟨Z1643,Z5474,Z1643,Z1643⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3470,Z7552,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7583,(R u65 Z22 65)⟩,⟨Z1101,Z4602,Z1101,Z1101⟩,⟨Z1733,Z5601,Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R Z6628 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z3741,Z7706,Z255⟩,⟨Z1201,(R (R Z4811 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1947,Z6086,Z1947,Z1947⟩,⟨Z2828,Z7087,Z2828,Z2828⟩⟩,⟨⟨Z507,(R (R Z4008 u8 8) u72 72),(R Z7850 u64 64),Z507⟩,⟨Z1383,(R Z4937 u84 84),Z1383,Z1383⟩,⟨(R Z2185 u108 108),Z6258,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3030 124),Z7249,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5330 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6464,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3300,Z7492,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R Z7631 u64 64),(R u1 Z43 1)⟩,⟨Z1132,(R (R Z4733 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1763,Z5641,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3829,Z7738,(R Z297 u72 72)⟩,⟨Z1254,(R (R Z4831 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u56 Z2856 56),Z7128,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z547,(R (R Z4032 u8 8) u72 72),Z547,Z547⟩,⟨Z1411,Z5014,Z1411,Z1411⟩,⟨(R Z2236 u108 108),Z6356,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3091 124),Z7309,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z926,(R Z4292 u84 84),Z926,Z926⟩,⟨(R u93 Z1533 93),(R Z5372 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6500,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z7512,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R Z7651 u64 64),(R u1 Z101 1)⟩,⟨Z1148,(R (R Z4754 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 Z1823 44),Z5742,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2708 113),Z6955,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7771,(R u65 Z440 65)⟩,⟨Z1327,(R (R Z4853 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u56 Z2042 56),(R Z6168 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,Z7185,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4079,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1442,(R Z5082 u84 84),Z1442,Z1442⟩,⟨(R (R u44 Z2263 44) u60 60),Z6394,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3158,Z7341,Z3158,Z3158⟩⟩,⟨⟨Z962,Z4364,Z962,Z962⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6540,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z3684,Z7679,(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1177,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1177,Z1177⟩,⟨(R u68 Z1863 68),Z6050,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2777,(R Z7015 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z485,(R (R Z3977 u8 8) u72 72),(R Z7796 u64 64),Z485⟩,⟨Z1352,(R (R Z4884 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2133,Z6212,Z2133,Z2133⟩,⟨Z2990,Z7228,Z2990,Z2990⟩⟩,⟨⟨(R Z719 u80 80),Z4130,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6432,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7371,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1004,Z4470,Z1004,Z1004⟩,⟨(R Z1653 u80 80),Z5526,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,Z7559,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7591,(R u65 Z26 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨Z1737,Z5610,Z1737,Z1737⟩,⟨Z2575,Z6660,Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),Z3767,Z7718,(R Z269 u8 8)⟩,⟨Z1206,(R (R Z4815 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1954,(R Z6098 u64 64),Z1954,Z1954⟩,⟨(R (R Z2836 u103 103) u120 120),Z7092,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z511,(R (R Z4014 u8 8) u72 72),Z511,Z511⟩,⟨Z1394,Z4955,Z1394,Z1394⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z7260,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4258 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5340 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6476,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3309 124),Z7497,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z7635,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1136,(R (R Z4738 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1799,Z5661,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6708 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3848,Z7743,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1287 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),Z6136,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7137,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4046 u8 8) u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1415,Z5020,Z1415,Z1415⟩,⟨(R Z2240 u108 108),Z6364,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3100 124),Z7316,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4314,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1553,(R Z5380 u84 84),Z1553,Z1553⟩,⟨Z2475,Z6512,Z2475,Z2475⟩,⟨Z3372,Z7517,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,Z7656,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R (R Z4758 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨Z2731,Z6976,Z2731,Z2731⟩⟩,⟨⟨Z455,Z3879,Z7782,Z455⟩,⟨Z1332,(R (R Z4859 u8 8) u72 72),Z1332,Z1332⟩,⟨(R (R Z2077 u103 103) u120 120),Z6182,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z7205,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z594,Z4088,Z594,Z594⟩,⟨(R u124 Z1449 124),Z5095,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6404,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3182 u64 64),Z7351,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4382,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1594 93),Z5437,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6552,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z3719,(R Z7684 u64 64),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1181,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1181,Z1181⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6058,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2781 u120 120),Z7039,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z491,(R (R (R Z3986 u8 8) u72 72) u84 84),Z7809,Z491⟩,⟨Z1356,(R (R Z4892 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u44 Z2150 44),Z6224,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3011,Z7233,Z3011,Z3011⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4138,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1489 93),Z5158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,Z7386,Z3246,Z3246⟩⟩,⟨⟨(R u29 Z1051 29),Z4510,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1657 u80 80),Z5541,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2528 49),Z6594,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R Z7565 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7573,(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z4531,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5591,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6610,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R Z7696 u64 64),(R u65 Z221 65)⟩,⟨Z1193,(R (R Z4801 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R Z2786 u120 120),Z7064,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z498,(R (R Z3996 u8 8) u72 72),Z7835,Z498⟩,⟨Z1368,Z4906,Z1368,Z1368⟩,⟨Z2170,Z6242,Z2170,Z2170⟩,⟨(R Z3020 u60 60),Z7238,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4155,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1494 93),(R Z5316 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6450,Z2329,Z2329⟩,⟨Z3261,(R Z7394 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7604 u64 64),(R u65 Z31 65)⟩,⟨Z1121,Z4671,Z1121,Z1121⟩,⟨Z1753,Z5620,Z1753,Z1753⟩,⟨(R u49 Z2587 49),Z6674,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3794,Z7725,Z283⟩,⟨(R u56 Z1216 56),(R (R Z4821 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1967,Z6114,Z1967,Z1967⟩,⟨(R u56 Z2843 56),Z7108,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z522,(R (R Z4024 u8 8) u72 72),Z522,Z522⟩,⟨Z1403,Z4977,Z1403,Z1403⟩,⟨(R u44 Z2199 44),Z6284,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3079 124),Z7267,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z894,(R Z4274 u84 84),Z894,Z894⟩,⟨(R u29 Z1510 29),(R Z5347 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6486,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,Z7504,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7642 u64 64),(R u65 Z68 65)⟩,⟨Z1141,(R (R Z4744 u8 8) u72 72),Z1141,Z1141⟩,⟨(R Z1814 u103 103),Z5718,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6927,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3856,Z7757,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1309,(R (R Z4843 u8 8) u72 72),Z1309,Z1309⟩,⟨(R (R u39 Z2002 39) u47 47),Z6150,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2901 49),Z7148,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u16 Z566 16),Z4052,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1424,(R Z5074 u84 84),Z1424,Z1424⟩,⟨(R u44 Z2247 44),Z6378,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3105,Z7323,Z3105,Z3105⟩⟩,⟨⟨Z942,Z4328,Z942,Z942⟩,⟨(R u29 Z1564 29),(R Z5389 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6524,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3401,Z7523,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,Z7662,(R u65 Z126 65)⟩,⟨Z1169,(R (R Z4766 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u68 Z1848 68),Z5842,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2748 56),Z6987,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z472,Z3884,Z7787,Z472⟩,⟨Z1343,(R (R Z4867 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨Z2979,Z7211,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4102,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5125,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6414,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3205,(R Z7361 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z991,Z4414,Z991,Z991⟩,⟨Z1637,Z5459,Z1637,Z1637⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7543,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7579,(R u65 Z19 65)⟩,⟨Z1091,Z4567,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6618,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7702,(R u65 Z233 65)⟩,⟨Z1198,(R (R Z4806 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u56 Z2796 56),Z7084,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z502,(R (R Z4002 u8 8) u72 72),(R Z7845 u64 64),Z502⟩,⟨Z1380,Z4915,Z1380,Z1380⟩,⟨Z2182,Z6250,Z2182,Z2182⟩,⟨(R u124 Z3026 124),Z7244,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4170,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1498 93),(R Z5321 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6458,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3294,Z7489,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7625,(R u1 Z40 1)⟩,⟨Z1127,Z4706,Z1127,Z1127⟩,⟨Z1760,Z5633,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z6682,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3823,Z7733,(R Z294 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4827 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1973,Z6122,Z1973,Z1973⟩,⟨(R u56 Z2850 56),Z7119,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z541,(R (R Z4029 u8 8) u72 72),Z541,Z541⟩,⟨Z1408,Z5005,Z1408,Z1408⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R u124 Z3085 124),(R Z7286 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z906,(R Z4280 u84 84),Z906,Z906⟩,⟨(R u93 Z1530 93),(R Z5354 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6494,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3326,Z7509,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7647,Z88⟩,⟨Z1145,(R (R Z4750 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1819,Z5732,Z1819,Z1819⟩,⟨(R u124 Z2668 124),Z6950,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R Z7765 u64 64),(R u1 Z421 1)⟩,⟨Z1321,(R (R Z4849 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6156,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2933 113),(R Z7169 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4066,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R Z1438 u60 60),(R Z5078 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u44 Z2255 44),Z6386,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7332,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z958,Z4350,Z958,Z958⟩,⟨(R u29 Z1568 29),(R Z5407 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),Z6536,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3418,Z7529,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,Z7674,(R u65 Z130 65)⟩,⟨Z1173,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1173,Z1173⟩,⟨Z1856,Z6036,Z1856,Z1856⟩,⟨Z2768,Z7003,Z2768,Z2768⟩⟩,⟨⟨Z481,(R (R Z3974 u8 8) u72 72),(R Z7793 u64 64),Z481⟩,⟨Z1349,(R (R Z4874 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z6202,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),Z7218,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4119,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1477 29),Z5141,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6426,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z7366,Z3209,Z3209⟩⟩,⟨⟨Z998,Z4450,Z998,Z998⟩,⟨Z1645,Z5476,Z1645,Z1645⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3471,Z7553,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7584,(R u65 Z23 65)⟩,⟨Z1107,Z4615,Z1107,Z1107⟩,⟨Z1734,Z5602,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,Z3756,Z7707,Z257⟩,⟨Z1202,(R (R Z4812 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1948,Z6088,Z1948,Z1948⟩,⟨Z2831,Z7089,Z2831,Z2831⟩⟩,⟨⟨Z508,(R (R Z4010 u8 8) u72 72),Z508,Z508⟩,⟨Z1386,(R Z4943 u84 84),Z1386,Z1386⟩,⟨(R Z2186 u108 108),Z6260,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3031 124),Z7251,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4187,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5331 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6470,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3302 124),Z7493,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3586,(R Z7632 u64 64),(R u1 Z44 1)⟩,⟨Z1133,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1133,Z1133⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3830,Z7739,Z298⟩,⟨(R u29 Z1255 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),Z6130,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2859 56),Z7131,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z548,(R (R Z4042 u8 8) u72 72),Z548,Z548⟩,⟨Z1412,Z5015,Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z6358,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3093 124),Z7311,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z927,(R Z4294 u84 84),Z927,Z927⟩,⟨(R u93 Z1534 93),(R Z5373 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6502,Z2435,Z2435⟩,⟨Z3335,Z7513,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7652,(R u1 Z102 1)⟩,⟨Z1151,(R (R Z4755 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z6958 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,Z7772,(R u65 Z446 65)⟩,⟨Z1328,(R (R Z4854 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u56 Z2044 56),Z6172,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2953,(R Z7187 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u44 Z581 44),Z4080,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1443 124),Z5089,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2264 44),Z6396,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3179 u64 64),Z7344,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z979,Z4366,Z979,Z979⟩,⟨(R u93 Z1583 93),Z5433,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3430,Z7534,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3688,Z7680,(R (R u68 Z189 68) u72 72)⟩,⟨Z1178,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1178,Z1178⟩,⟨(R Z1865 u108 108),Z6052,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z7029,Z2778,Z2778⟩⟩,⟨⟨Z486,(R (R Z3978 u8 8) u72 72),Z7803,Z486⟩,⟨Z1353,(R (R Z4887 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2136,Z6214,Z2136,Z2136⟩,⟨Z2991,Z7229,Z2991,Z2991⟩⟩,⟨⟨(R Z720 u80 80),Z4132,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5147,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6434,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7373,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1007,Z4474,Z1007,Z1007⟩,⟨Z1654,Z5532,Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z6586,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z7560 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R Z7596 u64 64),(R u65 Z27 65)⟩,⟨Z1116,Z4651,Z1116,Z1116⟩,⟨Z1749,Z5612,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z6662,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3771,Z7719,(R Z270 u8 8)⟩,⟨(R u56 Z1208 56),(R (R Z4816 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1962,(R Z6100 u64 64),Z1962,Z1962⟩,⟨(R (R Z2837 u103 103) u120 120),Z7093,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R (R Z4015 u8 8) u72 72),Z512,Z512⟩,⟨Z1395,Z4956,Z1395,Z1395⟩,⟨(R u44 Z2191 44),Z6274,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3035 124),Z7261,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4260 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5341 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6478,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u120 120),(R Z7500 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,Z7637,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R Z4739 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1800,Z5666,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R Z6712 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3849,Z7745,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1292 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1990 39),Z6138,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7139,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z562,(R (R Z4047 u8 8) u72 72),Z562,Z562⟩,⟨Z1416,Z5024,Z1416,Z1416⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7318,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4316,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),(R Z5381 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),Z6514,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3373,Z7518,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,Z7657,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R (R Z4759 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u44 Z1832 44),Z5778,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2734,Z6977,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3880,Z7783,Z459⟩,⟨Z1335,(R (R Z4861 u8 8) u72 72),Z1335,Z1335⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6184,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z7206,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u68 Z599 68),Z4094,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1451,Z5097,Z1451,Z1451⟩,⟨(R (R u44 Z2268 44) u60 60),Z6406,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3183,(R Z7352 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z984 u84 84),Z4386,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1604 u79 79),Z5438,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7538 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z3722,Z7688,(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1183,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1183,Z1183⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z7041,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z492,(R (R (R Z3988 u8 8) u72 72) u84 84),Z7810,Z492⟩,⟨Z1357,(R (R Z4893 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u44 Z2151 44),Z6228,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3012,Z7234,Z3012,Z3012⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4147,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1490 93),Z5160,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6442,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3255,(R Z7387 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u29 Z1056 29),Z4515,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1658 u80 80),Z5550,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36093 ok36093)
